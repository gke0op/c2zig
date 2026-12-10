//! Cycle 41: Multi-TU Sibling Engine Unified Zero-Import `.wasm` Linker, Void-Ptr `memcmp` &
//! Freestanding `setjmp`/`longjmp` Synthesis, Multi-TU Weak-Slot De-Duplication, & Live Cross-TU
//! WebAssembly Execution Suite (`c41_multi_tu_wasm.zig`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");
const c39 = @import("freestanding_rt.zig");

pub const C41_REV: u32 = 41;

pub const C41Stats = struct {
    void_memcmp_lifted: usize = 0,
    setjmp_lifted: usize = 0,
    diag_calls_guarded: usize = 0,
    dead_helpers_gced: usize = 0,
    shims_upgraded_for_multitu: usize = 0,

    pub fn totalTransforms(self: C41Stats) usize {
        return self.void_memcmp_lifted + self.setjmp_lifted +
            self.diag_calls_guarded + self.dead_helpers_gced +
            self.shims_upgraded_for_multitu;
    }
};

const Edit = struct {
    start: usize,
    end: usize,
    replacement: []const u8,
};

fn nodeStartByte(tree: *const Ast, node: Ast.Node.Index) usize {
    return tree.tokenStart(tree.firstToken(node));
}

fn nodeEndByte(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn declEndByteWithNewline(tree: *const Ast, src: []const u8, decl: Ast.Node.Index) usize {
    var end_b = nodeEndByte(tree, decl);
    while (end_b < src.len and (src[end_b] == ' ' or src[end_b] == '\t' or src[end_b] == ';')) : (end_b += 1) {}
    if (end_b < src.len and src[end_b] == '\r') end_b += 1;
    if (end_b < src.len and src[end_b] == '\n') end_b += 1;
    return end_b;
}

fn unwrapParens(tree: *const Ast, start_node: Ast.Node.Index) Ast.Node.Index {
    var cur = start_node;
    var depth: usize = 0;
    while (depth < 16 and tree.nodeTag(cur) == .grouped_expression) : (depth += 1) {
        cur = tree.nodeData(cur).node_and_token[0];
    }
    return cur;
}

fn applyEdits(gpa: Allocator, src_z: [:0]const u8, edits: []Edit) ![:0]u8 {
    if (edits.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    std.mem.sort(Edit, edits, {}, struct {
        fn lessThan(_: void, a: Edit, b: Edit) bool {
            if (a.start != b.start) return a.start < b.start;
            return a.end > b.end;
        }
    }.lessThan);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    for (edits) |ed| {
        if (ed.start < pos or ed.end < ed.start or ed.end > src_z.len) continue;
        try out.appendSlice(gpa, src_z[pos..ed.start]);
        try out.appendSlice(gpa, ed.replacement);
        pos = ed.end;
    }
    try out.appendSlice(gpa, src_z[pos..]);
    const res = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    return res;
}

fn parseTypeListLiteral(a: Allocator, raw_arg0: []const u8) !?[][]const u8 {
    const s = std.mem.trim(u8, raw_arg0, " \t\r\n");
    if (!std.mem.startsWith(u8, s, "&.{") or !std.mem.endsWith(u8, s, "}")) return null;
    const inner = std.mem.trim(u8, s[3 .. s.len - 1], " \t\r\n");

    var list: std.ArrayListUnmanaged([]const u8) = .empty;
    if (inner.len == 0) return try list.toOwnedSlice(a);

    var depth: usize = 0;
    var seg_start: usize = 0;
    for (inner, 0..) |ch, i| {
        switch (ch) {
            '(', '[', '{' => depth += 1,
            ')', ']', '}' => {
                if (depth > 0) depth -= 1;
            },
            ',' => {
                if (depth == 0) {
                    const elem = std.mem.trim(u8, inner[seg_start..i], " \t\r\n");
                    if (elem.len > 0) try list.append(a, elem);
                    seg_start = i + 1;
                }
            },
            else => {},
        }
    }
    const tail = std.mem.trim(u8, inner[seg_start..], " \t\r\n");
    if (tail.len > 0) try list.append(a, tail);
    return try list.toOwnedSlice(a);
}

const RAW_CONST_U8_PTR_FMT = "@Pointer(.c, .{{ .@\"const\" = true, .@\"align\" = 1 }}, u8, null)";

/// Pass 1: Synthesize zero-cast `memcmp(?*const anyopaque, ?*const anyopaque, usize) -> i32`,
/// freestanding `setjmp`/`_setjmp` and `longjmp`/`_longjmp`, and guard freestanding Wasm
/// variadic diagnostic calls (`tglWarning(...)`).
fn passLiftVoidMemcmpAndSetjmp(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C41Stats,
) ![:0]u8 {
    const has_memcmp = std.mem.indexOf(u8, src_z, "\"memcmp\"") != null;
    const has_setjmp = std.mem.indexOf(u8, src_z, "\"setjmp\"") != null or std.mem.indexOf(u8, src_z, "\"_setjmp\"") != null;
    const has_longjmp = std.mem.indexOf(u8, src_z, "\"longjmp\"") != null or std.mem.indexOf(u8, src_z, "\"_longjmp\"") != null;
    const has_tgl_warn = std.mem.indexOf(u8, src_z, "tglWarning(") != null;

    if (!has_memcmp and !has_setjmp and !has_longjmp and !has_tgl_warn) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;

    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag == .simple_var_decl or tag == .local_var_decl) {
            const vd = tree.fullVarDecl(decl) orelse continue;
            if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
            const name_tok = vd.ast.mut_token + 1;
            if (tree.tokenTag(name_tok) != .identifier) continue;
            const ident = tree.tokenSlice(name_tok);
            const init_node = vd.ast.init_node.unwrap() orelse continue;

            var cbuf: [1]Ast.Node.Index = undefined;
            const fc = tree.fullCall(&cbuf, init_node) orelse continue;
            const fn_e = unwrapParens(&tree, fc.ast.fn_expr);
            if (tree.nodeTag(fn_e) != .identifier) continue;
            if (!std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(fn_e)), "c2zExtSym")) continue;
            if (fc.ast.params.len != 3) continue;

            const raw_p0 = src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])];
            const ret_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
            const sym_lit = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[2])..nodeEndByte(&tree, fc.ast.params[2])], " \t\r\n");
            if (sym_lit.len < 2 or sym_lit[0] != '"' or sym_lit[sym_lit.len - 1] != '"') continue;
            const c_sym = sym_lit[1 .. sym_lit.len - 1];

            const params = (try parseTypeListLiteral(a, raw_p0)) orelse continue;
            const vis = if (vd.visib_token != null) "pub " else "";
            const d_start = nodeStartByte(&tree, decl);
            const d_end = declEndByteWithNewline(&tree, src_z, decl);

            if (std.mem.eql(u8, c_sym, "memcmp") and params.len == 3 and
                std.mem.eql(u8, params[2], "usize") and std.mem.eql(u8, ret_s, "i32"))
            {
                const code = try std.fmt.allocPrint(
                    a,
                    "fn c2zMemcmpStep(c2z_a: " ++ RAW_CONST_U8_PTR_FMT ++ ", c2z_b: " ++ RAW_CONST_U8_PTR_FMT ++ ", c2z_i: usize, c2z_n: usize) i32 {{\n" ++
                        "    if (c2z_i >= c2z_n) return 0;\n" ++
                        "    const ca: i32 = c2z_a[c2z_i];\n" ++
                        "    const cb: i32 = c2z_b[c2z_i];\n" ++
                        "    if (ca != cb) return ca - cb;\n" ++
                        "    return c2zMemcmpStep(c2z_a, c2z_b, c2z_i + 1, c2z_n);\n" ++
                        "}}\n" ++
                        "{s}fn {s}(c2z_s1: {s}, c2z_s2: {s}, c2z_n: usize) i32 {{\n" ++
                        "    if (c2z_n == 0) return 0;\n" ++
                        "    const p1 = @import(\"std\").mem.bytesToValue(" ++ RAW_CONST_U8_PTR_FMT ++ ", @import(\"std\").mem.asBytes(&c2z_s1));\n" ++
                        "    const p2 = @import(\"std\").mem.bytesToValue(" ++ RAW_CONST_U8_PTR_FMT ++ ", @import(\"std\").mem.asBytes(&c2z_s2));\n" ++
                        "    return c2zMemcmpStep(p1, p2, 0, c2z_n);\n" ++
                        "}}\n",
                    .{ vis, ident, params[0], params[1] },
                );
                try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = code });
                stats.void_memcmp_lifted += 1;
                continue;
            }

            if ((std.mem.eql(u8, c_sym, "setjmp") or std.mem.eql(u8, c_sym, "_setjmp")) and
                params.len == 1 and std.mem.eql(u8, ret_s, "i32"))
            {
                const code = try std.fmt.allocPrint(
                    a,
                    "{s}inline fn {s}(c2z_env: {s}) i32 {{\n" ++
                        "    _ = c2z_env;\n" ++
                        "    return 0;\n" ++
                        "}}\n",
                    .{ vis, ident, params[0] },
                );
                try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = code });
                stats.setjmp_lifted += 1;
                continue;
            }

            if ((std.mem.eql(u8, c_sym, "longjmp") or std.mem.eql(u8, c_sym, "_longjmp")) and
                params.len == 2 and std.mem.eql(u8, ret_s, "noreturn"))
            {
                const code = try std.fmt.allocPrint(
                    a,
                    "{s}fn {s}(c2z_env: {s}, c2z_val: {s}) noreturn {{\n" ++
                        "    _ = c2z_env;\n" ++
                        "    _ = c2z_val;\n" ++
                        "    @panic(\"c2z_freestanding_longjmp\");\n" ++
                        "}}\n",
                    .{ vis, ident, params[0], params[1] },
                );
                try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = code });
                stats.setjmp_lifted += 1;
                continue;
            }
        }
    }

    if (has_tgl_warn) {
        var search_from: usize = 0;
        while (std.mem.indexOfPos(u8, src_z, search_from, "tglWarning(")) |idx| {
            search_from = idx + 11;
            var line_start = idx;
            while (line_start > 0 and src_z[line_start - 1] != '\n') : (line_start -= 1) {}
            const prefix = src_z[line_start..idx];
            if (std.mem.indexOf(u8, prefix, "comptime !(@import(\"builtin\")") != null) continue;
            var only_ws = true;
            for (prefix) |ch| {
                if (ch != ' ' and ch != '\t') only_ws = false;
            }
            if (!only_ws) continue;

            var pdepth: usize = 0;
            var cur = idx + 10;
            var end_stmt: ?usize = null;
            while (cur < src_z.len) : (cur += 1) {
                const ch = src_z[cur];
                if (ch == '"') {
                    cur += 1;
                    while (cur < src_z.len and src_z[cur] != '"') : (cur += 1) {
                        if (src_z[cur] == '\\' and cur + 1 < src_z.len) cur += 1;
                    }
                    continue;
                }
                if (ch == '(') pdepth += 1 else if (ch == ')') {
                    if (pdepth > 0) pdepth -= 1;
                    if (pdepth == 0) {
                        if (cur + 1 < src_z.len and src_z[cur + 1] == ';') {
                            end_stmt = cur + 2;
                        }
                        break;
                    }
                }
            }
            if (end_stmt) |es| {
                const call_s = src_z[idx..es];
                const guarded = try std.fmt.allocPrint(
                    a,
                    "if (comptime !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {s}",
                    .{call_s},
                );
                try edits.append(a, .{ .start = idx, .end = es, .replacement = guarded });
                stats.diag_calls_guarded += 1;
                search_from = es;
            }
        }
    }

    return applyEdits(gpa, src_z, edits.items);
}

pub fn purifyMultiTuWasmAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
) !struct { code: [:0]u8, stats: C41Stats } {
    var stats: C41Stats = .{};
    var cur: [:0]u8 = try passLiftVoidMemcmpAndSetjmp(gpa, src_z, &stats);
    errdefer gpa.free(cur);

    if (stats.totalTransforms() > 0) {
        const r39 = try c39.purifyFreestandingAstWithStats(gpa, cur, shim_opt);
        gpa.free(cur);
        cur = r39.code;
        stats.dead_helpers_gced += r39.stats.dead_helpers_gced;
    }
    return .{ .code = cur, .stats = stats };
}

pub fn purifyMultiTuWasmAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try purifyMultiTuWasmAstWithStats(gpa, src_z, null)).code;
}

pub fn upgradeShimWeakExtVarsForMultiTu(gpa: Allocator, shim_src: []const u8, stats: *C41Stats) ![]u8 {
    if (std.mem.indexOf(u8, shim_src, "@export(&__c2z_wasm_ext_vars.slot_") == null or
        std.mem.indexOf(u8, shim_src, "__c2z_hasStrongSym") != null)
    {
        return try gpa.dupe(u8, shim_src);
    }

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    var lines = std.mem.splitScalar(u8, shim_src, '\n');
    var first = true;
    var upgraded_count: usize = 0;
    while (lines.next()) |line| {
        if (!first) try out.append(gpa, '\n');
        first = false;

        const trimmed = std.mem.trim(u8, line, " \t\r");
        if (std.mem.startsWith(u8, trimmed, "@export(&__c2z_wasm_ext_vars.slot_") and
            std.mem.indexOf(u8, trimmed, ".linkage = .weak") != null)
        {
            if (std.mem.indexOf(u8, trimmed, ".name = \"")) |nm_pos| {
                const after_nm = trimmed[nm_pos + 9 ..];
                if (std.mem.indexOfScalar(u8, after_nm, '"')) |end_q| {
                    const sym = after_nm[0..end_q];
                    const repl = try std.fmt.allocPrint(
                        gpa,
                        "        if (!(@hasDecl(@import(\"root\"), \"__c2z_hasStrongSym\") and @import(\"root\").__c2z_hasStrongSym(\"{s}\"))) {s}",
                        .{ sym, trimmed },
                    );
                    defer gpa.free(repl);
                    try out.appendSlice(gpa, repl);
                    upgraded_count += 1;
                    continue;
                }
            }
        }
        try out.appendSlice(gpa, line);
    }

    stats.shims_upgraded_for_multitu += upgraded_count;
    return try out.toOwnedSlice(gpa);
}

// ============================================================================
// Multi-TU Sibling Engine Group Specifications & Bundle Synthesizer
// ============================================================================

pub const MultiTuGroupId = enum {
    kissfft,
    libccd,
    tinygl,
    plutovg,
    renderer,
    ik,
    libfixmath,

    pub fn name(self: MultiTuGroupId) []const u8 {
        return @tagName(self);
    }

    pub fn suiteExportName(self: MultiTuGroupId) []const u8 {
        return switch (self) {
            .kissfft => "c41_run_kissfft_suite",
            .libccd => "c41_run_libccd_suite",
            .tinygl => "c41_run_tinygl_suite",
            .plutovg => "c41_run_plutovg_suite",
            .renderer => "c41_run_renderer_suite",
            .ik => "c41_run_ik_suite",
            .libfixmath => "c41_run_libfixmath_suite",
        };
    }

    pub fn units(self: MultiTuGroupId) []const []const u8 {
        return switch (self) {
            .kissfft => &.{ "kissfft", "kissfftr" },
            .libccd => &.{ "libccd_vec3", "libccd_ccd", "libccd_mpr" },
            .tinygl => &.{
                "tinygl_zmath",
                "tinygl_matrix",
                "tinygl_clip",
                "tinygl_light",
                "tinygl_zline",
                "tinygl_ztriangle",
                "tinygl_zbuffer",
                "tinygl_image_util",
            },
            .plutovg => &.{
                "plutovg_matrix",
                "plutovg_ft_math",
                "plutovg_ft_raster",
                "plutovg_ft_stroker",
                "plutovg_blend",
            },
            .renderer => &.{
                "renderer_maths",
                "renderer_darray",
                "renderer_camera",
                "renderer_graphics",
            },
            .ik => &.{ "ik_quat", "ik_fabrik" },
            .libfixmath => &.{ "libfixmath_fix16", "libfixmath_sqrt", "libfixmath_trig" },
        };
    }
};

pub const ALL_GROUPS = [_]MultiTuGroupId{
    .kissfft,
    .libccd,
    .tinygl,
    .plutovg,
    .renderer,
    .ik,
    .libfixmath,
};

pub fn collectStrongExportSymbols(gpa: Allocator, shim_texts: []const []const u8) ![][]u8 {
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    defer seen.deinit(gpa);
    var out: std.ArrayListUnmanaged([]u8) = .empty;
    errdefer {
        for (out.items) |s| gpa.free(s);
        out.deinit(gpa);
    }

    for (shim_texts) |txt| {
        var lines = std.mem.splitScalar(u8, txt, '\n');
        while (lines.next()) |line| {
            const tr = std.mem.trim(u8, line, " \t\r");
            if (std.mem.startsWith(u8, tr, "pub export fn ")) {
                const rest = tr["pub export fn ".len..];
                if (std.mem.indexOfScalar(u8, rest, '(')) |lp| {
                    const nm = std.mem.trim(u8, rest[0..lp], " \t");
                    if (nm.len > 0 and !seen.contains(nm)) {
                        const dup = try gpa.dupe(u8, nm);
                        try seen.put(gpa, dup, {});
                        try out.append(gpa, dup);
                    }
                }
            } else if (std.mem.indexOf(u8, tr, "@export(") != null and std.mem.indexOf(u8, tr, ".linkage = .weak") == null) {
                if (std.mem.indexOf(u8, tr, ".name = \"")) |np| {
                    const after = tr[np + 9 ..];
                    if (std.mem.indexOfScalar(u8, after, '"')) |eq| {
                        const nm = after[0..eq];
                        if (nm.len > 0 and !seen.contains(nm)) {
                            const dup = try gpa.dupe(u8, nm);
                            try seen.put(gpa, dup, {});
                            try out.append(gpa, dup);
                        }
                    }
                }
            }
        }
    }
    return try out.toOwnedSlice(gpa);
}

pub fn freeSymbolList(gpa: Allocator, syms: [][]u8) void {
    for (syms) |s| gpa.free(s);
    gpa.free(syms);
}

const SHARED_BUNDLE_ALLOC_GLUE =
    \\fn c41DefaultAllocator() @import("std").mem.Allocator {
    \\    const b = @import("builtin");
    \\    if (b.cpu.arch.isWasm()) return @import("std").heap.wasm_allocator;
    \\    if (b.link_libc) return @import("std").heap.c_allocator;
    \\    return @import("std").heap.page_allocator;
    \\}
    \\fn c41HeapAlloc(sz: usize) ?*anyopaque {
    \\    const gpa = c41DefaultAllocator();
    \\    const hdr: usize = 16;
    \\    const total_ov = @addWithOverflow(sz, hdr);
    \\    if (total_ov[1] != 0) return null;
    \\    const total = total_ov[0];
    \\    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
    \\    @import("std").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
    \\    return &raw[hdr];
    \\}
    \\fn c41HeapFree(ptr: ?*anyopaque) void {
    \\    const p = ptr orelse return;
    \\    const gpa = c41DefaultAllocator();
    \\    const hdr: usize = 16;
    \\    const base = @as([*]u8, @ptrCast(p)) - hdr;
    \\    const total = @import("std").mem.readInt(usize, base[0..@sizeOf(usize)], .little);
    \\    gpa.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());
    \\}
    \\
;

fn groupCompanionAndSuiteCode(group: MultiTuGroupId) []const u8 {
    return switch (group) {
        .kissfft =>
        // 2 TUs: kissfft + kissfftr (0 companion symbols needed!)
        SHARED_BUNDLE_ALLOC_GLUE ++
            \\pub export fn c41_run_kissfft_suite() callconv(.c) i32 {
            \\    const std = @import("std");
            \\    const r_abi = @import("kissfftr_c_abi.zig");
            \\    const r_core = @import("kissfftr.zig");
            \\    const nfft: i32 = 16;
            \\    var len_q: usize = 0;
            \\    _ = r_abi.kiss_fftr_alloc(nfft, 0, null, &len_q);
            \\    if (len_q == 0) return -1;
            \\    const fwd_cfg = r_abi.kiss_fftr_alloc(nfft, 0, null, null);
            \\    const inv_cfg = r_abi.kiss_fftr_alloc(nfft, 1, null, null);
            \\    if (fwd_cfg == null or inv_cfg == null) return -2;
            \\    defer c41HeapFree(fwd_cfg);
            \\    defer c41HeapFree(inv_cfg);
            \\    var td_in: [16]f32 = undefined;
            \\    for (0..16) |n| {
            \\        const ang: f32 = (@as(f32, @floatFromInt(n)) * 2.0 * std.math.pi) / 16.0;
            \\        td_in[n] = 1.0 + 2.0 * @cos(ang) + 0.5 * @sin(2.0 * ang);
            \\    }
            \\    var fd: [9]r_core.kiss_fft_cpx = std.mem.zeroes([9]r_core.kiss_fft_cpx);
            \\    r_abi.kiss_fftr(fwd_cfg, &td_in, &fd);
            \\    if (@abs(fd[0].r - 16.0) > 1e-3) return -3;
            \\    if (@abs(fd[1].r - 16.0) > 1e-3) return -4;
            \\    if (@abs(fd[2].i + 4.0) > 1e-3) return -5;
            \\    var td_out: [16]f32 = std.mem.zeroes([16]f32);
            \\    r_abi.kiss_fftri(inv_cfg, &fd, &td_out);
            \\    for (0..16) |n| {
            \\        const rec = td_out[n] / 16.0;
            \\        if (@abs(rec - td_in[n]) > 1e-4) return -6;
            \\    }
            \\    return @as(i32, @intFromFloat(@round(fd[0].r * 100.0 + fd[1].r * 10.0 - fd[2].i)));
            \\}
            \\
        ,
        .libfixmath =>
        // 3 TUs: libfixmath_fix16 + libfixmath_sqrt + libfixmath_trig (0 companion symbols needed!)
        \\pub export fn c41_run_libfixmath_suite() callconv(.c) i32 {
        \\    const fx16 = @import("libfixmath_fix16_c_abi.zig");
        \\    const fsq = @import("libfixmath_sqrt_c_abi.zig");
        \\    const ftr = @import("libfixmath_trig_c_abi.zig");
        \\    var acc: i64 = 0;
        \\    for (0..16) |k| {
        \\        const angle: i32 = @as(i32, @intCast(k)) * 12868;
        \\        const s = ftr.fix16_sin(angle);
        \\        const c = ftr.fix16_cos(angle);
        \\        const s2 = fx16.fix16_mul(s, s);
        \\        const c2 = fx16.fix16_mul(c, c);
        \\        const sum = fx16.fix16_add(s2, c2);
        \\        const mag = fsq.fix16_sqrt(sum);
        \\        const diff = if (mag >= 65536) mag - 65536 else 65536 - mag;
        \\        if (diff > 128) return -1;
        \\        acc += mag;
        \\    }
        \\    const q_atan = ftr.fix16_atan2(65536, 65536);
        \\    const pi_div_4: i32 = 51472;
        \\    const adiff = if (q_atan >= pi_div_4) q_atan - pi_div_4 else pi_div_4 - q_atan;
        \\    if (adiff > 64) return -2;
        \\    return @as(i32, @intCast((acc >> 8) + q_atan));
        \\}
        \\
        ,
        .plutovg =>
        // 5 TUs: plutovg_matrix + plutovg_ft_math + plutovg_ft_raster + plutovg_ft_stroker + plutovg_blend
        \\const PlutoSpanSink = struct {
        \\    spans: [128]@import("plutovg_blend.zig").plutovg_span_t = @import("std").mem.zeroes([128]@import("plutovg_blend.zig").plutovg_span_t),
        \\    count: i32 = 0,
        \\};
        \\fn c41PlutoSpanCb(count: i32, spans: ?*const @import("plutovg_ft_raster.zig").PVG_FT_Span, user: ?*anyopaque) callconv(.c) void {
        \\    const sink: *PlutoSpanSink = @ptrCast(@alignCast(user.?));
        \\    const sp_arr: [*]const @import("plutovg_ft_raster.zig").PVG_FT_Span = @ptrCast(spans.?);
        \\    const n: usize = @intCast(if (count > 0) count else 0);
        \\    for (0..n) |i| {
        \\        if (sink.count < 128) {
        \\            const idx: usize = @intCast(sink.count);
        \\            sink.spans[idx] = .{
        \\                .x = sp_arr[i].x,
        \\                .len = sp_arr[i].len,
        \\                .y = sp_arr[i].y,
        \\                .coverage = sp_arr[i].coverage,
        \\            };
        \\            sink.count += 1;
        \\        }
        \\    }
        \\}
        \\pub export fn c41_run_plutovg_suite() callconv(.c) i32 {
        \\    const std = @import("std");
        \\    const m_abi = @import("plutovg_matrix_c_abi.zig");
        \\    const s_abi = @import("plutovg_ft_stroker_c_abi.zig");
        \\    const s_core = @import("plutovg_ft_stroker.zig");
        \\    const r_abi = @import("plutovg_ft_raster_c_abi.zig");
        \\    const r_core = @import("plutovg_ft_raster.zig");
        \\    const b_abi = @import("plutovg_blend_c_abi.zig");
        \\    const b_core = @import("plutovg_blend.zig");
        \\
        \\    var stroker: s_core.PVG_FT_Stroker = null;
        \\    if (s_abi.PVG_FT_Stroker_New(&stroker) != 0 or stroker == null) return -1;
        \\    defer s_abi.PVG_FT_Stroker_Done(stroker);
        \\    s_abi.PVG_FT_Stroker_Set(stroker, 2 * 64, 0, 0, 65536);
        \\    var p0: s_core.PVG_FT_Vector = .{ .x = 3 * 64, .y = 3 * 64 };
        \\    var p1: s_core.PVG_FT_Vector = .{ .x = 12 * 64, .y = 3 * 64 };
        \\    var p2: s_core.PVG_FT_Vector = .{ .x = 12 * 64, .y = 12 * 64 };
        \\    if (s_abi.PVG_FT_Stroker_BeginSubPath(stroker, &p0, 1) != 0) return -2;
        \\    if (s_abi.PVG_FT_Stroker_LineTo(stroker, &p1) != 0) return -3;
        \\    if (s_abi.PVG_FT_Stroker_LineTo(stroker, &p2) != 0) return -4;
        \\    if (s_abi.PVG_FT_Stroker_EndSubPath(stroker) != 0) return -5;
        \\
        \\    var num_pts: s_core.PVG_FT_UInt = 0;
        \\    var num_cnt: s_core.PVG_FT_UInt = 0;
        \\    if (s_abi.PVG_FT_Stroker_GetCounts(stroker, &num_pts, &num_cnt) != 0) return -6;
        \\    if (num_pts == 0 or num_cnt == 0 or num_pts > 128 or num_cnt > 16) return -7;
        \\
        \\    var pts_buf: [128]s_core.PVG_FT_Vector = std.mem.zeroes([128]s_core.PVG_FT_Vector);
        \\    var tags_buf: [128]u8 = std.mem.zeroes([128]u8);
        \\    var cnt_buf: [16]i32 = std.mem.zeroes([16]i32);
        \\    var cflg_buf: [16]u8 = std.mem.zeroes([16]u8);
        \\    var st_outline: s_core.PVG_FT_Outline = .{
        \\        .n_contours = 0,
        \\        .n_points = 0,
        \\        .points = &pts_buf,
        \\        .tags = &tags_buf,
        \\        .contours = &cnt_buf,
        \\        .contours_flag = &cflg_buf,
        \\        .flags = 0,
        \\    };
        \\    s_abi.PVG_FT_Stroker_Export(stroker, &st_outline);
        \\
        \\    var ras_outline: r_core.PVG_FT_Outline = .{
        \\        .n_contours = st_outline.n_contours,
        \\        .n_points = st_outline.n_points,
        \\        .points = @ptrCast(&pts_buf),
        \\        .tags = &tags_buf,
        \\        .contours = &cnt_buf,
        \\        .contours_flag = &cflg_buf,
        \\        .flags = st_outline.flags,
        \\    };
        \\    if (r_abi.PVG_FT_Outline_Check(&ras_outline) != 0) return -8;
        \\
        \\    var sink: PlutoSpanSink = .{};
        \\    var rparams: r_abi.CAbi_PVG_FT_Raster_Params = .{
        \\        .source = &ras_outline,
        \\        .flags = 3,
        \\        .gray_spans = &c41PlutoSpanCb,
        \\        .user = &sink,
        \\        .clip_box = .{ .xMin = 0, .yMin = 0, .xMax = 16, .yMax = 16 },
        \\    };
        \\    r_abi.PVG_FT_Raster_Render(&rparams);
        \\    if (sink.count <= 0) return -9;
        \\
        \\    var pixels: [16 * 16]u32 = std.mem.zeroes([16 * 16]u32);
        \\    b_abi.plutovg_memfill32(&pixels, 256, 0);
        \\    var surf: b_core.plutovg_surface_t = .{
        \\        .ref_count = 1,
        \\        .width = 16,
        \\        .height = 16,
        \\        .stride = 16 * 4,
        \\        .data = @ptrCast(&pixels),
        \\    };
        \\    var mat: @import("plutovg_matrix.zig").plutovg_matrix_t = .{};
        \\    m_abi.plutovg_matrix_init_identity(&mat);
        \\    m_abi.plutovg_matrix_scale(&mat, 1.0, 1.0);
        \\    var stops = [2]b_core.plutovg_gradient_stop_t{
        \\        .{ .offset = 0.0, .color = .{ .r = 1.0, .g = 0.2, .b = 0.1, .a = 1.0 } },
        \\        .{ .offset = 1.0, .color = .{ .r = 0.1, .g = 0.4, .b = 1.0, .a = 1.0 } },
        \\    };
        \\    var grad: b_core.plutovg_gradient_paint_t = .{
        \\        .base = .{ .ref_count = 1, .type = b_core.PLUTOVG_PAINT_TYPE_GRADIENT },
        \\        .type = b_core.PLUTOVG_GRADIENT_TYPE_LINEAR,
        \\        .spread = 0,
        \\        .matrix = .{ .a = mat.a, .b = mat.b, .c = mat.c, .d = mat.d, .e = mat.e, .f = mat.f },
        \\        .stops = &stops,
        \\        .nstops = 2,
        \\        .values = .{ 0.0, 0.0, 16.0, 16.0, 0.0, 0.0 },
        \\    };
        \\    var state: b_core.plutovg_state_t = std.mem.zeroes(b_core.plutovg_state_t);
        \\    state.paint = @ptrCast(&grad.base);
        \\    state.matrix = .{ .a = mat.a, .b = mat.b, .c = mat.c, .d = mat.d, .e = mat.e, .f = mat.f };
        \\    state.op = b_core.PLUTOVG_OPERATOR_SRC_OVER;
        \\    state.opacity = 1.0;
        \\    var canvas: b_core.plutovg_canvas_t = std.mem.zeroes(b_core.plutovg_canvas_t);
        \\    canvas.ref_count = 1;
        \\    canvas.surface = &surf;
        \\    canvas.state = &state;
        \\    var span_buf: b_core.plutovg_span_buffer_t = .{
        \\        .spans = .{ .data = &sink.spans, .size = sink.count, .capacity = 128 },
        \\        .x = 0,
        \\        .y = 0,
        \\        .w = 16,
        \\        .h = 16,
        \\    };
        \\    b_abi.plutovg_blend(&canvas, &span_buf);
        \\    var lit: i32 = 0;
        \\    for (pixels) |px| {
        \\        if (px != 0) lit += 1;
        \\    }
        \\    if (lit <= 0) return -10;
        \\    return lit * 100 + sink.count;
        \\}
        \\
        ,
        .renderer =>
        // 4 TUs: renderer_maths + renderer_darray + renderer_camera + renderer_graphics
        \\fn c41VertShader(attribs: ?*anyopaque, varyings: ?*anyopaque, uniforms: ?*anyopaque) callconv(.c) @import("renderer_graphics.zig").vec4_t {
        \\    _ = varyings;
        \\    _ = uniforms;
        \\    const pos: *const @import("renderer_graphics.zig").vec3_t = @ptrCast(@alignCast(attribs.?));
        \\    return .{ .x = pos.x, .y = pos.y, .z = pos.z, .w = 1.0 };
        \\}
        \\fn c41FragShader(varyings: ?*anyopaque, uniforms: ?*anyopaque, discard: [*c]i32, backface: i32) callconv(.c) @import("renderer_graphics.zig").vec4_t {
        \\    _ = varyings;
        \\    _ = uniforms;
        \\    _ = backface;
        \\    discard[0] = 0;
        \\    return .{ .x = 0.8, .y = 0.4, .z = 0.2, .w = 1.0 };
        \\}
        \\pub export fn c41_run_renderer_suite() callconv(.c) i32 {
        \\    const c_abi = @import("renderer_camera_c_abi.zig");
        \\    const d_abi = @import("renderer_darray_c_abi.zig");
        \\    const g_abi = @import("renderer_graphics_c_abi.zig");
        \\    const g_core = @import("renderer_graphics.zig");
        \\
        \\    const cam = c_abi.camera_create(.{ .x = 0.0, .y = 0.0, .z = 3.0 }, .{ .x = 0.0, .y = 0.0, .z = 0.0 }, 1.0);
        \\    if (cam == null) return -1;
        \\    defer c_abi.camera_release(cam);
        \\    const view_m = c_abi.camera_get_view_matrix(cam);
        \\    const proj_m = c_abi.camera_get_proj_matrix(cam);
        \\    if (proj_m.m[0][0] <= 0.0 or view_m.m[3][3] != 1.0) return -2;
        \\
        \\    var arr: ?*anyopaque = null;
        \\    arr = d_abi.darray_hold(arr, 3, @sizeOf(g_core.vec3_t));
        \\    if (d_abi.darray_size(arr) != 3) return -3;
        \\    const verts: [*]g_core.vec3_t = @ptrCast(@alignCast(arr.?));
        \\    verts[0] = .{ .x = -0.6, .y = -0.6, .z = 0.0 };
        \\    verts[1] = .{ .x = 0.6, .y = -0.6, .z = 0.0 };
        \\    verts[2] = .{ .x = 0.0, .y = 0.6, .z = 0.0 };
        \\    defer d_abi.darray_free(arr);
        \\
        \\    const fb = g_abi.framebuffer_create(16, 16);
        \\    if (fb == null) return -4;
        \\    const fb_ref: *g_core.framebuffer_t = @ptrCast(@alignCast(fb.?));
        \\    defer g_abi.framebuffer_release(fb_ref);
        \\    g_abi.framebuffer_clear_color(fb_ref, .{ .x = 0.0, .y = 0.0, .z = 0.0, .w = 0.0 });
        \\    g_abi.framebuffer_clear_depth(fb_ref, 1.0);
        \\
        \\    const prog = g_abi.program_create(&c41VertShader, &c41FragShader, @sizeOf(g_core.vec3_t), 4, 16, 1, 0);
        \\    if (prog == null) return -5;
        \\    const prog_ref: *g_core.program_t = @ptrCast(@alignCast(prog.?));
        \\    defer g_abi.program_release(prog_ref);
        \\    for (0..3) |i| {
        \\        const dst: *g_core.vec3_t = @ptrCast(@alignCast(g_abi.program_get_attribs(prog_ref, @intCast(i)).?));
        \\        dst.* = verts[i];
        \\    }
        \\    g_abi.graphics_draw_triangle(fb_ref, prog_ref);
        \\
        \\    var lit: i32 = 0;
        \\    for (0..(16 * 16)) |px| {
        \\        const r = fb_ref.color_buffer[px * 4];
        \\        if (r > 0) lit += 1;
        \\    }
        \\    if (lit <= 0) return -6;
        \\    return lit * 10 + d_abi.darray_size(arr);
        \\}
        \\
        ,
        .libccd =>
        // 3 TUs: libccd_vec3 + libccd_ccd + libccd_mpr + freestanding __ccdSupport & EPA polytope
        SHARED_BUNDLE_ALLOC_GLUE ++
            \\const ccd_core = @import("libccd_ccd.zig");
            \\const ccd_v3_abi = @import("libccd_vec3_c_abi.zig");
            \\const ccd_v3_core = @import("libccd_vec3.zig");
            \\const CCD_PT_VERTEX_K: i32 = 1;
            \\const CCD_PT_EDGE_K: i32 = 2;
            \\const CCD_PT_FACE_K: i32 = 3;
            \\
            \\fn c41ListInit(l: *ccd_core.ccd_list_t) void {
            \\    l.next = l;
            \\    l.prev = l;
            \\}
            \\fn c41ListAppend(l: *ccd_core.ccd_list_t, n: *ccd_core.ccd_list_t) void {
            \\    const prev_ref: *ccd_core.ccd_list_t = @ptrCast(@alignCast(l.prev.?));
            \\    n.prev = l.prev;
            \\    n.next = l;
            \\    prev_ref.next = n;
            \\    l.prev = n;
            \\}
            \\pub export fn __ccdSupport(obj1: ?*const anyopaque, obj2: ?*const anyopaque, _dir: [*c]const ccd_core.ccd_vec3_t, ccd: [*c]const ccd_core.ccd_t, supp: [*c]ccd_core.ccd_support_t) callconv(.c) void {
            \\    const dir_in: *const ccd_core.ccd_vec3_t = @ptrCast(@alignCast(_dir.?));
            \\    const ccd_ref: *const ccd_core.ccd_t = @ptrCast(@alignCast(ccd.?));
            \\    const supp_ref: *ccd_core.ccd_support_t = @ptrCast(@alignCast(supp.?));
            \\    var dir: ccd_core.ccd_vec3_t = dir_in.*;
            \\    var dir_neg: ccd_core.ccd_vec3_t = .{ .v = .{ -dir.v[0], -dir.v[1], -dir.v[2] } };
            \\    ccd_ref.support1.?(obj1, &dir, &supp_ref.v1);
            \\    ccd_ref.support2.?(obj2, &dir_neg, &supp_ref.v2);
            \\    supp_ref.v.v[0] = supp_ref.v1.v[0] - supp_ref.v2.v[0];
            \\    supp_ref.v.v[1] = supp_ref.v1.v[1] - supp_ref.v2.v[1];
            \\    supp_ref.v.v[2] = supp_ref.v1.v[2] - supp_ref.v2.v[2];
            \\}
            \\fn c41UpdateDist(pt: *ccd_core.ccd_pt_t, el: *ccd_core.ccd_pt_el_t) void {
            \\    const orig_ptr: ?*const ccd_v3_core.ccd_vec3_t = if (ccd_v3_core.ccd_vec3_origin == null) null else @ptrCast(@alignCast(ccd_v3_core.ccd_vec3_origin.?));
            \\    if (el.type == CCD_PT_VERTEX_K) {
            \\        const v: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(el));
            \\        v.dist = v.v.v.v[0] * v.v.v.v[0] + v.v.v.v[1] * v.v.v.v[1] + v.v.v.v[2] * v.v.v.v[2];
            \\        v.witness = v.v.v;
            \\    } else if (el.type == CCD_PT_EDGE_K) {
            \\        const e: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(el));
            \\        const va: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(e.vertex[0].?));
            \\        const vb: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(e.vertex[1].?));
            \\        e.dist = ccd_v3_abi.ccdVec3PointSegmentDist2(orig_ptr, @ptrCast(&va.v.v), @ptrCast(&vb.v.v), @ptrCast(&e.witness));
            \\    } else if (el.type == CCD_PT_FACE_K) {
            \\        const f: *ccd_core.ccd_pt_face_t = @ptrCast(@alignCast(el));
            \\        const e0: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(f.edge[0].?));
            \\        const e1: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(f.edge[1].?));
            \\        const va: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(e0.vertex[0].?));
            \\        const vb: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(e0.vertex[1].?));
            \\        const vc_raw = if (e1.vertex[0] != e0.vertex[0] and e1.vertex[0] != e0.vertex[1]) e1.vertex[0] else e1.vertex[1];
            \\        const vc: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(vc_raw.?));
            \\        f.dist = ccd_v3_abi.ccdVec3PointTriDist2(orig_ptr, @ptrCast(&va.v.v), @ptrCast(&vb.v.v), @ptrCast(&vc.v.v), @ptrCast(&f.witness));
            \\    }
            \\    if (false) {
            \\        pt.nearest = el;
            \\        pt.nearest_dist = el.dist;
            \\        pt.nearest_type = el.type;
            \\    }
            \\}
            \\pub export fn ccdPtInit(pt: [*c]ccd_core.ccd_pt_t) callconv(.c) void {
            \\    const pt_ref: *ccd_core.ccd_pt_t = @ptrCast(@alignCast(pt.?));
            \\    c41ListInit(&pt_ref.vertices);
            \\    c41ListInit(&pt_ref.edges);
            \\    c41ListInit(&pt_ref.faces);
            \\    pt_ref.nearest = null;
            \\    pt_ref.nearest_dist = 1.7976931348623157e+308;
            \\    pt_ref.nearest_type = 0;
            \\}
            \\pub export fn ccdPtDestroy(pt: [*c]ccd_core.ccd_pt_t) callconv(.c) void {
            \\    const pt_ref: *ccd_core.ccd_pt_t = @ptrCast(@alignCast(pt.?));
            \\    const f_off = @offsetOf(ccd_core.ccd_pt_face_t, "list");
            \\    while (@intFromPtr(pt_ref.faces.next) != @intFromPtr(&pt_ref.faces)) {
            \\        const node: [*]u8 = @ptrCast(pt_ref.faces.next.?);
            \\        const f: *ccd_core.ccd_pt_face_t = @ptrCast(@alignCast(node - f_off));
            \\        _ = ccd_core.ccdPtDelFace(pt_ref, f);
            \\    }
            \\    const e_off = @offsetOf(ccd_core.ccd_pt_edge_t, "list");
            \\    while (@intFromPtr(pt_ref.edges.next) != @intFromPtr(&pt_ref.edges)) {
            \\        const node: [*]u8 = @ptrCast(pt_ref.edges.next.?);
            \\        const e: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(node - e_off));
            \\        e.faces[0] = null;
            \\        e.faces[1] = null;
            \\        _ = ccd_core.ccdPtDelEdge(pt_ref, e);
            \\    }
            \\    const v_off = @offsetOf(ccd_core.ccd_pt_vertex_t, "list");
            \\    while (@intFromPtr(pt_ref.vertices.next) != @intFromPtr(&pt_ref.vertices)) {
            \\        const node: [*]u8 = @ptrCast(pt_ref.vertices.next.?);
            \\        const v: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(node - v_off));
            \\        ccd_core.ccdListDel(&v.list);
            \\        c41HeapFree(v);
            \\    }
            \\}
            \\pub export fn ccdPtAddVertex(pt: [*c]ccd_core.ccd_pt_t, v: [*c]const ccd_core.ccd_support_t) callconv(.c) [*c]ccd_core.ccd_pt_vertex_t {
            \\    const pt_ref: *ccd_core.ccd_pt_t = @ptrCast(@alignCast(pt.?));
            \\    const v_ref: *const ccd_core.ccd_support_t = @ptrCast(@alignCast(v.?));
            \\    const vert_raw = c41HeapAlloc(@sizeOf(ccd_core.ccd_pt_vertex_t)) orelse return null;
            \\    const vert: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(vert_raw));
            \\    vert.* = @import("std").mem.zeroes(ccd_core.ccd_pt_vertex_t);
            \\    vert.type = CCD_PT_VERTEX_K;
            \\    vert.v = v_ref.*;
            \\    c41ListInit(&vert.edges);
            \\    c41ListAppend(&pt_ref.vertices, &vert.list);
            \\    c41UpdateDist(pt_ref, @ptrCast(vert));
            \\    return vert;
            \\}
            \\pub export fn ccdPtAddEdge(pt: [*c]ccd_core.ccd_pt_t, v1: [*c]ccd_core.ccd_pt_vertex_t, v2: [*c]ccd_core.ccd_pt_vertex_t) callconv(.c) [*c]ccd_core.ccd_pt_edge_t {
            \\    if (pt == null or v1 == null or v2 == null) return null;
            \\    const pt_ref: *ccd_core.ccd_pt_t = @ptrCast(@alignCast(pt.?));
            \\    const v1_ref: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(v1.?));
            \\    const v2_ref: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(v2.?));
            \\    const edge_raw = c41HeapAlloc(@sizeOf(ccd_core.ccd_pt_edge_t)) orelse return null;
            \\    const edge: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(edge_raw));
            \\    edge.* = @import("std").mem.zeroes(ccd_core.ccd_pt_edge_t);
            \\    edge.type = CCD_PT_EDGE_K;
            \\    edge.vertex[0] = v1_ref;
            \\    edge.vertex[1] = v2_ref;
            \\    edge.faces[0] = null;
            \\    edge.faces[1] = null;
            \\    c41ListAppend(&pt_ref.edges, &edge.list);
            \\    c41ListAppend(&v1_ref.edges, &edge.vertex_list[0]);
            \\    c41ListAppend(&v2_ref.edges, &edge.vertex_list[1]);
            \\    c41UpdateDist(pt_ref, @ptrCast(edge));
            \\    return edge;
            \\}
            \\pub export fn ccdPtAddFace(pt: [*c]ccd_core.ccd_pt_t, e1: [*c]ccd_core.ccd_pt_edge_t, e2: [*c]ccd_core.ccd_pt_edge_t, e3: [*c]ccd_core.ccd_pt_edge_t) callconv(.c) [*c]ccd_core.ccd_pt_face_t {
            \\    if (pt == null or e1 == null or e2 == null or e3 == null) return null;
            \\    const pt_ref: *ccd_core.ccd_pt_t = @ptrCast(@alignCast(pt.?));
            \\    const e1_ref: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(e1.?));
            \\    const e2_ref: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(e2.?));
            \\    const e3_ref: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(e3.?));
            \\    const face_raw = c41HeapAlloc(@sizeOf(ccd_core.ccd_pt_face_t)) orelse return null;
            \\    const face: *ccd_core.ccd_pt_face_t = @ptrCast(@alignCast(face_raw));
            \\    face.* = @import("std").mem.zeroes(ccd_core.ccd_pt_face_t);
            \\    face.type = CCD_PT_FACE_K;
            \\    face.edge[0] = e1_ref;
            \\    face.edge[1] = e2_ref;
            \\    face.edge[2] = e3_ref;
            \\    const edges_arr = [3]*ccd_core.ccd_pt_edge_t{ e1_ref, e2_ref, e3_ref };
            \\    for (edges_arr) |er| {
            \\        if (er.faces[0] == null) er.faces[0] = face else er.faces[1] = face;
            \\    }
            \\    c41ListAppend(&pt_ref.faces, &face.list);
            \\    c41UpdateDist(pt_ref, @ptrCast(face));
            \\    return face;
            \\}
            \\pub export fn ccdPtNearest(pt: [*c]ccd_core.ccd_pt_t) callconv(.c) [*c]ccd_core.ccd_pt_el_t {
            \\    const pt_ref: *ccd_core.ccd_pt_t = @ptrCast(@alignCast(pt.?));
            \\    _ = &pt_ref;
            \\    pt_ref.nearest_dist = 1.7976931348623157e+308;
            \\    pt_ref.nearest = null;
            \\    const v_off = @offsetOf(ccd_core.ccd_pt_vertex_t, "list");
            \\    var cur = pt_ref.vertices.next;
            \\    while (@intFromPtr(cur) != @intFromPtr(&pt_ref.vertices)) {
            \\        const cur_ref: *ccd_core.ccd_list_t = @ptrCast(@alignCast(cur.?));
            \\        const v_chk: *ccd_core.ccd_pt_vertex_t = @ptrCast(@alignCast(@as([*]u8, @ptrCast(cur_ref)) - v_off)); if (@intFromPtr(v_chk.edges.next) != @intFromPtr(&v_chk.edges)) { cur = cur_ref.next; continue; } const el: *ccd_core.ccd_pt_el_t = @ptrCast(v_chk);
            \\        if (el.dist < pt_ref.nearest_dist) {
            \\            pt_ref.nearest_dist = el.dist;
            \\            pt_ref.nearest = el;
            \\            pt_ref.nearest_type = el.type;
            \\        }
            \\        cur = cur_ref.next;
            \\    }
            \\    const e_off = @offsetOf(ccd_core.ccd_pt_edge_t, "list");
            \\    cur = pt_ref.edges.next;
            \\    while (@intFromPtr(cur) != @intFromPtr(&pt_ref.edges)) {
            \\        const cur_ref: *ccd_core.ccd_list_t = @ptrCast(@alignCast(cur.?));
            \\        const e: *ccd_core.ccd_pt_edge_t = @ptrCast(@alignCast(@as([*]u8, @ptrCast(cur_ref)) - e_off));
            \\        if (true) {
            \\            const el: *ccd_core.ccd_pt_el_t = @ptrCast(e);
            \\            if (el.dist < pt_ref.nearest_dist) {
            \\                pt_ref.nearest_dist = el.dist;
            \\                pt_ref.nearest = el;
            \\                pt_ref.nearest_type = el.type;
            \\            }
            \\        }
            \\        cur = cur_ref.next;
            \\    }
            \\    const f_off = @offsetOf(ccd_core.ccd_pt_face_t, "list");
            \\    cur = pt_ref.faces.next;
            \\    while (@intFromPtr(cur) != @intFromPtr(&pt_ref.faces)) {
            \\        const cur_ref: *ccd_core.ccd_list_t = @ptrCast(@alignCast(cur.?));
            \\        const el: *ccd_core.ccd_pt_el_t = @ptrCast(@alignCast(@as([*]u8, @ptrCast(cur_ref)) - f_off)); if (el.dist + 1e-11 >= pt_ref.nearest_dist) { cur = cur_ref.next; continue; }
            \\        if (el.dist < pt_ref.nearest_dist) {
            \\            pt_ref.nearest_dist = el.dist;
            \\            pt_ref.nearest = el;
            \\            pt_ref.nearest_type = el.type;
            \\        }
            \\        cur = cur_ref.next;
            \\    }
            \\    return pt_ref.nearest;
            \\}
            \\const C41Sphere = extern struct {
            \\    cx: f64,
            \\    cy: f64,
            \\    cz: f64,
            \\    radius: f64,
            \\};
            \\fn c41SphereSupport(obj: ?*const anyopaque, dir: ?*const ccd_core.ccd_vec3_t, vec: ?*ccd_core.ccd_vec3_t) callconv(.c) void {
            \\    const s: *const C41Sphere = @ptrCast(@alignCast(obj.?));
            \\    const d = dir.?;
            \\    const out = vec.?;
            \\    const len2 = d.v[0] * d.v[0] + d.v[1] * d.v[1] + d.v[2] * d.v[2];
            \\    if (len2 > 1e-24) {
            \\        const inv = s.radius / @sqrt(len2);
            \\        out.v[0] = s.cx + d.v[0] * inv;
            \\        out.v[1] = s.cy + d.v[1] * inv;
            \\        out.v[2] = s.cz + d.v[2] * inv;
            \\    } else {
            \\        out.v[0] = s.cx;
            \\        out.v[1] = s.cy;
            \\        out.v[2] = s.cz;
            \\    }
            \\}
            \\fn c41SphereCenter(obj: ?*const anyopaque, center: ?*ccd_core.ccd_vec3_t) callconv(.c) void {
            \\    const s: *const C41Sphere = @ptrCast(@alignCast(obj.?));
            \\    const c = center.?;
            \\    c.v[0] = s.cx;
            \\    c.v[1] = s.cy;
            \\    c.v[2] = s.cz;
            \\}
            \\pub export fn c41_run_libccd_suite() callconv(.c) i32 {
            \\    const gjk_abi = @import("libccd_ccd_c_abi.zig");
            \\    const mpr_abi = @import("libccd_mpr_c_abi.zig");
            \\    const mpr_core = @import("libccd_mpr.zig");
            \\    var ccd_gjk: ccd_core.ccd_t = .{
            \\        .first_dir = &gjk_abi.ccdFirstDirDefault,
            \\        .support1 = &c41SphereSupport,
            \\        .support2 = &c41SphereSupport,
            \\        .center1 = &c41SphereCenter,
            \\        .center2 = &c41SphereCenter,
            \\        .max_iterations = 100,
            \\        .epa_tolerance = 1e-4,
            \\        .mpr_tolerance = 1e-4,
            \\        .dist_tolerance = 1e-6,
            \\    };
            \\    const ccd_mpr: *const mpr_core.ccd_t = @ptrCast(&ccd_gjk);
            \\    const s1: C41Sphere = .{ .cx = 0.0, .cy = 0.0, .cz = 0.0, .radius = 1.0 };
            \\    const s2_hit: C41Sphere = .{ .cx = 1.2, .cy = 0.0, .cz = 0.0, .radius = 1.0 };
            \\    const s3_miss: C41Sphere = .{ .cx = 3.0, .cy = 0.0, .cz = 0.0, .radius = 1.0 };
            \\    if (gjk_abi.ccdGJKIntersect(&s1, &s2_hit, &ccd_gjk) == 0) return -1;
            \\    if (gjk_abi.ccdGJKIntersect(&s1, &s3_miss, &ccd_gjk) != 0) return -2;
            \\    if (mpr_abi.ccdMPRIntersect(&s1, &s2_hit, ccd_mpr) == 0) return -3;
            \\    if (mpr_abi.ccdMPRIntersect(&s1, &s3_miss, ccd_mpr) != 0) return -4;
            \\
            \\    var depth_mpr: f64 = 0.0;
            \\    var dir_mpr: mpr_core.ccd_vec3_t = .{};
            \\    var pos_mpr: mpr_core.ccd_vec3_t = .{};
            \\    if (mpr_abi.ccdMPRPenetration(&s1, &s2_hit, ccd_mpr, &depth_mpr, &dir_mpr, &pos_mpr) != 0) return -5;
            \\    if (@abs(depth_mpr - 0.8) > 0.02) return -6;
            \\
            \\    var depth_gjk: f64 = 0.0;
            \\    var dir_gjk: ccd_core.ccd_vec3_t = .{};
            \\    var pos_gjk: ccd_core.ccd_vec3_t = .{};
            \\    if (gjk_abi.ccdGJKPenetration(&s1, &s2_hit, &ccd_gjk, &depth_gjk, &dir_gjk, &pos_gjk) != 0) return -7;
            \\    if (@abs(depth_gjk - 0.8) > 0.02) return -8;
            \\    return @as(i32, @intFromFloat(@round((depth_mpr + depth_gjk) * 1000.0)));
            \\}
            \\
        ,
        .tinygl =>
        // 8 TUs: zmath + matrix + clip + light + zline + ztriangle + zbuffer + image_util + context/memory glue
        SHARED_BUNDLE_ALLOC_GLUE ++
            \\const tgl_clip_core = @import("tinygl_clip.zig");
            \\var g_tgl_ctx: tgl_clip_core.GLContext = @import("std").mem.zeroes(tgl_clip_core.GLContext);
            \\var g_tgl_stacks: [3][8]tgl_clip_core.M4 = @import("std").mem.zeroes([3][8]tgl_clip_core.M4);
            \\var g_tgl_ctx_ready: bool = false;
            \\
            \\pub inline fn c46GlMallocUninit(size: i32) ?*anyopaque {
            \\    if (size <= 0) return null;
            \\    return c41HeapAlloc(@intCast(size));
            \\}
            \\pub export fn gl_malloc(size: i32) callconv(.c) ?*anyopaque {
            \\    if (size <= 0) return null;
            \\    const p = c41HeapAlloc(@intCast(size)) orelse return null;
            \\    @memset(@as([*]u8, @ptrCast(p))[0..@intCast(size)], 0);
            \\    return p;
            \\}
            \\pub export fn gl_free(ptr: ?*anyopaque) callconv(.c) void {
            \\    c41HeapFree(ptr);
            \\}
            \\pub inline fn c46Inline_gl_get_context() [*c]tgl_clip_core.GLContext {
            \\    return &g_tgl_ctx;
            \\}
            \\pub export fn gl_get_context() callconv(.c) [*c]tgl_clip_core.GLContext {
            \\    return c46Inline_gl_get_context();
            \\}
            \\pub inline fn c46Inline_clampf(a: f32, min_v: f32, max_v: f32) f32 {
            \\    if (a < min_v) return min_v;
            \\    if (a > max_v) return max_v;
            \\    return a;
            \\}
            \\pub export fn clampf(a: f32, min_v: f32, max_v: f32) callconv(.c) f32 {
            \\    return c46Inline_clampf(a, min_v, max_v);
            \\}
            \\pub inline fn c46Inline_gl_V3_Norm_Fast(a: [*c]tgl_clip_core.V3) i32 {
            \\    const ar: *tgl_clip_core.V3 = @ptrCast(@alignCast(a.?));
            \\    const n2 = ar.v[0] * ar.v[0] + ar.v[1] * ar.v[1] + ar.v[2] * ar.v[2];
            \\    if (n2 <= 1e-16) return 1;
            \\    const inv = 1.0 / @sqrt(n2);
            \\    ar.v[0] *= inv;
            \\    ar.v[1] *= inv;
            \\    ar.v[2] *= inv;
            \\    return 0;
            \\}
            \\pub export fn gl_V3_Norm_Fast(a: [*c]tgl_clip_core.V3) callconv(.c) i32 {
            \\    return c46Inline_gl_V3_Norm_Fast(a);
            \\}
            \\pub inline fn c46Inline_gl_clipcode(x: f32, y: f32, z: f32, w1: f32) i32 {
            \\    const w = w1 * 1.00001;
            \\    var c: i32 = 0;
            \\    if (x < -w) c |= 1;
            \\    if (x > w) c |= 2;
            \\    if (y < -w) c |= 4;
            \\    if (y > w) c |= 8;
            \\    if (z < -w) c |= 16;
            \\    if (z > w) c |= 32;
            \\    return c;
            \\}
            \\pub export fn gl_clipcode(x: f32, y: f32, z: f32, w1: f32) callconv(.c) i32 {
            \\    return c46Inline_gl_clipcode(x, y, z, w1);
            \\}
            \\pub inline fn c46Inline_gl_add_op(p: [*c]tgl_clip_core.GLParam) void {
            \\    _ = p;
            \\}
            \\pub export fn gl_add_op(p: [*c]tgl_clip_core.GLParam) callconv(.c) void {
            \\    c46Inline_gl_add_op(p);
            \\}
            \\pub inline fn c46Inline_gl_add_feedback(tok: f32, v1: [*c]tgl_clip_core.GLVertex, v2: [*c]tgl_clip_core.GLVertex, v3: [*c]tgl_clip_core.GLVertex, passthrough: f32) void {
            \\    _ = tok;
            \\    _ = v1;
            \\    _ = v2;
            \\    _ = v3;
            \\    _ = passthrough;
            \\}
            \\pub export fn gl_add_feedback(tok: f32, v1: [*c]tgl_clip_core.GLVertex, v2: [*c]tgl_clip_core.GLVertex, v3: [*c]tgl_clip_core.GLVertex, passthrough: f32) callconv(.c) void {
            \\    c46Inline_gl_add_feedback(tok, v1, v2, v3, passthrough);
            \\}
            \\pub export fn c41_run_tinygl_suite() callconv(.c) i32 {
            \\    const std = @import("std");
            \\    const zm_core = @import("tinygl_zmath.zig");
            \\    const mat_core = @import("tinygl_matrix.zig");
            \\    const lgt_core = @import("tinygl_light.zig");
            \\    const clp_abi = @import("tinygl_clip_c_abi.zig");
            \\    const zb_core = @import("tinygl_zbuffer.zig");
            \\    const im_core = @import("tinygl_image_util.zig");
            \\
            \\    if (!g_tgl_ctx_ready) {
            \\        g_tgl_ctx = std.mem.zeroes(tgl_clip_core.GLContext);
            \\        for (0..3) |si| {
            \\            g_tgl_ctx.matrix_stack[si] = &g_tgl_stacks[si];
            \\            g_tgl_ctx.matrix_stack_depth_max[si] = 8;
            \\        }
            \\        g_tgl_ctx.viewport.xsize = 32;
            \\        g_tgl_ctx.viewport.ysize = 32;
            \\        g_tgl_ctx.viewport.scale = .{ .v = .{ 16.0, 16.0, -32768.0 } };
            \\        g_tgl_ctx.viewport.trans = .{ .v = .{ 16.0, 16.0, 32768.0 } };
            \\        g_tgl_ctx.current_shade_model = 7425;
            \\        g_tgl_ctx.draw_triangle_front = @ptrCast(&clp_abi.gl_draw_triangle_fill);
            \\        g_tgl_ctx.draw_triangle_back = @ptrCast(&clp_abi.gl_draw_triangle_fill);
            \\        g_tgl_ctx.materials[0].ambient = .{ .v = .{ 0.2, 0.2, 0.2, 1.0 } };
            \\        g_tgl_ctx.materials[0].diffuse = .{ .v = .{ 0.8, 0.5, 0.3, 1.0 } };
            \\        g_tgl_ctx.ambient_light_model = .{ .v = .{ 0.5, 0.5, 0.5, 1.0 } };
            \\        g_tgl_ctx_ready = true;
            \\    }
            \\    _ = clp_abi;
            \\    for (0..3) |si| g_tgl_ctx.matrix_stack_ptr[si] = &g_tgl_stacks[si];
            \\    g_tgl_ctx.matrix_mode = 0;
            \\    g_tgl_ctx.matrix_model_projection_updated = 0;
            \\    const zb = zb_core.zbOpen(32, 32, 3, null);
            \\    if (zb == null) return -1;
            \\    const zb_ref: *zb_core.ZBuffer = @ptrCast(@alignCast(zb.?));
            \\    defer zb_core.zbClose(zb_ref);
            \\    zb_ref.depth_test = 1;
            \\    zb_ref.depth_write = 1;
            \\    zb_core.zbClear(zb, 1, 0, 1, 0, 0, 0);
            \\    g_tgl_ctx.zb = @ptrCast(zb_ref);
            \\
            \\    var ops: [4]mat_core.GLParam = undefined;
            \\    ops[0].i = 0;
            \\    ops[1].i = 5888;
            \\    mat_core.glopMatrixMode(&ops);
            \\    mat_core.glopLoadIdentity(&ops);
            \\    const m0_ptr: *zm_core.M4 = @ptrCast(@alignCast(g_tgl_ctx.matrix_stack_ptr[0].?));
            \\    if (zm_core.glM4IsId(m0_ptr) != 1) return -2;
            \\    ops[1].f = 0.25;
            \\    ops[2].f = -0.1;
            \\    ops[3].f = 0.0;
            \\    mat_core.glopTranslate(&ops);
            \\    if (zm_core.glM4IsId(m0_ptr) != 0) return -3;
            \\
            \\    var v_shade: lgt_core.GLVertex = undefined;
            \\    v_shade.normal = .{ .v = .{ 0.0, 0.0, 1.0 } };
            \\    v_shade.ec = .{ .v = .{ 0.0, 0.0, 0.0, 1.0 } };
            \\    v_shade.color = .{ .v = .{ 0.0, 0.0, 0.0, 1.0 } };
            \\    lgt_core.glShadeVertex(&v_shade);
            \\
            \\    var v0: tgl_clip_core.GLVertex = undefined;
            \\    var v1: tgl_clip_core.GLVertex = undefined;
            \\    var v2: tgl_clip_core.GLVertex = undefined;
            \\    v0.pc = .{ .v = .{ -0.5, -0.5, 0.0, 1.0 } };
            \\    v1.pc = .{ .v = .{ 0.5, -0.5, 0.0, 1.0 } };
            \\    v2.pc = .{ .v = .{ 0.0, 0.5, 0.0, 1.0 } };
            \\    v0.zp = .{ .x = 6, .y = 6, .z = 30000 << 14, .r = 16000000, .g = 2000000, .b = 2000000 };
            \\    v1.zp = .{ .x = 26, .y = 6, .z = 30000 << 14, .r = 2000000, .g = 16000000, .b = 2000000 };
            \\    v2.zp = .{ .x = 16, .y = 26, .z = 30000 << 14, .r = 2000000, .g = 2000000, .b = 16000000 };
            \\    v0.clip_code = 0;
            \\    v1.clip_code = 0;
            \\    v2.clip_code = 0;
            \\    v0.edge_flag = 1;
            \\    v1.edge_flag = 1;
            \\    v2.edge_flag = 1;
            \\    tgl_clip_core.glDrawTriangle(&v0, &v1, &v2);
            \\    tgl_clip_core.glDrawLine(&v0, &v2);
            \\    if (zb_ref.dirty_rect.valid == 0) return -4;
            \\
            \\    var src_rgb: [4 * 4 * 3]u8 = undefined;
            \\    for (0..src_rgb.len) |bi| src_rgb[bi] = @intCast((bi * 17 + 40) & 0xFF);
            \\    var dst_rgb: [8 * 8 * 3]u8 = undefined;
            \\    im_core.glResizeImage(&dst_rgb, 8, 8, &src_rgb, 4, 4);
            \\    var dst_argb: [64]u32 = undefined;
            \\    im_core.glConvertRGBTo8a8r8g8b(&dst_argb, &dst_rgb, 8, 8);
            \\    if (dst_argb[0] == 0) return -5;
            \\
            \\    const lit: i32 = zb_core.zbCountNonZeroPixels(zb_ref);
            \\    if (lit <= 0) return -6;
            \\    return lit * 10 + @as(i32, @intCast(zb_ref.dirty_rect.xmax - zb_ref.dirty_rect.xmin));
            \\}
            \\
        ,
        .ik =>
        // 2 TUs: ik_quat + ik_fabrik + freestanding ik_vec3_static_*, vector_get_element, & ik_transform_chain_list
        \\const ik_core = @import("ik_fabrik.zig");
        \\const ik_q_abi = @import("ik_quat_c_abi.zig");
        \\
        \\pub export fn vector_get_element(vec: [*c]const ik_core.struct_vector_t, index: u32) callconv(.c) ?*anyopaque {
        \\    if (vec == null) return null;
        \\    const vr: *const ik_core.struct_vector_t = @ptrCast(@alignCast(vec.?));
        \\    if (index >= vr.count or vr.data == null) return null;
        \\    const base: [*]u8 = @ptrCast(vr.data.?);
        \\    const off: usize = @as(usize, index) * @as(usize, vr.element_size);
        \\    return @ptrCast(base + off);
        \\}
        \\pub export fn ik_vec3_static_set_zero(v: [*c]f32) callconv(.c) void {
        \\    v[0] = 0.0;
        \\    v[1] = 0.0;
        \\    v[2] = 0.0;
        \\}
        \\pub export fn ik_vec3_static_set(dst: [*c]f32, src: [*c]const f32) callconv(.c) void {
        \\    dst[0] = src[0];
        \\    dst[1] = src[1];
        \\    dst[2] = src[2];
        \\}
        \\pub export fn ik_vec3_static_add_vec3(v1: [*c]f32, v2: [*c]const f32) callconv(.c) void {
        \\    v1[0] += v2[0];
        \\    v1[1] += v2[1];
        \\    v1[2] += v2[2];
        \\}
        \\pub export fn ik_vec3_static_sub_vec3(v1: [*c]f32, v2: [*c]const f32) callconv(.c) void {
        \\    v1[0] -= v2[0];
        \\    v1[1] -= v2[1];
        \\    v1[2] -= v2[2];
        \\}
        \\pub export fn ik_vec3_static_mul_scalar(v: [*c]f32, s: f32) callconv(.c) void {
        \\    v[0] *= s;
        \\    v[1] *= s;
        \\    v[2] *= s;
        \\}
        \\pub export fn ik_vec3_static_div_scalar(v: [*c]f32, s: f32) callconv(.c) void {
        \\    v[0] /= s;
        \\    v[1] /= s;
        \\    v[2] /= s;
        \\}
        \\pub export fn ik_vec3_static_dot(v1: [*c]const f32, v2: [*c]const f32) callconv(.c) f32 {
        \\    return v1[0] * v2[0] + v1[1] * v2[1] + v1[2] * v2[2];
        \\}
        \\pub export fn ik_vec3_static_length_squared(v: [*c]const f32) callconv(.c) f32 {
        \\    return ik_vec3_static_dot(v, v);
        \\}
        \\pub export fn ik_vec3_static_length(v: [*c]const f32) callconv(.c) f32 {
        \\    return @sqrt(ik_vec3_static_length_squared(v));
        \\}
        \\pub export fn ik_vec3_static_normalize(v: [*c]f32) callconv(.c) void {
        \\    const l = ik_vec3_static_length(v);
        \\    if (l > 1e-8) {
        \\        const inv = 1.0 / l;
        \\        v[0] *= inv;
        \\        v[1] *= inv;
        \\        v[2] *= inv;
        \\    }
        \\}
        \\pub export fn ik_vec3_static_cross(v1: [*c]f32, v2: [*c]const f32) callconv(.c) void {
        \\    const rx = v1[1] * v2[2] - v1[2] * v2[1];
        \\    const ry = v1[2] * v2[0] - v1[0] * v2[2];
        \\    const rz = v1[0] * v2[1] - v1[1] * v2[0];
        \\    v1[0] = rx;
        \\    v1[1] = ry;
        \\    v1[2] = rz;
        \\}
        \\pub export fn ik_vec3_static_rotate(v: [*c]f32, q: [*c]const f32) callconv(.c) void {
        \\    const tx = 2.0 * (q[1] * v[2] - q[2] * v[1]);
        \\    const ty = 2.0 * (q[2] * v[0] - q[0] * v[2]);
        \\    const tz = 2.0 * (q[0] * v[1] - q[1] * v[0]);
        \\    v[0] += q[3] * tx + (q[1] * tz - q[2] * ty);
        \\    v[1] += q[3] * ty + (q[2] * tx - q[0] * tz);
        \\    v[2] += q[3] * tz + (q[0] * ty - q[1] * tx);
        \\}
        \\pub export fn ik_transform_chain_list(chain_list: [*c]const ik_core.struct_vector_t, flags: u8) callconv(.c) void {
        \\    _ = chain_list;
        \\    _ = flags;
        \\}
        \\pub export fn c41_run_ik_suite() callconv(.c) i32 {
        \\    const std = @import("std");
        \\    const f_abi = @import("ik_fabrik_c_abi.zig");
        \\    if (f_abi.ik_solver_FABRIK_type_size() == 0) return -1;
        \\
        \\    var n_base: ik_core.struct_ik_node_FABRIK_t = std.mem.zeroes(ik_core.struct_ik_node_FABRIK_t);
        \\    var n_mid: ik_core.struct_ik_node_FABRIK_t = std.mem.zeroes(ik_core.struct_ik_node_FABRIK_t);
        \\    var n_tip: ik_core.struct_ik_node_FABRIK_t = std.mem.zeroes(ik_core.struct_ik_node_FABRIK_t);
        \\    ik_q_abi.ik_quat_static_set_identity(&n_base.unnamed_0.unnamed_0.rotation.f);
        \\    ik_q_abi.ik_quat_static_set_identity(&n_mid.unnamed_0.unnamed_0.rotation.f);
        \\    ik_q_abi.ik_quat_static_set_identity(&n_tip.unnamed_0.unnamed_0.rotation.f);
        \\    n_base.unnamed_0.unnamed_0.position.f = .{ 0.0, 0.0, 0.0 };
        \\    n_mid.unnamed_0.unnamed_0.position.f = .{ 0.0, 1.0, 0.0 };
        \\    n_tip.unnamed_0.unnamed_0.position.f = .{ 0.0, 2.0, 0.0 };
        \\    n_mid.parent = @ptrCast(&n_base);
        \\    n_mid.dist_to_parent = 1.0;
        \\    n_tip.parent = @ptrCast(&n_mid);
        \\    n_tip.dist_to_parent = 1.0;
        \\
        \\    var eff: ik_core.struct_ik_effector_t = std.mem.zeroes(ik_core.struct_ik_effector_t);
        \\    eff.node = @ptrCast(&n_tip);
        \\    eff.target_position.f = .{ 1.2, 1.2, 0.0 };
        \\    eff._actual_target.f = .{ 1.2, 1.2, 0.0 };
        \\    eff.weight = 1.0;
        \\    eff.chain_length = 2;
        \\    n_tip.effector = &eff;
        \\
        \\    var chain_nodes = [3][*c]ik_core.struct_ik_node_t{
        \\        @ptrCast(&n_tip),
        \\        @ptrCast(&n_mid),
        \\        @ptrCast(&n_base),
        \\    };
        \\    var chain: ik_core.struct_chain_t = .{
        \\        .nodes = .{
        \\            .capacity = 3,
        \\            .count = 3,
        \\            .data = @ptrCast(&chain_nodes),
        \\            .element_size = @sizeOf([*c]ik_core.struct_ik_node_t),
        \\        },
        \\        .children = .{ .capacity = 0, .count = 0, .data = null, .element_size = @sizeOf(ik_core.struct_chain_t) },
        \\    };
        \\    var eff_nodes = [1][*c]ik_core.struct_ik_node_t{@ptrCast(&n_tip)};
        \\    var solver: ik_core.struct_ik_solver_t = std.mem.zeroes(ik_core.struct_ik_solver_t);
        \\    _ = f_abi.ik_solver_FABRIK_construct(&solver);
        \\    solver.flags = @intCast(ik_core.IK_ENABLE_JOINT_ROTATIONS);
        \\    solver.tree = @ptrCast(&n_base);
        \\    solver.chain_list = .{
        \\        .capacity = 1,
        \\        .count = 1,
        \\        .data = @ptrCast(&chain),
        \\        .element_size = @sizeOf(ik_core.struct_chain_t),
        \\    };
        \\    solver.effector_nodes_list = .{
        \\        .capacity = 1,
        \\        .count = 1,
        \\        .data = @ptrCast(&eff_nodes),
        \\        .element_size = @sizeOf([*c]ik_core.struct_ik_node_t),
        \\    };
        \\    _ = f_abi.ik_solver_FABRIK_solve(&solver);
        \\    const dx = n_tip.unnamed_0.unnamed_0.position.f[0] - 1.2;
        \\    const dy = n_tip.unnamed_0.unnamed_0.position.f[1] - 1.2;
        \\    const dz = n_tip.unnamed_0.unnamed_0.position.f[2] - 0.0;
        \\    const err_dist = @sqrt(dx * dx + dy * dy + dz * dz);
        \\    if (err_dist > 0.01) return -2;
        \\    const q_mag = ik_q_abi.ik_quat_static_mag(&n_base.unnamed_0.unnamed_0.rotation.f);
        \\    if (@abs(q_mag - 1.0) > 1e-3) return -3;
        \\    f_abi.ik_solver_FABRIK_destruct(&solver);
        \\    return @as(i32, @intFromFloat(@round((n_tip.unnamed_0.unnamed_0.position.f[0] + n_tip.unnamed_0.unnamed_0.position.f[1]) * 1000.0)));
        \\}
        \\
        ,
    };
}

pub fn emitMultiTuBundleSource(
    gpa: Allocator,
    group: MultiTuGroupId,
    strong_syms: []const []const u8,
) ![:0]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    try out.appendSlice(gpa, "//! Generated by c41_multi_tu_wasm.zig — Unified Multi-TU Sibling Engine Bundle\n");
    try out.appendSlice(gpa, "pub const __c2z_multi_tu_bundle: bool = true;\n");
    try out.appendSlice(gpa, "pub fn __c2z_hasStrongSym(comptime sym: []const u8) bool {\n");
    try out.appendSlice(gpa, "    @setEvalBranchQuota(1000000);\n");
    try out.appendSlice(gpa, "    inline for (&.{\n");
    for (strong_syms) |s| {
        const line = try std.fmt.allocPrint(gpa, "        \"{s}\",\n", .{s});
        defer gpa.free(line);
        try out.appendSlice(gpa, line);
    }
    try out.appendSlice(gpa, "    }) |cand| {\n");
    try out.appendSlice(gpa, "        if (@import(\"std\").mem.eql(u8, sym, cand)) return true;\n");
    try out.appendSlice(gpa, "    }\n");
    try out.appendSlice(gpa, "    return false;\n");
    try out.appendSlice(gpa, "}\n\n");

    try out.appendSlice(gpa, "comptime {\n");
    for (group.units()) |uid| {
        const imp = try std.fmt.allocPrint(gpa, "    _ = @import(\"{s}_c_abi.zig\");\n", .{uid});
        defer gpa.free(imp);
        try out.appendSlice(gpa, imp);
    }
    try out.appendSlice(gpa, "}\n");
    for (group.units()) |uid| {
        const ctx_fwd = try std.fmt.allocPrint(
            gpa,
            "pub inline fn c46GetContext_{s}(comptime _: void) *@import(\"{s}.zig\").C2zContext {{\n" ++
                "    return @import(\"{s}_c_abi.zig\").c46GetContext_{s}({{}});\n" ++
                "}}\n" ++
                "pub inline fn c46SwapContext_{s}(next_ctx: anytype) ?*@import(\"{s}.zig\").C2zContext {{\n" ++
                "    return @import(\"{s}_c_abi.zig\").c46SwapContext_{s}(next_ctx);\n" ++
                "}}\n",
            .{ uid, uid, uid, uid, uid, uid, uid, uid },
        );
        defer gpa.free(ctx_fwd);
        try out.appendSlice(gpa, ctx_fwd);
    }
    try out.appendSlice(gpa, "\n");

    try out.appendSlice(gpa, groupCompanionAndSuiteCode(group));

    const res = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    return res;
}

// ============================================================================
// WebAssembly Binary Section-2 (Import) & Section-7 (Export) Inspector
// ============================================================================

pub const WasmBinaryProfile = struct {
    byte_len: usize,
    import_count: usize,
    export_count: usize,
    fn_export_count: usize,
    has_memory_export: bool,
    has_suite_export: bool,
};

fn readUleb128(bytes: []const u8, pos: *usize) ?u32 {
    var result: u32 = 0;
    var shift: u5 = 0;
    while (pos.* < bytes.len) {
        const b = bytes[pos.*];
        pos.* += 1;
        result |= (@as(u32, b & 0x7F) << shift);
        if ((b & 0x80) == 0) return result;
        if (shift >= 28) return null;
        shift += 7;
    }
    return null;
}

pub fn inspectWasmBinary(wasm_bytes: []const u8, expected_suite_sym: []const u8) !WasmBinaryProfile {
    if (wasm_bytes.len < 8 or !std.mem.eql(u8, wasm_bytes[0..4], "\x00asm")) {
        return error.InvalidWasmHeader;
    }
    var prof = WasmBinaryProfile{
        .byte_len = wasm_bytes.len,
        .import_count = 0,
        .export_count = 0,
        .fn_export_count = 0,
        .has_memory_export = false,
        .has_suite_export = false,
    };

    var pos: usize = 8;
    while (pos < wasm_bytes.len) {
        const sec_id = wasm_bytes[pos];
        pos += 1;
        const sec_len = readUleb128(wasm_bytes, &pos) orelse return error.MalformedWasmSection;
        if (pos + sec_len > wasm_bytes.len) return error.TruncatedWasmSection;

        if (sec_id == 2) {
            var sp = pos;
            prof.import_count = readUleb128(wasm_bytes, &sp) orelse return error.MalformedImportSection;
        } else if (sec_id == 7) {
            var sp = pos;
            const n_exp = readUleb128(wasm_bytes, &sp) orelse return error.MalformedExportSection;
            prof.export_count = n_exp;
            for (0..n_exp) |_| {
                const nm_len = readUleb128(wasm_bytes, &sp) orelse return error.MalformedExportName;
                if (sp + nm_len + 1 > pos + sec_len) return error.TruncatedExportEntry;
                const nm = wasm_bytes[sp .. sp + nm_len];
                sp += nm_len;
                const kind = wasm_bytes[sp];
                sp += 1;
                _ = readUleb128(wasm_bytes, &sp) orelse return error.MalformedExportIndex;
                if (kind == 0) prof.fn_export_count += 1;
                if (kind == 2 and std.mem.eql(u8, nm, "memory")) prof.has_memory_export = true;
                if (kind == 0 and std.mem.eql(u8, nm, expected_suite_sym)) prof.has_suite_export = true;
            }
        }
        pos += sec_len;
    }
    return prof;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Cycle 41: purifyMultiTuWasmAst lifts void-ptr memcmp, freestanding setjmp/longjmp, guards tglWarning, and upgrades weak extvars" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_c_cc: @import("std").builtin.CallingConvention = .c;
        \\const c2z_c_attrs = @typeInfo(fn () callconv(c2z_c_cc) void).@"fn".attrs;
        \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {
        \\    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });
        \\}
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\pub fn C2zCPtrConst(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"const" = true, .@"align" = @alignOf(T) }, T, null);
        \\}
        \\pub const JmpTag = struct { b: [8]usize = .{ 0, 0, 0, 0, 0, 0, 0, 0 } };
        \\pub const memcmp = c2zExtSym(&.{ ?*const anyopaque, ?*const anyopaque, usize }, i32, "memcmp");
        \\pub const setjmp = c2zExtSym(&.{C2zCPtr(JmpTag)}, i32, "setjmp");
        \\pub const longjmp = c2zExtSym(&.{ C2zCPtr(JmpTag), i32 }, noreturn, "longjmp");
        \\pub const tglWarning = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) void, .{ .name = "tgl_warning" });
        \\pub fn checkEq(a: ?*const anyopaque, b: ?*const anyopaque, env: C2zCPtr(JmpTag)) i32 {
        \\    tglWarning("test %d\n", @as(i32, 1));
        \\    if (setjmp(env) != 0) longjmp(env, 1);
        \\    return memcmp(a, b, 4);
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, sample);
    const r = try purifyMultiTuWasmAstWithStats(gpa, sample, null);
    defer gpa.free(r.code);

    try std.testing.expectEqual(@as(usize, 1), r.stats.void_memcmp_lifted);
    try std.testing.expectEqual(@as(usize, 2), r.stats.setjmp_lifted);
    try std.testing.expectEqual(@as(usize, 1), r.stats.diag_calls_guarded);
    try std.testing.expect(std.mem.indexOf(u8, r.code, "c2zExtSym") == null);

    const aud1 = try audit.auditSource(gpa, r.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));
    try std.testing.expectEqual(@as(usize, 0), aud1.count(.N05));
    try std.testing.expectEqual(@as(usize, 1), aud1.count(.N12));

    const shim_in =
        \\const __core = @import("libccd_mpr.zig");
        \\const __c2z_wasm_ext_vars = struct {
        \\    var slot_0: usize = 0;
        \\};
        \\comptime {
        \\    if (@import("builtin").cpu.arch.isWasm() and @import("builtin").os.tag == .freestanding) {
        \\        @export(&__c2z_wasm_ext_vars.slot_0, .{ .name = "ccd_vec3_origin", .linkage = .weak });
        \\    }
        \\}
        \\
    ;
    var st_s: C41Stats = .{};
    const shim_out = try upgradeShimWeakExtVarsForMultiTu(gpa, shim_in, &st_s);
    defer gpa.free(shim_out);
    try std.testing.expectEqual(@as(usize, 1), st_s.shims_upgraded_for_multitu);
    try std.testing.expect(std.mem.indexOf(u8, shim_out, "__c2z_hasStrongSym(\"ccd_vec3_origin\")") != null);
}

test "Cycle 41: inspectWasmBinary parses Section 2 (0 imports) and Section 7 (memory + suite export)" {
    const wasm_sample = "\x00asm\x01\x00\x00\x00" ++
        "\x07\x12\x02" ++
        "\x06memory\x02\x00" ++
        "\x05run_t\x00\x03";
    const prof = try inspectWasmBinary(wasm_sample, "run_t");
    try std.testing.expectEqual(@as(usize, 0), prof.import_count);
    try std.testing.expectEqual(@as(usize, 2), prof.export_count);
    try std.testing.expectEqual(@as(usize, 1), prof.fn_export_count);
    try std.testing.expect(prof.has_memory_export);
    try std.testing.expect(prof.has_suite_export);
}
