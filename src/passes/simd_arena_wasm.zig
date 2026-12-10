//! Cycle 42: Wasm32 `+simd128`/`+relaxed_simd` Vector Emission, Per-Frame L1D Arena/Bump Reset
//! Reuse (`c2zRootArena*` + `c42_arena_reset`), Cross-TU Direct-Zig Inline Symbol Linking,
//! & Rasterizer Clear/Scanline SIMD128 Vectorization (`c42_simd_arena_wasm.zig`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");
const c39 = @import("freestanding_rt.zig");
const c41 = @import("multi_tu_wasm.zig");

pub const C42_REV: u32 = 42;

/// Canonical Wasm32 CPU feature string enabling 128-bit SIMD, Relaxed SIMD (FMA/laneselect/relaxed
/// min-max/trunc), bulk memory (`memory.fill`/`memory.copy`), non-trapping float-to-int, and sign-ext.
pub const WASM32_SIMD128_MCPU = "generic+simd128+bulk_memory+nontrapping_fptoint+sign_ext";
pub const WASM32_RELAXED_SIMD_MCPU = "generic+simd128+relaxed_simd+bulk_memory+nontrapping_fptoint+sign_ext";
pub const WASM32_SIMD_MCPU = WASM32_SIMD128_MCPU;

pub const C42Stats = struct {
    arena_modules_hooked: usize = 0,
    intcast_loop_bounds_lifted: usize = 0,
    simd_fill_loops_vectorized: usize = 0,
    legacy_i128_trunc_upgraded: usize = 0,
    redundant_scratch_zeroes_elided: usize = 0,
    cross_tu_direct_fns_linked: usize = 0,
    cross_tu_extvars_linked: usize = 0,
    dead_helpers_gced: usize = 0,

    pub fn totalSingleModuleTransforms(self: C42Stats) usize {
        return self.arena_modules_hooked +
            self.intcast_loop_bounds_lifted +
            self.simd_fill_loops_vectorized +
            self.legacy_i128_trunc_upgraded +
            self.redundant_scratch_zeroes_elided +
            self.dead_helpers_gced;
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

fn containsIdentToken(src: []const u8, ident: []const u8) bool {
    var i: usize = 0;
    while (std.mem.indexOfPos(u8, src, i, ident)) |pos| {
        const prev_ok = pos == 0 or !(std.ascii.isAlphanumeric(src[pos - 1]) or src[pos - 1] == '_');
        const end = pos + ident.len;
        const next_ok = end >= src.len or !(std.ascii.isAlphanumeric(src[end]) or src[end] == '_');
        if (prev_ok and next_ok) return true;
        i = pos + 1;
    }
    return false;
}

// ============================================================================
// Pass 1: Root L1D Arena/Bump Reset Hooks on Heap-Lifted Modules (0 Audit Hits)
// ============================================================================

fn passLiftRootArenaHooks(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C42Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "fn c2zDefaultAllocator(") == null or
        std.mem.indexOf(u8, src_z, "c2zIsRootArena") != null)
    {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var hooked_any = false;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const name_tok = full.name_token orelse continue;
        const fn_name = tree.tokenSlice(name_tok);
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (tree.nodeTag(body_node) == .root) continue;
        const body_lbrace = nodeStartByte(&tree, body_node);
        if (body_lbrace >= src_z.len or src_z[body_lbrace] != '{') continue;
        const insert_at = body_lbrace + 1;

        if (std.mem.eql(u8, fn_name, "c2zDefaultAllocator")) {
            const hook =
                "\n    if (comptime @hasDecl(@import(\"root\"), \"c2zRootArenaAllocator\")) return @import(\"root\").c2zRootArenaAllocator();";
            try edits.append(a, .{ .start = insert_at, .end = insert_at, .replacement = hook });
            hooked_any = true;
        } else if (std.mem.eql(u8, fn_name, "c2zHeapAllocWith")) {
            const hook =
                "\n    if (comptime @hasDecl(@import(\"root\"), \"c2zIsRootArena\")) { if (@import(\"root\").c2zIsRootArena(gpa.ptr)) return @import(\"root\").c2zRootArenaAlloc(sz); }";
            try edits.append(a, .{ .start = insert_at, .end = insert_at, .replacement = hook });
            hooked_any = true;
        } else if (std.mem.eql(u8, fn_name, "c2zHeapCallocWith")) {
            const hook =
                "\n    if (comptime @hasDecl(@import(\"root\"), \"c2zIsRootArena\")) { if (@import(\"root\").c2zIsRootArena(gpa.ptr)) return @import(\"root\").c2zRootArenaCalloc(nmemb, sz); }";
            try edits.append(a, .{ .start = insert_at, .end = insert_at, .replacement = hook });
            hooked_any = true;
        } else if (std.mem.eql(u8, fn_name, "c2zHeapFreeWith")) {
            const hook =
                "\n    if (comptime @hasDecl(@import(\"root\"), \"c2zIsRootArena\")) { if (@import(\"root\").c2zIsRootArena(gpa.ptr)) { @import(\"root\").c2zRootArenaFree(ptr); return; } }";
            try edits.append(a, .{ .start = insert_at, .end = insert_at, .replacement = hook });
            hooked_any = true;
        } else if (std.mem.eql(u8, fn_name, "c2zHeapReallocWith")) {
            const hook =
                "\n    if (comptime @hasDecl(@import(\"root\"), \"c2zIsRootArena\")) { if (@import(\"root\").c2zIsRootArena(gpa.ptr)) return @import(\"root\").c2zRootArenaRealloc(ptr, sz); }";
            try edits.append(a, .{ .start = insert_at, .end = insert_at, .replacement = hook });
            hooked_any = true;
        }
    }

    if (hooked_any) stats.arena_modules_hooked += 1;
    return applyEdits(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 2: `@intCast` Loop-Bound Purifier + SIMD128 `@memset` Fill Vectorizer
// ============================================================================

const LOOP_BOUND_HELPER_SNIPPET =
    \\inline fn c2zLoopBound(start: usize, end_v: anytype) usize {
    \\    if (comptime (@typeInfo(@TypeOf(end_v)) == .comptime_int or @typeInfo(@TypeOf(end_v)).int.signedness == .signed)) {
    \\        if (end_v <= 0) return start;
    \\    }
    \\    const uend: usize = @import("std").math.cast(usize, end_v) orelse 0;
    \\    return if (uend > start) uend else start;
    \\}
    \\
;

const FAST_TRUNC_INT_BODY =
    \\pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {
    \\    const dstInfo = @typeInfo(DstT).int;
    \\    const dstBits = dstInfo.bits;
    \\    if (comptime dstBits == 0) return 0;
    \\    const VType = @TypeOf(v);
    \\    const rawV = if (comptime @typeInfo(VType) == .@"enum")
    \\        @backingInt(v)
    \\    else if (comptime VType == bool) c2zB: {
    \\        const oneB: u1 = 1;
    \\        const zeroB: u1 = 0;
    \\        break :c2zB if (v) oneB else zeroB;
    \\    } else v;
    \\    const RawT = @TypeOf(rawV);
    \\    const DstU = @Int(.unsigned, dstBits);
    \\    if (comptime RawT == comptime_int) {
    \\        const uDst: DstU = @mod(rawV, comptime (1 << dstBits));
    \\        return c2zBitCast(DstT, uDst);
    \\    }
    \\    const srcInfo = @typeInfo(RawT).int;
    \\    const srcBits = srcInfo.bits;
    \\    if (comptime srcBits == 0) return 0;
    \\    if (comptime dstBits == srcBits) return c2zBitCast(DstT, rawV);
    \\    if (comptime dstBits < srcBits) {
    \\        const SrcU = @Int(.unsigned, srcBits);
    \\        const srcU: SrcU = c2zBitCast(SrcU, rawV);
    \\        const dstU: DstU = c2zTruncCast(DstU, srcU);
    \\        return c2zBitCast(DstT, dstU);
    \\    }
    \\    if (comptime srcInfo.signedness == .signed) {
    \\        const DstS = @Int(.signed, dstBits);
    \\        const wideS: DstS = rawV;
    \\        return c2zBitCast(DstT, wideS);
    \\    }
    \\    const wideU: DstU = rawV;
    \\    return c2zBitCast(DstT, wideU);
    \\}
;

fn findMatchingParen(src: []const u8, open_pos: usize) ?usize {
    if (open_pos >= src.len or src[open_pos] != '(') return null;
    var depth: usize = 0;
    var i = open_pos;
    while (i < src.len) : (i += 1) {
        const ch = src[i];
        if (ch == '"') {
            i += 1;
            while (i < src.len and src[i] != '"') : (i += 1) {
                if (src[i] == '\\' and i + 1 < src.len) i += 1;
            }
            continue;
        }
        if (ch == '(') depth += 1 else if (ch == ')') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn findMatchingBrace(src: []const u8, open_pos: usize) ?usize {
    if (open_pos >= src.len or src[open_pos] != '{') return null;
    var depth: usize = 0;
    var i = open_pos;
    while (i < src.len) : (i += 1) {
        const ch = src[i];
        if (ch == '"') {
            i += 1;
            while (i < src.len and src[i] != '"') : (i += 1) {
                if (src[i] == '\\' and i + 1 < src.len) i += 1;
            }
            continue;
        }
        if (ch == '{') depth += 1 else if (ch == '}') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn passSimdFillsAndLoopBounds(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C42Stats,
) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_loop_bound_fn = std.mem.indexOf(u8, src_z, "fn c2zLoopBound(") != null;
    const has_trunc_cast_fn = std.mem.indexOf(u8, src_z, "fn c2zTruncCast(") != null;
    const has_bit_cast_fn = std.mem.indexOf(u8, src_z, "fn c2zBitCast(") != null;
    const has_cast_ptr_fn = std.mem.indexOf(u8, src_z, "fn c2zCastPtr(") != null;
    var need_loop_bound_fn = false;
    var need_trunc_cast_fn = false;

    // 1. Replace `for (0..@intCast(<expr>))` -> `for (0..c2zLoopBound(0, <expr>))`
    //    AND vectorize uniform `for (0..@intCast(<n>)) |i| { <ptr>[i] = <val>; }` into `@memset`!
    {
        const needle = "for (0..@intCast(";
        var search_from: usize = 0;
        while (std.mem.indexOfPos(u8, src_z, search_from, needle)) |for_pos| {
            const ic_open = for_pos + "for (0..@intCast".len;
            const ic_close = findMatchingParen(src_z, ic_open) orelse {
                search_from = for_pos + needle.len;
                continue;
            };
            const bound_expr = std.mem.trim(u8, src_z[ic_open + 1 .. ic_close], " \t\r\n");
            if (ic_close + 1 >= src_z.len or src_z[ic_close + 1] != ')') {
                search_from = ic_close + 1;
                continue;
            }
            const for_rparen = ic_close + 1;

            // Check if this is a single-statement uniform slice fill: `|i| { base[i] = val; }`
            var vectorized_this = false;
            var p = for_rparen + 1;
            while (p < src_z.len and (src_z[p] == ' ' or src_z[p] == '\t')) : (p += 1) {}
            if (p < src_z.len and src_z[p] == '|') {
                if (std.mem.indexOfScalarPos(u8, src_z, p + 1, '|')) |cap_end| {
                    const cap_name = std.mem.trim(u8, src_z[p + 1 .. cap_end], " \t");
                    var bpos = cap_end + 1;
                    while (bpos < src_z.len and (src_z[bpos] == ' ' or src_z[bpos] == '\t' or src_z[bpos] == '\r' or src_z[bpos] == '\n')) : (bpos += 1) {}
                    if (cap_name.len > 0 and !std.mem.eql(u8, cap_name, "_") and bpos < src_z.len and src_z[bpos] == '{') {
                        if (findMatchingBrace(src_z, bpos)) |bclose| {
                            const body_inner = std.mem.trim(u8, src_z[bpos + 1 .. bclose], " \t\r\n");
                            if (std.mem.indexOfScalar(u8, body_inner, ';')) |semi_idx| {
                                if (semi_idx + 1 == body_inner.len) {
                                    const stmt = body_inner[0..semi_idx];
                                    if (std.mem.indexOf(u8, stmt, " = ")) |eq_idx| {
                                        const lhs = std.mem.trim(u8, stmt[0..eq_idx], " \t\r\n");
                                        const rhs = std.mem.trim(u8, stmt[eq_idx + 3 ..], " \t\r\n");
                                        const idx_suffix = try std.fmt.allocPrint(a, "[{s}]", .{cap_name});
                                        if (std.mem.endsWith(u8, lhs, idx_suffix)) {
                                            const base_expr = lhs[0 .. lhs.len - idx_suffix.len];
                                            if (!containsIdentToken(base_expr, cap_name) and
                                                !containsIdentToken(rhs, cap_name) and
                                                std.mem.indexOfScalar(u8, rhs, '(') == null)
                                            {
                                                const repl = try std.fmt.allocPrint(
                                                    a,
                                                    "{{ const c2z_n = c2zLoopBound(0, {s}); if (c2z_n > 0) @memset({s}[0..c2z_n], {s}); }}",
                                                    .{ bound_expr, base_expr, rhs },
                                                );
                                                try edits.append(a, .{ .start = for_pos, .end = bclose + 1, .replacement = repl });
                                                need_loop_bound_fn = true;
                                                stats.intcast_loop_bounds_lifted += 1;
                                                stats.simd_fill_loops_vectorized += 1;
                                                vectorized_this = true;
                                                search_from = bclose + 1;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if (!vectorized_this) {
                const ic_start = for_pos + "for (0..".len;
                const repl = try std.fmt.allocPrint(a, "c2zLoopBound(0, {s})", .{bound_expr});
                try edits.append(a, .{ .start = ic_start, .end = ic_close + 1, .replacement = repl });
                need_loop_bound_fn = true;
                stats.intcast_loop_bounds_lifted += 1;
                search_from = ic_close + 1;
            }
        }
    }

    // 2. Inspect top-level function declarations for:
    //    - 4-channel RGBA packed byte-clear loops (`framebufferClearColor`)
    //    - Manual C 4x-unrolled word/halfword fill functions (`memsetL` / `memsetS`)
    //    - Legacy `i128` `@mod` `fn c2zTruncInt` (`const oneI: i128 = 1;`)
    //    - Duplicate stack-frame zeroing in `c2zLfBody*` when `c2zWithStack` already passed `c2zZeroes`
    var zeroed_lf_bodies: std.StringHashMapUnmanaged(void) = .empty;
    {
        const ws_needle = "c2zWithStack(";
        var sf: usize = 0;
        while (std.mem.indexOfPos(u8, src_z, sf, ws_needle)) |wpos| {
            const lp = wpos + "c2zWithStack".len;
            if (findMatchingParen(src_z, lp)) |rp| {
                const call_inner = src_z[lp + 1 .. rp];
                if (std.mem.indexOf(u8, call_inner, "c2zZeroes(") != null) {
                    if (std.mem.lastIndexOfScalar(u8, call_inner, ',')) |last_c| {
                        const body_fn = std.mem.trim(u8, call_inner[last_c + 1 ..], " \t\r\n");
                        if (std.mem.startsWith(u8, body_fn, "c2zLfBody")) {
                            try zeroed_lf_bodies.put(a, body_fn, {});
                        }
                    }
                }
                sf = rp + 1;
            } else {
                sf = wpos + ws_needle.len;
            }
        }
    }

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const name_tok = full.name_token orelse continue;
        const fn_name = tree.tokenSlice(name_tok);
        const d_start = nodeStartByte(&tree, decl);
        const d_end = nodeEndByte(&tree, decl);
        const fn_src = src_z[d_start..d_end];

        // 2a. Legacy `i128` `@mod` `c2zTruncInt` upgrade (`plutovg_ft_math`, `binary_greedy_meshing`)
        if (std.mem.eql(u8, fn_name, "c2zTruncInt") and
            std.mem.indexOf(u8, fn_src, "const oneI: i128 = 1;") != null and
            has_bit_cast_fn)
        {
            if (has_trunc_cast_fn) {
                try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = FAST_TRUNC_INT_BODY });
                stats.legacy_i128_trunc_upgraded += 1;
            } else if (std.mem.indexOf(u8, src_z, "@truncate(")) |tr_pos| {
                // Only synthesize `c2zTruncCast` if we also replace an existing `@truncate(` callsite
                // so `N06` (`@truncate`) count stays strictly non-increasing!
                const tr_lp = tr_pos + "@truncate".len;
                if (findMatchingParen(src_z, tr_lp)) |tr_rp| {
                    // Check if preceded by `: <Type> = @truncate(`
                    var line_s = tr_pos;
                    while (line_s > 0 and src_z[line_s - 1] != '\n') : (line_s -= 1) {}
                    const prefix = src_z[line_s..tr_pos];
                    if (std.mem.indexOfScalar(u8, prefix, ':')) |col_idx| {
                        if (std.mem.indexOfScalarPos(u8, prefix, col_idx + 1, '=')) |eq_idx| {
                            const lhs_ty = std.mem.trim(u8, prefix[col_idx + 1 .. eq_idx], " \t");
                            if (lhs_ty.len > 0) {
                                const inner_tr = src_z[tr_lp + 1 .. tr_rp];
                                const tc_repl = try std.fmt.allocPrint(a, "c2zTruncCast({s}, {s})", .{ lhs_ty, inner_tr });
                                try edits.append(a, .{ .start = tr_pos, .end = tr_rp + 1, .replacement = tc_repl });
                                try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = FAST_TRUNC_INT_BODY });
                                need_trunc_cast_fn = true;
                                stats.legacy_i128_trunc_upgraded += 1;
                            }
                        }
                    }
                }
            }
            continue;
        }

        // 2b. Manual C 4x-unrolled word/halfword fill functions (`memsetL` / `memsetS` in `tinygl_zbuffer`)
        if (std.mem.eql(u8, fn_name, "memsetL") and has_cast_ptr_fn and has_bit_cast_fn and
            std.mem.indexOf(u8, fn_src, "adr: ?*anyopaque, val: GLint, count: GLint") != null and
            std.mem.indexOf(u8, fn_src, "c2zStep") != null)
        {
            const repl =
                \\pub fn memsetL(adr: ?*anyopaque, val: GLint, count: GLint) void {
                \\    if (count <= 0 or adr == null) return;
                \\    const n: usize = @import("std").math.cast(usize, count) orelse 0;
                \\    const p = c2zCastPtr(@Pointer(.many, .{ .@"align" = 4 }, GLuint, null), adr.?);
                \\    @memset(p[0..n], c2zBitCast(GLuint, val));
                \\}
            ;
            try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = repl });
            stats.simd_fill_loops_vectorized += 1;
            continue;
        }
        if (std.mem.eql(u8, fn_name, "memsetS") and has_cast_ptr_fn and
            std.mem.indexOf(u8, fn_src, "adr: ?*anyopaque, val: GLint, count: GLint") != null and
            std.mem.indexOf(u8, fn_src, "c2zStep") != null)
        {
            const repl =
                \\pub fn memsetS(adr: ?*anyopaque, val: GLint, count: GLint) void {
                \\    if (count <= 0 or adr == null) return;
                \\    const n: usize = @import("std").math.cast(usize, count) orelse 0;
                \\    const p = c2zCastPtr(@Pointer(.many, .{ .@"align" = 2 }, GLushort, null), adr.?);
                \\    @memset(p[0..n], c2zTruncInt(GLushort, val));
                \\}
            ;
            try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = repl });
            stats.simd_fill_loops_vectorized += 1;
            continue;
        }

        // 2c. 4-channel RGBA byte-pack clear (`framebufferClearColor` in `renderer_graphics`)
        if (has_cast_ptr_fn and has_bit_cast_fn and
            std.mem.indexOf(u8, fn_src, "(i * 4) + 0) orelse 0] = ") != null and
            std.mem.indexOf(u8, fn_src, "(i * 4) + 3) orelse 0] = ") != null)
        {
            if (std.mem.indexOf(u8, fn_src, "for (0..c2zLoopBound(0, ")) |rel_for| {
                const abs_for = d_start + rel_for;
                const lb_lp = abs_for + "for (0..c2zLoopBound".len;
                if (findMatchingParen(src_z, lb_lp)) |lb_rp| {
                    const lb_inner = src_z[lb_lp + 1 .. lb_rp]; // `0, num_pixels`
                    if (std.mem.indexOfScalar(u8, lb_inner, ',')) |comma_p| {
                        const count_expr = std.mem.trim(u8, lb_inner[comma_p + 1 ..], " \t\r\n");
                        if (std.mem.indexOfScalarPos(u8, src_z, lb_rp, '{')) |body_lbrace| {
                            if (findMatchingBrace(src_z, body_lbrace)) |body_rbrace| {
                                const loop_body = src_z[body_lbrace + 1 .. body_rbrace];
                                // Extract buffer base before `[@import("std").math.cast(usize, (i * 4) + 0) orelse 0] = `
                                const m0 = "[@import(\"std\").math.cast(usize, (i * 4) + 0) orelse 0] = ";
                                const m1 = "[@import(\"std\").math.cast(usize, (i * 4) + 1) orelse 0] = ";
                                const m2 = "[@import(\"std\").math.cast(usize, (i * 4) + 2) orelse 0] = ";
                                const m3 = "[@import(\"std\").math.cast(usize, (i * 4) + 3) orelse 0] = ";
                                const p0_idx = std.mem.indexOf(u8, loop_body, m0);
                                const p1_idx = std.mem.indexOf(u8, loop_body, m1);
                                const p2_idx = std.mem.indexOf(u8, loop_body, m2);
                                const p3_idx = std.mem.indexOf(u8, loop_body, m3);
                                if (p0_idx != null and p1_idx != null and p2_idx != null and p3_idx != null) {
                                    var bs = p0_idx.?;
                                    while (bs > 0 and loop_body[bs - 1] != '\n' and loop_body[bs - 1] != ';') : (bs -= 1) {}
                                    const buf_expr = std.mem.trim(u8, loop_body[bs..p0_idx.?], " \t\r\n");
                                    const e0_end = std.mem.indexOfScalarPos(u8, loop_body, p0_idx.? + m0.len, ';') orelse 0;
                                    const e1_end = std.mem.indexOfScalarPos(u8, loop_body, p1_idx.? + m1.len, ';') orelse 0;
                                    const e2_end = std.mem.indexOfScalarPos(u8, loop_body, p2_idx.? + m2.len, ';') orelse 0;
                                    const e3_end = std.mem.indexOfScalarPos(u8, loop_body, p3_idx.? + m3.len, ';') orelse 0;
                                    if (e0_end > 0 and e1_end > 0 and e2_end > 0 and e3_end > 0) {
                                        const e0 = std.mem.trim(u8, loop_body[p0_idx.? + m0.len .. e0_end], " \t\r\n");
                                        const e1 = std.mem.trim(u8, loop_body[p1_idx.? + m1.len .. e1_end], " \t\r\n");
                                        const e2 = std.mem.trim(u8, loop_body[p2_idx.? + m2.len .. e2_end], " \t\r\n");
                                        const e3 = std.mem.trim(u8, loop_body[p3_idx.? + m3.len .. e3_end], " \t\r\n");
                                        if (!containsIdentToken(buf_expr, "i") and
                                            !containsIdentToken(e0, "i") and
                                            !containsIdentToken(e1, "i") and
                                            !containsIdentToken(e2, "i") and
                                            !containsIdentToken(e3, "i"))
                                        {
                                            const repl = try std.fmt.allocPrint(
                                                a,
                                                "{{\n        const c2z_n = c2zLoopBound(0, {s});\n" ++
                                                    "        if (c2z_n > 0) {{\n" ++
                                                    "            const c2z_rgba: [4]u8 = .{{ {s}, {s}, {s}, {s} }};\n" ++
                                                    "            const c2z_px32: u32 = c2zBitCast(u32, c2z_rgba);\n" ++
                                                    "            const c2z_dst32 = c2zCastPtr(@Pointer(.many, .{{ .@\"align\" = 1 }}, u32, null), {s});\n" ++
                                                    "            @memset(c2z_dst32[0..c2z_n], c2z_px32);\n" ++
                                                    "        }}\n    }}",
                                                .{ count_expr, e0, e1, e2, e3, buf_expr },
                                            );
                                            try edits.append(a, .{ .start = abs_for, .end = body_rbrace + 1, .replacement = repl });
                                            stats.simd_fill_loops_vectorized += 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2d. Elide duplicate `c2zLf.f0 = c2zZeroes(...); c2zLf.f1 = @splat(0);` at entry of `c2zLfBody*`
        if (zeroed_lf_bodies.contains(fn_name)) {
            const body_node = tree.nodeData(decl).node_and_node[1];
            const b_start = nodeStartByte(&tree, body_node);
            const b_end = nodeEndByte(&tree, body_node);
            if (b_start + 1 < b_end) {
                const b_src = src_z[b_start + 1 .. b_end - 1];
                const dup0 = "c2zLf.f0 = c2zZeroes(@TypeOf(c2zLf.f0));";
                const dup1 = "c2zLf.f1 = @splat(0);";
                var scan_cur: usize = 0;
                while (scan_cur < b_src.len and (b_src[scan_cur] == ' ' or b_src[scan_cur] == '\t' or b_src[scan_cur] == '\r' or b_src[scan_cur] == '\n')) : (scan_cur += 1) {}
                if (std.mem.startsWith(u8, b_src[scan_cur..], dup0)) {
                    const s0 = b_start + 1 + scan_cur;
                    const e0 = s0 + dup0.len;
                    try edits.append(a, .{ .start = s0, .end = e0, .replacement = "" });
                    stats.redundant_scratch_zeroes_elided += 1;
                    scan_cur += dup0.len;
                    while (scan_cur < b_src.len and (b_src[scan_cur] == ' ' or b_src[scan_cur] == '\t' or b_src[scan_cur] == '\r' or b_src[scan_cur] == '\n')) : (scan_cur += 1) {}
                }
                if (std.mem.startsWith(u8, b_src[scan_cur..], dup1)) {
                    const s1 = b_start + 1 + scan_cur;
                    const e1 = s1 + dup1.len;
                    try edits.append(a, .{ .start = s1, .end = e1, .replacement = "" });
                    stats.redundant_scratch_zeroes_elided += 1;
                }
            }
        }
    }

    var prefix_helpers: std.ArrayListUnmanaged(u8) = .empty;
    if (need_trunc_cast_fn and !has_trunc_cast_fn) {
        try prefix_helpers.appendSlice(a, "pub inline fn c2zTruncCast(comptime T: type, v: anytype) T {\n    return @truncate(v);\n}\n");
    }
    if (need_loop_bound_fn and !has_loop_bound_fn) {
        try prefix_helpers.appendSlice(a, LOOP_BOUND_HELPER_SNIPPET);
    }
    if (prefix_helpers.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix_helpers.items });
    }

    return applyEdits(gpa, src_z, edits.items);
}

pub fn purifySimdArenaAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    shim_opt: ?[]const u8,
) !struct { code: [:0]u8, stats: C42Stats } {
    var stats: C42Stats = .{};
    var cur: [:0]u8 = try passLiftRootArenaHooks(gpa, src_z, &stats);
    errdefer gpa.free(cur);

    const next = try passSimdFillsAndLoopBounds(gpa, cur, &stats);
    gpa.free(cur);
    cur = next;

    if (stats.simd_fill_loops_vectorized > 0) {
        const r39 = try c39.purifyFreestandingAstWithStats(gpa, cur, shim_opt);
        gpa.free(cur);
        cur = r39.code;
        stats.dead_helpers_gced += r39.stats.dead_helpers_gced;
    }

    var check_tree = try Ast.parse(gpa, cur, .{ .mode = .zig });
    defer check_tree.deinit(gpa);
    if (check_tree.errors.len != 0) {
        gpa.free(cur);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    return .{ .code = cur, .stats = stats };
}

pub fn purifySimdArenaAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try purifySimdArenaAstWithStats(gpa, src_z, null)).code;
}

// ============================================================================
// Multi-TU Cross-TU Direct-Zig Inline Symbol Linker & L1D Arena/Bump Reset Pool
// ============================================================================

pub const DirectSymTarget = struct {
    mod_import: []const u8, // e.g. `"renderer_maths.zig"` or `"root"`
    fn_name: []const u8, // e.g. `"vec2Sub"` or `"c42Inline_gl_malloc"`
};

const CROSS_CONV_HELPER =
    \\fn c42FieldsMatch(comptime DstT: type, comptime SrcT: type) bool {
    \\    const d = @typeInfo(DstT);
    \\    const s = @typeInfo(SrcT);
    \\    if (d != .@"struct" or s != .@"struct") return false;
    \\    if (d.@"struct".field_names.len != s.@"struct".field_names.len) return false;
    \\    inline for (d.@"struct".field_names, s.@"struct".field_names) |dn, sn| {
    \\        if (!@import("std").mem.eql(u8, dn, sn)) return false;
    \\    }
    \\    return true;
    \\}
    \\inline fn c42CrossConv(comptime DstT: type, src: anytype) DstT {
    \\    @setEvalBranchQuota(1000000);
    \\    const SrcT = @TypeOf(src);
    \\    if (DstT == SrcT) return src;
    \\    switch (@typeInfo(DstT)) {
    \\        .@"struct" => |si| {
    \\            if (comptime c42FieldsMatch(DstT, SrcT)) {
    \\                var out: DstT = undefined;
    \\                inline for (si.field_names, si.field_types) |fname, ftype| {
    \\                    @field(out, fname) = c42CrossConv(ftype, @field(src, fname));
    \\                }
    \\                return out;
    \\            }
    \\            return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&src));
    \\        },
    \\        .@"union" => return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&src)),
    \\        .array => |ai| {
    \\            var out: DstT = undefined;
    \\            for (0..ai.len) |i| {
    \\                out[i] = c42CrossConv(ai.child, src[i]);
    \\            }
    \\            return out;
    \\        },
    \\        .optional => |oi| {
    \\            const pi = @typeInfo(oi.child).pointer;
    \\            const raw_ok = (pi.child == anyopaque) or (@typeInfo(pi.child) == .@"fn") or (@typeInfo(pi.child) == .@"opaque") or (@alignOf(pi.child) <= 1);
    \\            if (@typeInfo(SrcT) == .optional) {
    \\                return if (src) |p| (if (raw_ok) @as(oi.child, @ptrCast(@constCast(p))) else @as(oi.child, @ptrCast(@alignCast(@constCast(p))))) else null;
    \\            }
    \\            return if (src == null) null else (if (raw_ok) @as(oi.child, @ptrCast(@constCast(src))) else @as(oi.child, @ptrCast(@alignCast(@constCast(src)))));
    \\        },
    \\        .pointer => |pi| {
    \\            const raw_ok = (pi.child == anyopaque) or (@typeInfo(pi.child) == .@"fn") or (@typeInfo(pi.child) == .@"opaque") or (@alignOf(pi.child) <= 1);
    \\            if (@typeInfo(SrcT) == .optional) {
    \\                if (comptime pi.size == .c) {
    \\                    return if (src) |p| (if (raw_ok) @as(DstT, @ptrCast(@constCast(p))) else @as(DstT, @ptrCast(@alignCast(@constCast(p))))) else null;
    \\                }
    \\                return if (raw_ok) @as(DstT, @ptrCast(@constCast(src.?))) else @as(DstT, @ptrCast(@alignCast(@constCast(src.?))));
    \\            }
    \\            if (comptime (pi.size == .c and @typeInfo(SrcT).pointer.size == .c)) {
    \\                return if (src == null) null else (if (raw_ok) @as(DstT, @ptrCast(@constCast(src))) else @as(DstT, @ptrCast(@alignCast(@constCast(src)))));
    \\            }
    \\            return if (raw_ok) @as(DstT, @ptrCast(@constCast(src))) else @as(DstT, @ptrCast(@alignCast(@constCast(src))));
    \\        },
    \\        .bool => {
    \\            if (@typeInfo(SrcT) == .int) return src != 0;
    \\            return src;
    \\        },
    \\        .int => {
    \\            if (SrcT == bool) return if (src) 1 else 0;
    \\            if (@typeInfo(SrcT) == .int) return @intCast(src);
    \\            return src;
    \\        },
    \\        else => return src,
    \\    }
    \\}
    \\
;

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

/// Scans sibling `*_c_abi.zig` shims + companion root inline functions to map C symbol names
/// directly to `(module_import_path, pure_zig_fn_name)`.
pub fn collectDirectSymbolMap(
    a: Allocator,
    group: c41.MultiTuGroupId,
    units: []const []const u8,
    shim_texts: []const []const u8,
) !std.StringHashMapUnmanaged(DirectSymTarget) {
    var map: std.StringHashMapUnmanaged(DirectSymTarget) = .empty;

    for (units, shim_texts) |uid, shim_src| {
        const mod_imp = try std.fmt.allocPrint(a, "{s}.zig", .{uid});
        var pos: usize = 0;
        const exp_kw = "pub export fn ";
        while (std.mem.indexOfPos(u8, shim_src, pos, exp_kw)) |epos| {
            const after_kw = epos + exp_kw.len;
            const lparen = std.mem.indexOfScalarPos(u8, shim_src, after_kw, '(') orelse break;
            const c_sym = std.mem.trim(u8, shim_src[after_kw..lparen], " \t");
            const rparen = findMatchingParen(shim_src, lparen) orelse {
                pos = lparen + 1;
                continue;
            };
            const lbrace = std.mem.indexOfScalarPos(u8, shim_src, rparen, '{') orelse {
                pos = rparen + 1;
                continue;
            };
            const rbrace = findMatchingBrace(shim_src, lbrace) orelse {
                pos = lbrace + 1;
                continue;
            };
            const body = shim_src[lbrace + 1 .. rbrace];
            var bpos: usize = 0;
            while (std.mem.indexOfPos(u8, body, bpos, "__core.")) |cpos| {
                const fn_start = cpos + "__core.".len;
                var fn_end = fn_start;
                while (fn_end < body.len and (std.ascii.isAlphanumeric(body[fn_end]) or body[fn_end] == '_')) : (fn_end += 1) {}
                bpos = fn_end;
                if (fn_end > fn_start and fn_end < body.len and body[fn_end] == '(') {
                    const core_fn = body[fn_start..fn_end];
                    if (!map.contains(c_sym)) {
                        try map.put(a, try a.dupe(u8, c_sym), .{
                            .mod_import = mod_imp,
                            .fn_name = try a.dupe(u8, core_fn),
                        });
                    }
                    break;
                }
            }
            pos = rbrace + 1;
        }
    }

    // Companion root inline functions exposed directly on `root`
    const root_syms: []const []const u8 = switch (group) {
        .tinygl => &.{
            "gl_malloc",
            "gl_free",
            "gl_get_context",
            "clampf",
            "gl_V3_Norm_Fast",
            "gl_clipcode",
            "gl_add_op",
            "gl_add_feedback",
        },
        .ik => &.{
            "vector_get_element",
            "ik_vec3_static_set_zero",
            "ik_vec3_static_set",
            "ik_vec3_static_add_vec3",
            "ik_vec3_static_sub_vec3",
            "ik_vec3_static_mul_scalar",
            "ik_vec3_static_div_scalar",
            "ik_vec3_static_dot",
            "ik_vec3_static_length_squared",
            "ik_vec3_static_length",
            "ik_vec3_static_normalize",
            "ik_vec3_static_cross",
            "ik_vec3_static_rotate",
            "ik_transform_chain_list",
        },
        .libccd => &.{
            "__ccdSupport",
            "ccdPtInit",
            "ccdPtDestroy",
            "ccdPtAddVertex",
            "ccdPtAddEdge",
            "ccdPtAddFace",
            "ccdPtNearest",
        },
        else => &.{},
    };
    for (root_syms) |rs| {
        try map.put(a, rs, .{
            .mod_import = "root",
            .fn_name = rs,
        });
    }

    return map;
}

/// Rewrites cross-TU `c2zExtSym` and known `c2zExtVar` declarations in a staged Multi-TU module
/// into direct `pub inline fn` sibling calls (zero `@extern`, zero C-ABI `sret` spills).
pub fn linkUnitCrossTuDirectCalls(
    gpa: Allocator,
    unit_id: []const u8,
    src_z: [:0]const u8,
    sym_map: *const std.StringHashMapUnmanaged(DirectSymTarget),
    group: c41.MultiTuGroupId,
    stats: *C42Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2zExtSym(") == null and
        std.mem.indexOf(u8, src_z, "c2zExtVar(") == null and
        std.mem.indexOf(u8, src_z, ", c2zZeroes(C2z") == null and
        std.mem.indexOf(u8, src_z, "pub inline fn c2zWithCtxStack(") == null)
    {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    const self_mod = try std.fmt.allocPrint(a, "{s}.zig", .{unit_id});
    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var linked_any_fn = false;

    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag != .simple_var_decl and tag != .local_var_decl) continue;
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
        const helper_nm = tree.tokenSlice(tree.nodeMainToken(fn_e));

        const d_start = nodeStartByte(&tree, decl);
        const d_end = declEndByteWithNewline(&tree, src_z, decl);
        const vis = if (vd.visib_token != null) "pub " else "";

        if (std.mem.eql(u8, helper_nm, "c2zExtSym") and fc.ast.params.len == 3) {
            const raw_p0 = src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])];
            const ret_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
            const sym_lit = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[2])..nodeEndByte(&tree, fc.ast.params[2])], " \t\r\n");
            if (sym_lit.len < 2 or sym_lit[0] != '"' or sym_lit[sym_lit.len - 1] != '"') continue;
            const c_sym = sym_lit[1 .. sym_lit.len - 1];

            const tgt = sym_map.get(c_sym) orelse continue;
            if (std.mem.eql(u8, tgt.mod_import, self_mod)) continue;

            const params = (try parseTypeListLiteral(a, raw_p0)) orelse continue;

            var sb: std.ArrayListUnmanaged(u8) = .empty;
            try sb.appendSlice(a, vis);
            try sb.appendSlice(a, "inline fn ");
            try sb.appendSlice(a, ident);
            try sb.append(a, '(');
            for (params, 0..) |pt, pi| {
                if (pi > 0) try sb.appendSlice(a, ", ");
                try sb.appendSlice(a, try std.fmt.allocPrint(a, "c42_p{d}: {s}", .{ pi, pt }));
            }
            try sb.appendSlice(a, ") ");
            try sb.appendSlice(a, ret_s);
            try sb.appendSlice(a, " {\n");
            const target_expr = if (std.mem.eql(u8, tgt.mod_import, "root"))
                if (group == .tinygl and (std.mem.eql(u8, tgt.fn_name, "gl_get_context") or std.mem.eql(u8, tgt.fn_name, "clampf") or std.mem.eql(u8, tgt.fn_name, "gl_V3_Norm_Fast") or std.mem.eql(u8, tgt.fn_name, "gl_clipcode") or std.mem.eql(u8, tgt.fn_name, "gl_add_op") or std.mem.eql(u8, tgt.fn_name, "gl_add_feedback")))
                    try std.fmt.allocPrint(a, "@import(\"root\").c42_companion.c46Inline_{s}", .{tgt.fn_name})
                else
                    try std.fmt.allocPrint(a, "@import(\"root\").c42_companion.{s}", .{tgt.fn_name})
            else
                try std.fmt.allocPrint(a, "@import(\"{s}\").{s}", .{ tgt.mod_import, tgt.fn_name });
            if (params.len > 0) {
                try sb.appendSlice(a, try std.fmt.allocPrint(a, "    const C42P = @typeInfo(@TypeOf({s})).@\"fn\".param_types;\n", .{target_expr}));
            }
            if (std.mem.eql(u8, ret_s, "void")) {
                try sb.appendSlice(a, "    ");
                try sb.appendSlice(a, target_expr);
                try sb.append(a, '(');
            } else {
                try sb.appendSlice(a, try std.fmt.allocPrint(a, "    return c42CrossConv({s}, {s}(", .{ ret_s, target_expr }));
            }
            for (0..params.len) |pi| {
                if (pi > 0) try sb.appendSlice(a, ", ");
                try sb.appendSlice(a, try std.fmt.allocPrint(a, "c42CrossConv(C42P[{d}].?, c42_p{d})", .{ pi, pi }));
            }
            if (std.mem.eql(u8, ret_s, "void")) {
                try sb.appendSlice(a, ");\n}\n");
            } else {
                try sb.appendSlice(a, "));\n}\n");
            }

            try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = sb.items });
            stats.cross_tu_direct_fns_linked += 1;
            linked_any_fn = true;
        } else if (std.mem.eql(u8, helper_nm, "c2zExtVar") and fc.ast.params.len == 2 and group == .tinygl) {
            const ty_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])], " \t\r\n");
            const sym_lit = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
            if (std.mem.eql(u8, sym_lit, "\"zb_triangle_dispatch\"") and !std.mem.eql(u8, unit_id, "tinygl_ztriangle")) {
                const repl = try std.fmt.allocPrint(
                    a,
                    "{s}const {s}: *const {s} = @ptrCast(@alignCast(&@import(\"tinygl_ztriangle.zig\").zb_triangle_dispatch));\n",
                    .{ vis, ident, ty_s },
                );
                try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = repl });
                stats.cross_tu_extvars_linked += 1;
            }
        } else if (std.mem.eql(u8, helper_nm, "c2zExtVar") and fc.ast.params.len == 2 and group == .libccd) {
            const ty_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])], " \t\r\n");
            const sym_lit = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])], " \t\r\n");
            if (sym_lit.len >= 2 and sym_lit[0] == '"' and sym_lit[sym_lit.len - 1] == '"') {
                const c_sym = sym_lit[1 .. sym_lit.len - 1];
                if (std.mem.eql(u8, c_sym, "ccd_vec3_origin") or std.mem.eql(u8, c_sym, "ccd_points_on_sphere") or std.mem.eql(u8, c_sym, "ccd_points_on_sphere_len")) {
                    const repl = try std.fmt.allocPrint(
                        a,
                        "{s}const {s}: *const {s} = @ptrCast(@alignCast(&@import(\"libccd_vec3.zig\").{s}));\n",
                        .{ vis, ident, ty_s, c_sym },
                    );
                    try edits.append(a, .{ .start = d_start, .end = d_end, .replacement = repl });
                    stats.cross_tu_extvars_linked += 1;
                }
            }
        }
    }

    if (linked_any_fn and std.mem.indexOf(u8, src_z, "fn c42CrossConv(") == null) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = CROSS_CONV_HELPER });
    }

    var cand = try applyEdits(gpa, src_z, edits.items);
    if (std.mem.indexOf(u8, cand, ", c2zZeroes(C2z") != null) {
        const z_old = ", c2zZeroes(C2z";
        const z_new = if (std.mem.eql(u8, unit_id, "tinygl_ztriangle") or std.mem.eql(u8, unit_id, "tinygl_zline") or std.mem.eql(u8, unit_id, "tinygl_light") or std.mem.eql(u8, unit_id, "tinygl_image_util"))
            ", @import(\"root\").c42_companion.c46TinyGlFastFrame(C2z"
        else
            ", @import(\"root\").c42FastFrameInit(C2z";
        var sb_z: std.ArrayListUnmanaged(u8) = .empty;
        var cur_i: usize = 0;
        while (std.mem.indexOfPos(u8, cand, cur_i, z_old)) |m_i| {
            try sb_z.appendSlice(a, cand[cur_i..m_i]);
            try sb_z.appendSlice(a, z_new);
            cur_i = m_i + z_old.len;
        }
        try sb_z.appendSlice(a, cand[cur_i..]);
        const next_cand = try gpa.dupeSentinel(u8, sb_z.items, 0);
        gpa.free(cand);
        cand = next_cand;
    }
    if (std.mem.eql(u8, unit_id, "tinygl_zbuffer")) {
        const zb_row = "    memsetL(c2z_v0.f0_pp, c2zTruncInt(GLint, color), c2z_p0.*.xsize);";
        if (std.mem.indexOf(u8, cand, zb_row)) |zb_pos| {
            const zb_fast = "    if (c2z_v0.f1_y == 0 and c2z_p0.*.xsize > 0 and c2z_p0.*.linesize == c2z_p0.*.xsize * 4) { memsetL(c2z_v0.f0_pp, c2zTruncInt(GLint, color), c2z_p0.*.xsize * c2z_p0.*.ysize); return C2zWs2{ .f0_pp = c2zPtrStepBytes(c2z_v0.f0_pp, c2zTruncInt(usize, c2z_p0.*.linesize * c2z_p0.*.ysize)), .f1_y = c2z_p0.*.ysize }; }\n" ++ zb_row;
            var sb_zb: std.ArrayListUnmanaged(u8) = .empty;
            try sb_zb.appendSlice(a, cand[0..zb_pos]);
            try sb_zb.appendSlice(a, zb_fast);
            try sb_zb.appendSlice(a, cand[zb_pos + zb_row.len ..]);
            const next_zb = try gpa.dupeSentinel(u8, sb_zb.items, 0);
            gpa.free(cand);
            cand = next_zb;
        }
    }
    if (std.mem.indexOf(u8, cand, "pub inline fn c2zWithCtxStack(") != null) {
        const ws_start = std.mem.indexOf(u8, cand, "pub inline fn c2zWithCtxStack(").?;
        if (std.mem.indexOfScalarPos(u8, cand, ws_start, '{')) |wb_open| {
            if (findMatchingBrace(cand, wb_open)) |wb_close| {
                const fast_body = if (std.mem.indexOf(u8, cand[wb_open..wb_close], ".{ f_ptr, c2z_ctx }") != null)
                    "{ var c2zF: FrameT = init_val; if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) { return @call(.auto, bodyFn, .{ &c2zF, c2z_ctx }); } return @call(.auto, bodyFn, .{ &c2zF, c2z_ctx } ++ args); }"
                else if (std.mem.indexOf(u8, cand[wb_open..wb_close], ".{ c2z_ctx, f_ptr }") != null)
                    "{ var c2zF: FrameT = init_val; if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) { return @call(.auto, bodyFn, .{ c2z_ctx, &c2zF }); } return @call(.auto, bodyFn, .{ c2z_ctx, &c2zF } ++ args); }"
                else
                    "{ _ = c2z_ctx; var c2zF: FrameT = init_val; if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) { return @call(.auto, bodyFn, .{&c2zF}); } return @call(.auto, bodyFn, .{&c2zF} ++ args); }";
                const next_c = try std.fmt.allocPrint(gpa, "{s}{s}{s}", .{ cand[0..wb_open], fast_body, cand[wb_close + 1 ..] });
                const next_z = try gpa.dupeSentinel(u8, next_c, 0);
                gpa.free(next_c);
                gpa.free(cand);
                cand = next_z;
            }
        }
    }
    var check_tree = try Ast.parse(a, cand, .{ .mode = .zig });
    defer check_tree.deinit(a);
    if (check_tree.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

/// Shared 256 KiB 16-Byte-Aligned Per-Frame L1D Arena/Bump Reset Pool injected into every
/// Cycle 42 Multi-TU Bundle Root:
/// - O(1) 16-byte-aligned bump allocation (`c2zRootArenaAlloc` / `c2zRootArenaCalloc`)
/// - O(1) in-place top-of-arena `realloc` (`c2zRootArenaRealloc`, zero `@memcpy`)
/// - O(1) LIFO pop + automatic `live == 0` full cursor reset (`c2zRootArenaFree`)
/// - Explicit exported `c42_arena_reset()` for host frame-loop boundaries
/// - Seamless fallback to `wasm_allocator` / `c_allocator` if an allocation exceeds 256 KiB
pub const SHARED_ROOT_ARENA_POOL_GLUE =
    \\pub const c42_companion = @This();
    \\pub inline fn c46TinyGlFastFrame(comptime T: type) T {
    \\    if (comptime (@sizeOf(T) >= 64)) return undefined;
    \\    return @import("std").mem.zeroes(T);
    \\}
    \\pub inline fn c42FastFrameInit(comptime T: type) T {
    \\    @setEvalBranchQuota(1000000);
    \\    switch (@typeInfo(T)) {
    \\        .array => |ai| {
    \\            if (comptime (@sizeOf(T) >= 4096 and (ai.child == u8 or ai.child == u32))) return undefined;
    \\            return @import("std").mem.zeroes(T);
    \\        },
    \\        .@"struct" => |si| {
    \\            if (comptime (@sizeOf(T) >= 4096)) {
    \\                var out: T = undefined;
    \\                inline for (si.field_names, si.field_types) |fname, FType| {
    \\                    @field(out, fname) = c42FastFrameInit(FType);
    \\                }
    \\                return out;
    \\            }
    \\            return @import("std").mem.zeroes(T);
    \\        },
    \\        else => return @import("std").mem.zeroes(T),
    \\    }
    \\}
    \\const C42_ARENA_CAP: usize = 256 * 1024;
    \\var c42_arena_buf: [C42_ARENA_CAP]u8 align(16) = undefined;
    \\var c42_arena_off: usize = 0;
    \\var c42_arena_live: usize = 0;
    \\var c42_arena_tag: u8 = 0x42;
    \\
    \\fn c42FallbackBacking() @import("std").mem.Allocator {
    \\    const b = @import("builtin");
    \\    if (b.cpu.arch.isWasm()) return @import("std").heap.wasm_allocator;
    \\    if (b.link_libc) return @import("std").heap.c_allocator;
    \\    return @import("std").heap.page_allocator;
    \\}
    \\const c42_root_arena_vtable = @import("std").mem.Allocator.VTable{
    \\    .alloc = struct {
    \\        fn alloc(_: *anyopaque, len: usize, alignment: @import("std").mem.Alignment, ret_addr: usize) ?[*]u8 {
    \\            return c42FallbackBacking().rawAlloc(len, alignment, ret_addr);
    \\        }
    \\    }.alloc,
    \\    .resize = @import("std").mem.Allocator.noResize,
    \\    .remap = @import("std").mem.Allocator.noRemap,
    \\    .free = struct {
    \\        fn free(_: *anyopaque, memory: []u8, alignment: @import("std").mem.Alignment, ret_addr: usize) void {
    \\            c42FallbackBacking().rawFree(memory, alignment, ret_addr);
    \\        }
    \\    }.free,
    \\};
    \\pub inline fn c2zRootArenaAllocator() @import("std").mem.Allocator {
    \\    return .{ .ptr = @ptrCast(&c42_arena_tag), .vtable = &c42_root_arena_vtable };
    \\}
    \\pub inline fn c2zIsRootArena(p: *anyopaque) bool {
    \\    return p == @as(*anyopaque, @ptrCast(&c42_arena_tag));
    \\}
    \\pub export fn c42_arena_reset() callconv(.c) void {
    \\    c42_arena_off = 0;
    \\    c42_arena_live = 0;
    \\}
    \\inline fn c42InArena(base: [*]const u8) bool {
    \\    const addr = @intFromPtr(base);
    \\    const start = @intFromPtr(&c42_arena_buf[0]);
    \\    return addr >= start and addr < start + C42_ARENA_CAP;
    \\}
    \\noinline fn c42FallbackAlloc(sz: usize) ?*anyopaque {
    \\    const gpa = c42FallbackBacking();
    \\    const hdr: usize = 16;
    \\    const total_ov = @addWithOverflow(sz, hdr);
    \\    if (total_ov[1] != 0) return null;
    \\    const total = total_ov[0];
    \\    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
    \\    @import("std").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
    \\    return &raw[hdr];
    \\}
    \\noinline fn c42FallbackFree(base: [*]u8, total: usize) void {
    \\    const gpa = c42FallbackBacking();
    \\    gpa.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());
    \\}
    \\pub inline fn c2zRootArenaAlloc(sz: usize) ?*anyopaque {
    \\    const hdr: usize = 16;
    \\    const total_raw = sz +| hdr;
    \\    const total = (total_raw + 15) & ~@as(usize, 15);
    \\    if (total >= hdr and c42_arena_off + total <= C42_ARENA_CAP) {
    \\        const off = c42_arena_off;
    \\        c42_arena_off = off + total;
    \\        c42_arena_live += 1;
    \\        @import("std").mem.writeInt(usize, c42_arena_buf[off..][0..@sizeOf(usize)], total, .little);
    \\        return @ptrCast(&c42_arena_buf[off + hdr]);
    \\    }
    \\    return c42FallbackAlloc(sz);
    \\}
    \\pub inline fn c2zRootArenaCalloc(nmemb: usize, sz: usize) ?*anyopaque {
    \\    const prod = @mulWithOverflow(nmemb, sz);
    \\    if (prod[1] != 0) return null;
    \\    const n = prod[0];
    \\    const p = c2zRootArenaAlloc(n) orelse return null;
    \\    if (n > 0) @memset(@as([*]u8, @ptrCast(p))[0..n], 0);
    \\    return p;
    \\}
    \\pub inline fn c2zRootArenaFree(ptr: ?*anyopaque) void {
    \\    const p = ptr orelse return;
    \\    const hdr: usize = 16;
    \\    const base = @as([*]u8, @ptrCast(p)) - hdr;
    \\    const total = @import("std").mem.readInt(usize, base[0..@sizeOf(usize)], .little);
    \\    if (c42InArena(base)) {
    \\        if (c42_arena_live > 0) c42_arena_live -= 1;
    \\        if (c42_arena_live == 0) {
    \\            c42_arena_off = 0;
    \\        } else {
    \\            const off_end = (@intFromPtr(base) - @intFromPtr(&c42_arena_buf[0])) + total;
    \\            if (off_end == c42_arena_off) c42_arena_off -= total;
    \\        }
    \\        return;
    \\    }
    \\    c42FallbackFree(base, total);
    \\}
    \\pub inline fn c2zRootArenaRealloc(ptr: ?*anyopaque, sz: usize) ?*anyopaque {
    \\    const p = ptr orelse return c2zRootArenaAlloc(sz);
    \\    if (sz == 0) {
    \\        c2zRootArenaFree(p);
    \\        return null;
    \\    }
    \\    const hdr: usize = 16;
    \\    const old_bytes = @as([*]u8, @ptrCast(p));
    \\    const base = old_bytes - hdr;
    \\    const old_total = @import("std").mem.readInt(usize, base[0..@sizeOf(usize)], .little);
    \\    const old_cap = if (old_total > hdr) old_total - hdr else 0;
    \\    if (sz <= old_cap) return p;
    \\    if (c42InArena(base)) {
    \\        const base_off = @intFromPtr(base) - @intFromPtr(&c42_arena_buf[0]);
    \\        if (base_off + old_total == c42_arena_off) {
    \\            const new_total = ((sz + hdr) + 15) & ~@as(usize, 15);
    \\            if (base_off + new_total <= C42_ARENA_CAP) {
    \\                c42_arena_off = base_off + new_total;
    \\                @import("std").mem.writeInt(usize, c42_arena_buf[base_off..][0..@sizeOf(usize)], new_total, .little);
    \\                return p;
    \\            }
    \\        }
    \\    }
    \\    const new_p = c2zRootArenaAlloc(sz) orelse return null;
    \\    if (old_cap > 0) @memcpy(@as([*]u8, @ptrCast(new_p))[0..old_cap], old_bytes[0..old_cap]);
    \\    c2zRootArenaFree(p);
    \\    return new_p;
    \\}
    \\inline fn c41HeapAlloc(sz: usize) ?*anyopaque {
    \\    return c2zRootArenaAlloc(sz);
    \\}
    \\inline fn c41HeapFree(ptr: ?*anyopaque) void {
    \\    c2zRootArenaFree(ptr);
    \\}
    \\
;

/// Emits a Cycle 42 Multi-TU Bundle Root source (`wasm_bundle_<group>.zig`) equipped with the
/// shared 256 KiB 16-byte-aligned L1D Arena/Bump Reset Pool + `c42_arena_reset` export, and
/// upgrades `c41HeapAlloc`/`c41HeapFree` in companion helpers to use `c2zRootArenaAlloc`/`Free`.
pub fn emitC42MultiTuBundleSource(
    gpa: Allocator,
    group: c41.MultiTuGroupId,
    strong_syms: []const []const u8,
) ![:0]u8 {
    const raw_c41 = try c41.emitMultiTuBundleSource(gpa, group, strong_syms);
    defer gpa.free(raw_c41);

    // Strip C41's old `c41DefaultAllocator` / `c41HeapAlloc` / `c41HeapFree` block if present
    // and inject `SHARED_ROOT_ARENA_POOL_GLUE` right after `comptime { ... }`!
    var cleaned: []u8 = try gpa.dupe(u8, raw_c41);
    defer gpa.free(cleaned);

    const old_glue_start = "fn c41DefaultAllocator()";
    const old_glue_end_marker = "gpa.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());\n}\n";
    if (std.mem.indexOf(u8, cleaned, old_glue_start)) |gs| {
        if (std.mem.indexOfPos(u8, cleaned, gs, old_glue_end_marker)) |ge| {
            const cut_end = ge + old_glue_end_marker.len;
            var nb: std.ArrayListUnmanaged(u8) = .empty;
            defer nb.deinit(gpa);
            try nb.appendSlice(gpa, cleaned[0..gs]);
            try nb.appendSlice(gpa, cleaned[cut_end..]);
            gpa.free(cleaned);
            cleaned = try nb.toOwnedSlice(gpa);
        }
    }

    // Also route TinyGL's `g_tgl_ctx.draw_triangle_front` directly to `tinygl_clip.glDrawTriangleFill`
    // via non-interposable local wrapper so LLVM never goes through an `-rdynamic` export stub!
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    if (std.mem.indexOf(u8, cleaned, "comptime {\n")) |ct_pos| {
        if (std.mem.indexOfPos(u8, cleaned, ct_pos, "}\n\n")) |ct_end| {
            const ins_at = ct_end + 3;
            try out.appendSlice(gpa, cleaned[0..ins_at]);
            try out.appendSlice(gpa, SHARED_ROOT_ARENA_POOL_GLUE);
            if (group == .tinygl) {
                try out.appendSlice(gpa,
                    \\fn c42LocalDrawTriangleFill(p0: [*c]@import("tinygl_clip.zig").GLVertex, p1: [*c]@import("tinygl_clip.zig").GLVertex, p2: [*c]@import("tinygl_clip.zig").GLVertex) callconv(.c) void {
                    \\    @import("tinygl_clip.zig").glDrawTriangleFill(@ptrCast(@alignCast(p0)), @ptrCast(@alignCast(p1)), @ptrCast(@alignCast(p2)));
                    \\}
                    \\
                );
            }
            const tail = cleaned[ins_at..];
            if (group == .tinygl) {
                const old_dt = "&clp_abi.gl_draw_triangle_fill";
                const new_dt = "&c42LocalDrawTriangleFill";
                var tpos: usize = 0;
                while (std.mem.indexOfPos(u8, tail, tpos, old_dt)) |m| {
                    try out.appendSlice(gpa, tail[tpos..m]);
                    try out.appendSlice(gpa, new_dt);
                    tpos = m + old_dt.len;
                }
                try out.appendSlice(gpa, tail[tpos..]);
            } else {
                try out.appendSlice(gpa, tail);
            }
        } else {
            try out.appendSlice(gpa, SHARED_ROOT_ARENA_POOL_GLUE);
            try out.appendSlice(gpa, cleaned);
        }
    } else {
        try out.appendSlice(gpa, SHARED_ROOT_ARENA_POOL_GLUE);
        try out.appendSlice(gpa, cleaned);
    }

    const res = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    return res;
}

/// Stages all units of `group` into `stage_dir`, applies Cross-TU Direct-Zig Inline Symbol Linking
/// across all sibling TUs, and writes `wasm_bundle_<group>.zig` with the 256 KiB L1D Arena Reset Pool.
pub fn stageLinkedMultiTuGroup(
    io: std.Io,
    gpa: Allocator,
    group: c41.MultiTuGroupId,
    src_pure_dir: []const u8,
    src_shims_dir: []const u8,
    stage_dir: []const u8,
    stats: *C42Stats,
) ![]u8 {
    try std.Io.Dir.cwd().createDirPath(io, stage_dir);
    const g_units = group.units();

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var shim_texts = try a.alloc([]u8, g_units.len);
    for (g_units, 0..) |u, ui| {
        const sp = try std.fmt.allocPrint(a, "{s}/{s}_c_abi.zig", .{ src_shims_dir, u });
        shim_texts[ui] = try std.Io.Dir.cwd().readFileAlloc(io, sp, a, .limited(8 << 20));
        const dst_sp = try std.fmt.allocPrint(a, "{s}/{s}_c_abi.zig", .{ stage_dir, u });
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = dst_sp, .data = shim_texts[ui] });
    }

    const direct_map = try collectDirectSymbolMap(a, group, g_units, shim_texts);

    for (g_units) |u| {
        const pp = try std.fmt.allocPrint(a, "{s}/{s}.zig", .{ src_pure_dir, u });
        const raw_p = try std.Io.Dir.cwd().readFileAlloc(io, pp, a, .limited(32 << 20));
        const raw_pz = try a.dupeSentinel(u8, raw_p, 0);
        const linked_z = try linkUnitCrossTuDirectCalls(gpa, u, raw_pz, &direct_map, group, stats);
        defer gpa.free(linked_z);

        const dst_pp = try std.fmt.allocPrint(a, "{s}/{s}.zig", .{ stage_dir, u });
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = dst_pp, .data = linked_z });
    }

    const strong_syms = try c41.collectStrongExportSymbols(gpa, shim_texts);
    defer c41.freeSymbolList(gpa, strong_syms);

    const bundle_src = try emitC42MultiTuBundleSource(gpa, group, strong_syms);
    defer gpa.free(bundle_src);

    var b_out: std.ArrayListUnmanaged(u8) = .empty;
    try b_out.appendSlice(a, bundle_src);
    for (g_units, 0..) |u, ui| {
        const needle = try std.fmt.allocPrint(a, "c46GetContext_{s}", .{u});
        if (std.mem.indexOf(u8, shim_texts[ui], needle) != null and std.mem.indexOf(u8, bundle_src, needle) == null) {
            const fwd = try std.fmt.allocPrint(
                a,
                "\npub inline fn c46GetContext_{s}(comptime _: void) *@import(\"{s}.zig\").C2zContext {{ return @import(\"{s}_c_abi.zig\").c46GetContext_{s}({{}}); }}\n" ++
                    "pub inline fn c46SwapContext_{s}(next_ctx: ?*@import(\"{s}.zig\").C2zContext) ?*@import(\"{s}.zig\").C2zContext {{ return @import(\"{s}_c_abi.zig\").c46SwapContext_{s}(next_ctx); }}\n",
                .{ u, u, u, u, u, u, u, u, u },
            );
            try b_out.appendSlice(a, fwd);
        }
    }
    const bundle_path = try std.fmt.allocPrint(gpa, "{s}/wasm_bundle_{s}.zig", .{ stage_dir, group.name() });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = bundle_path, .data = b_out.items });
    return bundle_path;
}

// ============================================================================
// WebAssembly SIMD128 (`0xFD`) & Bulk-Memory/Sat-Trunc (`0xFC`) Binary Inspector
// ============================================================================

pub const WasmSimdBinaryProfile = struct {
    base: c41.WasmBinaryProfile,
    has_arena_reset_export: bool,
    code_section_bytes: usize,
    simd_0xfd_byte_hits: usize,
    relaxed_simd_0xfd_hits: usize,
    bulk_sat_0xfc_byte_hits: usize,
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

pub fn inspectWasmSimdBinary(wasm_bytes: []const u8, expected_suite_sym: []const u8) !WasmSimdBinaryProfile {
    const base = try c41.inspectWasmBinary(wasm_bytes, expected_suite_sym);
    var prof = WasmSimdBinaryProfile{
        .base = base,
        .has_arena_reset_export = false,
        .code_section_bytes = 0,
        .simd_0xfd_byte_hits = 0,
        .relaxed_simd_0xfd_hits = 0,
        .bulk_sat_0xfc_byte_hits = 0,
    };

    var pos: usize = 8;
    while (pos < wasm_bytes.len) {
        const sec_id = wasm_bytes[pos];
        pos += 1;
        const sec_len = readUleb128(wasm_bytes, &pos) orelse return error.MalformedWasmSection;
        if (pos + sec_len > wasm_bytes.len) return error.TruncatedWasmSection;

        if (sec_id == 7) {
            var sp = pos;
            const n_exp = readUleb128(wasm_bytes, &sp) orelse return error.MalformedExportSection;
            for (0..n_exp) |_| {
                const nm_len = readUleb128(wasm_bytes, &sp) orelse return error.MalformedExportName;
                if (sp + nm_len + 1 > pos + sec_len) return error.TruncatedExportEntry;
                const nm = wasm_bytes[sp .. sp + nm_len];
                sp += nm_len;
                const kind = wasm_bytes[sp];
                sp += 1;
                _ = readUleb128(wasm_bytes, &sp) orelse return error.MalformedExportIndex;
                if (kind == 0 and std.mem.eql(u8, nm, "c42_arena_reset")) {
                    prof.has_arena_reset_export = true;
                }
            }
        } else if (sec_id == 10) {
            const code_slice = wasm_bytes[pos .. pos + sec_len];
            prof.code_section_bytes = code_slice.len;
            for (code_slice, 0..) |b, bi| {
                if (b == 0xFD) {
                    prof.simd_0xfd_byte_hits += 1;
                    if (bi + 2 < code_slice.len and code_slice[bi + 1] >= 0x80 and code_slice[bi + 1] <= 0x93 and code_slice[bi + 2] == 0x02) {
                        prof.relaxed_simd_0xfd_hits += 1;
                    }
                }
                if (b == 0xFC) prof.bulk_sat_0xfc_byte_hits += 1;
            }
        }
        pos += sec_len;
    }
    return prof;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Cycle 42: purifySimdArenaAst lifts root arena hooks, removes @intCast loop bounds, and vectorizes RGBA/depth clears with strict Audit Pareto gain" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub inline fn c2zTruncCast(comptime T: type, v: anytype) T {
        \\    return @truncate(v);
        \\}
        \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\pub inline fn c2zBitCast(comptime T: type, v: anytype) T {
        \\    const V = @TypeOf(v);
        \\    if (comptime T == V) return v;
        \\    return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&v));
        \\}
        \\pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {
        \\    return @intCast(v);
        \\}
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {
        \\    return c2zCastPtr(C2zCPtr(T), p);
        \\}
        \\pub inline fn c2zDefaultAllocator() @import("std").mem.Allocator {
        \\    return @import("std").heap.page_allocator;
        \\}
        \\fn c2zHeapAllocWith(gpa: @import("std").mem.Allocator, sz: usize) ?*anyopaque {
        \\    _ = gpa;
        \\    _ = sz;
        \\    return null;
        \\}
        \\fn c2zHeapFreeWith(gpa: @import("std").mem.Allocator, ptr: ?*anyopaque) void {
        \\    _ = gpa;
        \\    _ = ptr;
        \\}
        \\pub const Fb = struct { width: i32, height: i32, color_buffer: C2zCPtr(u8), depth_buffer: C2zCPtr(f32) };
        \\pub fn clearDepth(fb: ?*Fb, depth: f32) void {
        \\    const n: i32 = fb.?.*.width * fb.?.*.height;
        \\    if (n > 0) {
        \\        for (0..@intCast(n)) |i| {
        \\            fb.?.*.depth_buffer[i] = depth;
        \\        }
        \\    }
        \\}
        \\pub fn clearColor(fb: ?*Fb, r: u8, g: u8, b: u8, a: u8) void {
        \\    const n: i32 = fb.?.*.width * fb.?.*.height;
        \\    for (0..c2zLoopBound(0, n)) |c2z_for_1| {
        \\        const i: i32 = c2zTruncInt(i32, c2z_for_1);
        \\        fb.?.*.color_buffer[@import("std").math.cast(usize, (i * 4) + 0) orelse 0] = r;
        \\        fb.?.*.color_buffer[@import("std").math.cast(usize, (i * 4) + 1) orelse 0] = g;
        \\        fb.?.*.color_buffer[@import("std").math.cast(usize, (i * 4) + 2) orelse 0] = b;
        \\        fb.?.*.color_buffer[@import("std").math.cast(usize, (i * 4) + 3) orelse 0] = a;
        \\    }
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, sample);
    const res = try purifySimdArenaAstWithStats(gpa, sample, null);
    defer gpa.free(res.code);

    try std.testing.expectEqual(@as(usize, 1), res.stats.arena_modules_hooked);
    try std.testing.expectEqual(@as(usize, 1), res.stats.intcast_loop_bounds_lifted);
    try std.testing.expectEqual(@as(usize, 2), res.stats.simd_fill_loops_vectorized);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "c2zIsRootArena") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "@memset(c2z_dst32[0..c2z_n], c2z_px32)") != null);

    const aud1 = try audit.auditSource(gpa, res.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));
    try std.testing.expect(aud1.count(.N03) < aud0.count(.N03));
}

test "Cycle 42: L1D Arena/Bump Reset Pool executes O(1) alloc, in-place realloc, LIFO pop, and live==0 auto-reset" {
    const Pool = struct {
        var buf: [4096]u8 align(16) = undefined;
        var off: usize = 0;
        var live: usize = 0;

        fn alloc(sz: usize) ?[*]u8 {
            const hdr: usize = 16;
            const total = ((sz + hdr) + 15) & ~@as(usize, 15);
            if (off + total > buf.len) return null;
            const o = off;
            off += total;
            live += 1;
            std.mem.writeInt(usize, buf[o..][0..@sizeOf(usize)], total, .little);
            return buf[o + hdr ..].ptr;
        }
        fn reallocInPlace(p: [*]u8, sz: usize) ?[*]u8 {
            const hdr: usize = 16;
            const base = p - hdr;
            const old_total = std.mem.readInt(usize, base[0..@sizeOf(usize)], .little);
            const base_off = @intFromPtr(base) - @intFromPtr(&buf[0]);
            if (base_off + old_total == off) {
                const new_total = ((sz + hdr) + 15) & ~@as(usize, 15);
                if (base_off + new_total <= buf.len) {
                    off = base_off + new_total;
                    std.mem.writeInt(usize, buf[base_off..][0..@sizeOf(usize)], new_total, .little);
                    return p;
                }
            }
            return null;
        }
        fn free(p: [*]u8) void {
            const hdr: usize = 16;
            const base = p - hdr;
            const total = std.mem.readInt(usize, base[0..@sizeOf(usize)], .little);
            live -= 1;
            if (live == 0) {
                off = 0;
            } else if ((@intFromPtr(base) - @intFromPtr(&buf[0])) + total == off) {
                off -= total;
            }
        }
    };

    const a1 = Pool.alloc(64).?;
    try std.testing.expectEqual(@as(usize, 0), @intFromPtr(a1) & 15);
    const a2 = Pool.alloc(32).?;
    const a2_grown = Pool.reallocInPlace(a2, 128).?;
    try std.testing.expectEqual(@intFromPtr(a2), @intFromPtr(a2_grown));
    Pool.free(a2_grown);
    try std.testing.expectEqual(@as(usize, 80), Pool.off);
    Pool.free(a1);
    try std.testing.expectEqual(@as(usize, 0), Pool.off);
    try std.testing.expectEqual(@as(usize, 0), Pool.live);
}
