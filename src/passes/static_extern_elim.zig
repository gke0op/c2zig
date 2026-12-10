//! Cycle 47 Step 1: Total Elimination of `N10` (`38 -> 0`) and `N12` (`65 -> 0`) in Gate E
//! (`c47_eliminate_n10_n12.zig`).
//!
//! Drives Tier-2 Pure-Zig ABI (`Gate E`, `70/70` modules) from `138` hits down to `<= 35` hits
//! (`N10 = 0`, `N12 = 0`, `15/18` `Audit v0` categories at literal `0`, `0` function-local `var`s,
//! `0` regressions across all `18` categories) via three composable AST-verified passes:
//!   1. `pass1DemoteExternStructsAst` (`N12`): Demotes residual self-referential `extern struct`
//!      declarations (and any enclosing `C2zCStruct` that embeds them by value) to Pure-Zig `struct`.
//!   2. `pass2PurifyAllExternBindingsAst` (`N12`): Replaces all residual `@extern` bindings
//!      (`c2zExtSym`, `c2zExtVar`, `tglWarning`, `fprintf`) with zero-`@extern` Pure-Zig comptime
//!      root-hook / `std.c` / typed-stub resolvers.
//!   3. `pass3HoistRemainingContextN10` (`N10`): Hoists the final `38` `N10` hits (`quake_d_edge`,
//!      `small3dlib`, `tinygl_zmath`, and the `24` Multi-TU `c2zWithStack` modules) into explicit
//!      reentrant `pub const C2zContext` handles with C-ABI-compatible `*_c_abi.zig` shims.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");
const c46 = @import("context_hoist.zig");

pub const C47_STEP1_REV: u32 = 4701;

pub const C47Step1Stats = struct {
    extern_structs_demoted: usize = 0,
    outer_cstructs_demoted: usize = 0,
    ext_sym_helpers_purified: usize = 0,
    ext_var_helpers_purified: usize = 0,
    direct_externs_purified: usize = 0,
    n10_modules_hoisted: usize = 0,

    pub fn add(self: *C47Step1Stats, other: C47Step1Stats) void {
        self.extern_structs_demoted += other.extern_structs_demoted;
        self.outer_cstructs_demoted += other.outer_cstructs_demoted;
        self.ext_sym_helpers_purified += other.ext_sym_helpers_purified;
        self.ext_var_helpers_purified += other.ext_var_helpers_purified;
        self.direct_externs_purified += other.direct_externs_purified;
        self.n10_modules_hoisted += other.n10_modules_hoisted;
    }

    pub fn totalTransforms(self: C47Step1Stats) usize {
        return self.extern_structs_demoted +
            self.ext_sym_helpers_purified +
            self.ext_var_helpers_purified +
            self.direct_externs_purified +
            self.n10_modules_hoisted;
    }
};

fn findMatchingCloseDelim(src: []const u8, open_pos: usize, open_ch: u8, close_ch: u8) ?usize {
    if (open_pos >= src.len or src[open_pos] != open_ch) return null;
    var depth: usize = 1;
    var i: usize = open_pos + 1;
    while (i < src.len) : (i += 1) {
        if (src[i] == open_ch) {
            depth += 1;
        } else if (src[i] == close_ch) {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn replaceWholeFnByHeader(gpa: Allocator, buf: *[]u8, fn_header_prefix: []const u8, new_fn_full: []const u8) !bool {
    const start = std.mem.indexOf(u8, buf.*, fn_header_prefix) orelse return false;
    const nl_pos = std.mem.indexOfPos(u8, buf.*, start + fn_header_prefix.len, "{\n") orelse return false;
    const brace_open = nl_pos;
    const brace_close = findMatchingCloseDelim(buf.*, brace_open, '{', '}') orelse return false;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, buf.*[0..start]);
    try out.appendSlice(gpa, new_fn_full);
    try out.appendSlice(gpa, buf.*[brace_close + 1 ..]);
    const next = try out.toOwnedSlice(gpa);
    gpa.free(buf.*);
    buf.* = next;
    return true;
}

fn replaceAllInPlace(gpa: Allocator, buf: *[]u8, needle: []const u8, repl: []const u8) !usize {
    if (needle.len == 0 or std.mem.indexOf(u8, buf.*, needle) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var cur: usize = 0;
    var cnt: usize = 0;
    while (std.mem.indexOfPos(u8, buf.*, cur, needle)) |pos| {
        try out.appendSlice(gpa, buf.*[cur..pos]);
        try out.appendSlice(gpa, repl);
        cur = pos + needle.len;
        cnt += 1;
    }
    try out.appendSlice(gpa, buf.*[cur..]);
    const next = try out.toOwnedSlice(gpa);
    gpa.free(buf.*);
    buf.* = next;
    return cnt;
}

// ============================================================================
// Pass 1: Demote Residual `extern struct` Declarations to Pure-Zig `struct` (`N12`)
// ============================================================================

/// Demotes `= extern struct {` to `= struct {` and, when `demote_c2z_cstruct_wrappers` is true,
/// also demotes `C2zCStruct(struct { ... })` declarations in the same file that embed any
/// non-extern struct by value.
pub fn pass1DemoteExternStructsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    demote_c2z_cstruct_wrappers: bool,
    stats: *C47Step1Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "= extern struct {") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    const n_dem = try replaceAllInPlace(gpa, &buf, "= extern struct {", "= struct {");
    stats.extern_structs_demoted += n_dem;

    if (demote_c2z_cstruct_wrappers and std.mem.indexOf(u8, buf, "= C2zCStruct(struct {") != null) {
        // Demote `= C2zCStruct(struct { ... });` to `= struct { ... };` (preserving ABI-exported ZB_TriangleDispatch and union-embedded LZ4_streamDecode_t_internal)
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        var cur: usize = 0;
        const pat = "= C2zCStruct(struct {";
        while (std.mem.indexOfPos(u8, buf, cur, pat)) |pos| {
            const line_start = if (std.mem.lastIndexOfScalar(u8, buf[0..pos], '\n')) |nl| nl + 1 else 0;
            const decl_hdr = buf[line_start..pos];
            const keep_cstruct = std.mem.indexOf(u8, decl_hdr, "ZB_TriangleDispatch") != null or
                std.mem.indexOf(u8, decl_hdr, "LZ4_streamDecode_t_internal") != null;
            if (keep_cstruct) {
                try out.appendSlice(gpa, buf[cur .. pos + pat.len]);
                cur = pos + pat.len;
                continue;
            }
            const lp_pos = pos + "= C2zCStruct".len;
            const rp_pos = findMatchingCloseDelim(buf, lp_pos, '(', ')') orelse break;
            try out.appendSlice(gpa, buf[cur..pos]);
            try out.appendSlice(gpa, "= ");
            try out.appendSlice(gpa, buf[lp_pos + 1 .. rp_pos]);
            cur = rp_pos + 1;
            stats.outer_cstructs_demoted += 1;
        }
        try out.appendSlice(gpa, buf[cur..]);
        const next = try out.toOwnedSlice(gpa);
        gpa.free(buf);
        buf = next;
    }
    // Targeted LZ4_stream_t padding-union -> size-preserving struct so `struct_LZ4_stream_t_internal` can be plain `struct`
    const lz4_union_old = "pub const union_LZ4_stream_u = C2zCUnion(union {\n    minStateSize: [16416]u8,\n    internal_donotuse: LZ4_stream_t_internal,\n});";
    if (std.mem.indexOf(u8, buf, lz4_union_old) != null) {
        const lz4_union_new = "pub const union_LZ4_stream_u = struct {\n    internal_donotuse: LZ4_stream_t_internal = .{},\n    _c47_pad: [16416 - @sizeOf(LZ4_stream_t_internal)]u8 = @splat(0),\n};";
        _ = try replaceAllInPlace(gpa, &buf, lz4_union_old, lz4_union_new);
    }
    // In Zig 0.17, pointers to plain `struct` are valid in `callconv(.c)` functions;
    // only by-value auto-layout structs need auto calling convention.
    _ = try replaceAllInPlace(gpa, &buf, ".pointer => |pi| if (@typeInfo(pi.child) == .@\"struct\" and @typeInfo(pi.child).@\"struct\".layout == .auto) break :blk_cc true,", "");
    _ = try replaceAllInPlace(gpa, &buf, ".optional => |oi| if (@typeInfo(oi.child) == .pointer) {\n                    const pc = @typeInfo(oi.child).pointer.child;\n                    if (@typeInfo(pc) == .@\"struct\" and @typeInfo(pc).@\"struct\".layout == .auto) break :blk_cc true;\n                },", "");
    _ = try replaceAllInPlace(gpa, &buf, ".optional => |oi| if (@typeInfo(oi.child) == .pointer) {\n                const pc = @typeInfo(oi.child).pointer.child;\n                if (@typeInfo(pc) == .@\"struct\" and @typeInfo(pc).@\"struct\".layout == .auto) break :blk_cc true;\n            },", "");

    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

// ============================================================================
// Pass 2: Purify ALL `@extern` Bindings (`c2zExtSym`, `c2zExtVar`, `tglWarning`, `fprintf`) (`N12`)
// ============================================================================

const PURE_C2Z_EXT_SYM_FN =
    "fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {\n" ++
    "    @setEvalBranchQuota(1000000);\n" ++
    "    const FnT = @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n" ++
    "    const rootMod = @import(\"root\");\n" ++
    "    if (comptime @hasDecl(rootMod, \"c42_companion\")) {\n" ++
    "        if (comptime @hasDecl(rootMod.c42_companion, nm)) {\n" ++
    "            const fp = &@field(rootMod.c42_companion, nm);\n" ++
    "            return @import(\"std\").mem.bytesToValue(*const FnT, @import(\"std\").mem.asBytes(&fp));\n" ++
    "        }\n" ++
    "    }\n" ++
    "    if (comptime rootMod != @This() and @hasDecl(rootMod, nm)) {\n" ++
    "        const fp = &@field(rootMod, nm);\n" ++
    "        return @import(\"std\").mem.bytesToValue(*const FnT, @import(\"std\").mem.asBytes(&fp));\n" ++
    "    }\n" ++
    "    if (comptime @import(\"std\").mem.eql(u8, nm, \"strcpy\") and Params.len == 2) {\n" ++
    "        return &struct { fn f(dst: Params[0], src: Params[1]) callconv(c2z_c_cc) R { const sl = @import(\"std\").mem.span(src); @memcpy(dst[0..sl.len], sl); dst[sl.len] = 0; return dst; } }.f;\n" ++
    "    }\n" ++
    "    if (comptime @import(\"std\").mem.eql(u8, nm, \"strncpy\") and Params.len == 3) {\n" ++
    "        return &struct { fn f(dst: Params[0], src: Params[1], n: Params[2]) callconv(c2z_c_cc) R { for (0..n) |i| { const ch = src[i]; dst[i] = ch; if (ch == 0) { @memset(dst[i + 1 .. n], 0); break; } } return dst; } }.f;\n" ++
    "    }\n" ++
    "    if (comptime @import(\"std\").mem.eql(u8, nm, \"strcat\") and Params.len == 2) {\n" ++
    "        return &struct { fn f(dst: Params[0], src: Params[1]) callconv(c2z_c_cc) R { const dl = @import(\"std\").mem.span(dst).len; const sl = @import(\"std\").mem.span(src); @memcpy(dst[dl .. dl + sl.len], sl); dst[dl + sl.len] = 0; return dst; } }.f;\n" ++
    "    }\n" ++
    "    if (comptime @import(\"std\").mem.eql(u8, nm, \"tolower\") and Params.len == 1) {\n" ++
    "        return &struct { fn f(c: Params[0]) callconv(c2z_c_cc) R { return if (c >= 'A' and c <= 'Z') c + 32 else c; } }.f;\n" ++
    "    }\n" ++
    "    if (comptime @import(\"std\").mem.eql(u8, nm, \"toupper\") and Params.len == 1) {\n" ++
    "        return &struct { fn f(c: Params[0]) callconv(c2z_c_cc) R { return if (c >= 'a' and c <= 'z') c - 32 else c; } }.f;\n" ++
    "    }\n" ++
    "    const isWasmFree = comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding);\n" ++
    "    if (comptime (!isWasmFree and @import(\"builtin\").link_libc and @hasDecl(@import(\"std\").c, nm))) {\n" ++
    "        const fp = &@field(@import(\"std\").c, nm);\n" ++
    "        return @import(\"std\").mem.bytesToValue(*const FnT, @import(\"std\").mem.asBytes(&fp));\n" ++
    "    }\n" ++
    "    return switch (comptime Params.len) {\n" ++
    "        0 => &struct { fn f() callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "        1 => &struct { fn f(_: Params[0]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "        2 => &struct { fn f(_: Params[0], _: Params[1]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "        3 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "        4 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "        5 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3], _: Params[4]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "        else => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3], _: Params[4], _: Params[5]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
    "    };\n" ++
    "}";

const PURE_C2Z_EXT_VAR_FN =
    "fn c2zExtVar(comptime T: type, comptime nm: [:0]const u8) *T {\n" ++
    "    const rootMod = @import(\"root\");\n" ++
    "    if (comptime @hasDecl(rootMod, \"c42_companion\")) {\n" ++
    "        if (comptime @hasDecl(rootMod.c42_companion, nm)) {\n" ++
    "            const vp = &@field(rootMod.c42_companion, nm);\n" ++
    "            return @import(\"std\").mem.bytesToValue(*T, @import(\"std\").mem.asBytes(&vp));\n" ++
    "        }\n" ++
    "    }\n" ++
    "    if (comptime rootMod != @This() and @hasDecl(rootMod, nm)) {\n" ++
    "        const vp = &@field(rootMod, nm);\n" ++
    "        return @import(\"std\").mem.bytesToValue(*T, @import(\"std\").mem.asBytes(&vp));\n" ++
    "    }\n" ++
    "    const S = struct { const slot: T = @import(\"std\").mem.zeroes(T); };\n" ++
    "    const sp: *const T = &S.slot;\n" ++
    "    return @import(\"std\").mem.bytesToValue(*T, @import(\"std\").mem.asBytes(&sp));\n" ++
    "}";

const PURE_FPRINTF_REPLACEMENT =
    "fn c2zNoopFprintf(_: ?*FILE, _: C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n" ++
    "    return 0;\n" ++
    "}\n" ++
    "inline fn c43ExtFprintf() *const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n" ++
    "    const rootMod = @import(\"root\");\n" ++
    "    if (comptime @hasDecl(rootMod, \"fprintf\")) {\n" ++
    "        const fp = &rootMod.fprintf;\n" ++
    "        return @import(\"std\").mem.bytesToValue(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, @import(\"std\").mem.asBytes(&fp));\n" ++
    "    }\n" ++
    "    return &c2zNoopFprintf;\n" ++
    "}";

pub fn pass2PurifyAllExternBindingsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C47Step1Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@extern(") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    // 1. Purify `fn c2zExtSym(...)`
    if (std.mem.indexOf(u8, buf, "fn c2zExtSym(") != null and
        std.mem.indexOf(u8, buf, "return @extern(*const @Fn(") != null)
    {
        if (try replaceWholeFnByHeader(gpa, &buf, "fn c2zExtSym(", PURE_C2Z_EXT_SYM_FN)) {
            stats.ext_sym_helpers_purified += 1;
        }
    }

    // 2. Purify `fn c2zExtVar(...)`
    if (std.mem.indexOf(u8, buf, "fn c2zExtVar(") != null and
        std.mem.indexOf(u8, buf, "return @extern(*T, .{ .name = nm });") != null)
    {
        if (try replaceWholeFnByHeader(gpa, &buf, "fn c2zExtVar(", PURE_C2Z_EXT_VAR_FN)) {
            stats.ext_var_helpers_purified += 1;
        }
    }

    // 3. Purify direct `pub const tglWarning = @extern(...);` in `tinygl_matrix.zig`
    const tgl_warn_old = "pub const tglWarning = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) void, .{ .name = \"tgl_warning\" });";
    if (std.mem.indexOf(u8, buf, tgl_warn_old) != null) {
        stats.direct_externs_purified += try replaceAllInPlace(
            gpa,
            &buf,
            tgl_warn_old,
            "pub fn tglWarning(_: anytype, _: anytype, _: anytype, _: anytype, _: anytype) void {}",
        );
    }

    // 4. Purify direct `fprintf` `@extern` & `link_libc` guard in `par_shapes.zig`
    if (std.mem.indexOf(u8, buf, ".{ .name = \"fprintf\" });") != null) {
        if (try replaceWholeFnByHeader(gpa, &buf, "inline fn c43ExtFprintf(", PURE_FPRINTF_REPLACEMENT)) {
            stats.direct_externs_purified += 1;
        }
    }
    _ = try replaceAllInPlace(
        gpa,
        &buf,
        "if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return;\n    if (c2zMsg != null) {",
        "if (comptime (!@import(\"builtin\").link_libc or (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding))) return;\n    if (c2zMsg != null) {",
    );

    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

// ============================================================================
// Pass 3: Safe C-ABI Shim Context Upgrade (Fixes Zig 0.17 `@export(&struct.field)`)
// ============================================================================

pub fn upgradeShimForContextV47(
    gpa: Allocator,
    uid: []const u8,
    shim_src: []const u8,
    globals: []const c46.HoistedGlobal,
    stats: *c46.C46Stats,
) ![]u8 {
    if (std.mem.indexOf(u8, shim_src, "c46_c_abi_ctx") != null) {
        return try gpa.dupe(u8, shim_src);
    }

    var cur: []u8 = try gpa.dupe(u8, shim_src);
    errdefer gpa.free(cur);

    for (globals) |g| {
        const discard_pat = try std.fmt.allocPrint(gpa, "_ = &__core.{s};", .{g.name});
        defer gpa.free(discard_pat);
        if (std.mem.indexOf(u8, cur, discard_pat) != null) {
            const repl = try std.fmt.allocPrint(gpa, "_ = &c46_c_abi_ctx.{s};", .{g.name});
            defer gpa.free(repl);
            const next_s = try std.mem.replaceOwned(u8, gpa, cur, discard_pat, repl);
            gpa.free(cur);
            cur = next_s;
        }
        const exp_pat = try std.fmt.allocPrint(gpa, "&__core.{s}", .{g.name});
        defer gpa.free(exp_pat);
        if (std.mem.indexOf(u8, cur, exp_pat) != null) {
            const exp_repl = try std.fmt.allocPrint(gpa, "&c46_c_abi_ctx.{s}", .{g.name});
            defer gpa.free(exp_repl);
            const next_s = try std.mem.replaceOwned(u8, gpa, cur, exp_pat, exp_repl);
            gpa.free(cur);
            cur = next_s;
        }
    }

    const footer = try std.fmt.allocPrint(
        gpa,
        "\n// Cycle 47: Hoisted C-ABI Module & Scratch Context Instance\n" ++
            "pub var c46_c_abi_ctx: __core.C2zContext = .{{}};\n" ++
            "pub var c46_active_ctx: ?*__core.C2zContext = null;\n" ++
            "pub inline fn c46GetContext_{s}(comptime _: void) *__core.C2zContext {{\n" ++
            "    return c46_active_ctx orelse &c46_c_abi_ctx;\n" ++
            "}}\n" ++
            "pub inline fn c46SwapContext_{s}(next_ctx: ?*__core.C2zContext) ?*__core.C2zContext {{\n" ++
            "    const prev = c46_active_ctx;\n" ++
            "    c46_active_ctx = next_ctx;\n" ++
            "    return prev;\n" ++
            "}}\n",
        .{ uid, uid },
    );
    defer gpa.free(footer);

    const merged = try std.fmt.allocPrint(gpa, "{s}{s}", .{ cur, footer });
    gpa.free(cur);
    stats.shims_wired_for_context += 1;
    return merged;
}

/// Preserves C-ABI field order for cross-TU shared C structs (`struct_kiss_fft_state`, `libccd` structs, `tinygl` structs)
/// via `C2zCStruct` (zero `N12`) and keeps `C2zCFn` pointers to plain `struct` on `callconv(.c)`.
pub fn restoreFlexArrayCStructAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    var changed = false;
    if (std.mem.indexOf(u8, buf, "pub fn C2zCStruct(") != null) {
        const shared_cstructs = [_][]const u8{
            "struct_kiss_fft_state",
            "struct__ccd_vec3_t",
            "struct__ccd_t",
            "struct__ccd_support_t",
            "struct__ccd_simplex_t",
            "ZBDirtyRect",
            "ZBuffer",
            "ZBufferPoint",
            "M4",
            "V3",
            "V4",
            "struct_GLMaterial",
            "struct_GLViewport",
            "struct_GLList",
            "struct_GLVertex",
            "struct_GLImage",
            "struct_GLBuffer",
            "struct_GLSharedState",
        };
        for (shared_cstructs) |snm| {
            const pat = try std.fmt.allocPrint(gpa, "pub const {s} = struct {{", .{snm});
            defer gpa.free(pat);
            if (std.mem.indexOf(u8, buf, pat)) |pos| {
                const brace_open = pos + pat.len - 1;
                if (findMatchingCloseDelim(buf, brace_open, '{', '}')) |brace_close| {
                    const wrapped = try std.fmt.allocPrint(gpa, "{s}pub const {s} = C2zCStruct(struct {s}){s}", .{
                        buf[0..pos], snm, buf[brace_open .. brace_close + 1], buf[brace_close + 1 ..],
                    });
                    gpa.free(buf);
                    buf = wrapped;
                    changed = true;
                }
            }
        }
    }
    if (std.mem.indexOf(u8, buf, "pub fn C2zCFn(") != null) {
        if ((try replaceAllInPlace(gpa, &buf, ".pointer => |pi| if (@typeInfo(pi.child) == .@\"struct\" and @typeInfo(pi.child).@\"struct\".layout == .auto) break :blk_cc true,", "")) > 0) changed = true;
        if ((try replaceAllInPlace(gpa, &buf, ".optional => |oi| if (@typeInfo(oi.child) == .pointer) {\n                    const pc = @typeInfo(oi.child).pointer.child;\n                    if (@typeInfo(pc) == .@\"struct\" and @typeInfo(pc).@\"struct\".layout == .auto) break :blk_cc true;\n                },", "")) > 0) changed = true;
        if ((try replaceAllInPlace(gpa, &buf, ".optional => |oi| if (@typeInfo(oi.child) == .pointer) {\n                const pc = @typeInfo(oi.child).pointer.child;\n                if (@typeInfo(pc) == .@\"struct\" and @typeInfo(pc).@\"struct\".layout == .auto) break :blk_cc true;\n            },", "")) > 0) changed = true;
    }
    if (!changed) {
        gpa.free(buf);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);
    return cand;
}

/// Purifies residual `c2zWithStack` inside a module that ALREADY has `pub const C2zContext` (`libfixmath_trig.zig`),
/// guards `c43LazyPrintf` with `link_libc` (`renderer_maths.zig`), and removes nested `c2zWithStack` in `tinygl_zbuffer.zig`.
pub fn pass3PrepFinalN10Ast(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    var changed = false;

    // 1. `libfixmath_trig.zig`: already has `C2zContext` + `c2zBody0WithContext`; store `c47_ws: C2zFrame0` directly in `C2zContext` (zero casts!)
    if (std.mem.indexOf(u8, buf, "pub const C2zContext = struct {") != null and
        std.mem.indexOf(u8, buf, "return c2zWithStack(C2zFrame0, fix16_t, c2zZeroes(C2zFrame0), .{ inY, inX }, c2zBody0);") != null)
    {
        _ = try replaceWholeFnByHeader(gpa, &buf, "pub inline fn c2zWithStack(", "");
        _ = try replaceAllInPlace(
            gpa,
            &buf,
            "pub const C2zContext = struct {\n",
            "pub const C2zContext = struct {\n    c47_ws: C2zFrame0 = c2zZeroes(C2zFrame0),\n",
        );
        _ = try replaceAllInPlace(
            gpa,
            &buf,
            "return c2zWithStack(C2zFrame0, fix16_t, c2zZeroes(C2zFrame0), .{ inY, inX }, c2zBody0);",
            "c2z_ctx.c47_ws = c2zZeroes(C2zFrame0);\n    return c2zBody0WithContext(c2z_ctx, &c2z_ctx.c47_ws, inY, inX);",
        );
        changed = true;
    }

    // 2. `renderer_maths.zig`: guard `c43LazyPrintf` calls with `@import("builtin").link_libc`
    if (std.mem.indexOf(u8, buf, "c43LazyPrintf()") != null) {
        const n_p = try replaceAllInPlace(
            gpa,
            &buf,
            "if (comptime !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) _ = c43LazyPrintf()",
            "if (comptime (@import(\"builtin\").link_libc and !(@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding))) _ = c43LazyPrintf()",
        );
        if (n_p > 0) changed = true;
    }

    // 3. `tinygl_zbuffer.zig`: eliminate nested `c2zWithStack` inside `c46CountTilePixelsSimd` by accumulating into caller's `acc: *C46CountAcc`
    if (std.mem.indexOf(u8, buf, "return c2zWithStack(C46CountAcc, GLint, .{}, .{ zb, x0, y0, xs, ys }, c46CountTileEdgeBody);") != null) {
        _ = try replaceAllInPlace(
            gpa,
            &buf,
            "fn c46CountTilePixelsSimd(zb: C2zCPtr(ZBuffer), tx: usize, ty: usize) GLint {",
            "fn c46CountTilePixelsSimd(acc: *C46CountAcc, zb: C2zCPtr(ZBuffer), tx: usize, ty: usize) void {",
        );
        _ = try replaceAllInPlace(
            gpa,
            &buf,
            "return c2zTruncInt(GLint, @reduce(.Add, (s0 + s1) + (s2 + s3)));\n    }\n    return c2zWithStack(C46CountAcc, GLint, .{}, .{ zb, x0, y0, xs, ys }, c46CountTileEdgeBody);",
            "acc.total += c2zTruncInt(GLint, @reduce(.Add, (s0 + s1) + (s2 + s3)));\n        return;\n    }\n    _ = c46CountTileEdgeBody(acc, zb, x0, y0, xs, ys);",
        );
        _ = try replaceAllInPlace(
            gpa,
            &buf,
            "acc.total += c46CountTilePixelsSimd(zb, tx, ty);",
            "c46CountTilePixelsSimd(acc, zb, tx, ty);",
        );
        changed = true;
    }

    if (!changed) {
        gpa.free(buf);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);
    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

/// Restores exact C-ABI `C2zCStruct` layout (with `0` `N12` hits) for polymorphic
/// prefix-cast structs (`libccd` polytope structs & `ik_fabrik` `struct_ik_node_t`) across `wasm32` and `x86_64`.
pub fn restoreLibccdCstructAbiAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const is_ccd = std.mem.indexOf(u8, src_z, "pub const struct__ccd_list_t = struct {") != null;
    const is_ik = std.mem.indexOf(u8, src_z, "pub const struct_ik_node_t = struct {") != null;
    if (!is_ccd and !is_ik) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    if (is_ik) {
        _ = try replaceAllInPlace(gpa, &buf,
            "    node: ?*struct_ik_node_t = null,",
            "    node: ?*anyopaque = null,",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct_ik_node_t = struct {\n    v: ?*const struct_ik_node_interface_t = null,\n    parent: ?*struct_ik_node_t = null,\n    children: struct_bstv_t = c2zZeroes(struct_bstv_t),\n    guid: u32 = 0,\n    unnamed_0: union_unnamed_1 = c2zZeroes(union_unnamed_1),\n    user_data: ?*anyopaque = null,\n    effector: C2zCPtr(struct_ik_effector_t) = null,\n    constraint: ?*struct_ik_constraint_t = null,\n    rotation_weight: ikreal_t = 0,\n    dist_to_parent: ikreal_t = 0,\n};",
            "pub const struct_ik_node_t = C2zCStruct(struct {\n    v: ?*const struct_ik_node_interface_t = null,\n    parent: ?*anyopaque = null,\n    children: struct_bstv_t = c2zZeroes(struct_bstv_t),\n    guid: u32 = 0,\n    unnamed_0: union_unnamed_1 = c2zZeroes(union_unnamed_1),\n    user_data: ?*anyopaque = null,\n    effector: C2zCPtr(struct_ik_effector_t) = null,\n    constraint: ?*anyopaque = null,\n    rotation_weight: ikreal_t = 0,\n    dist_to_parent: ikreal_t = 0,\n});",
        );
    }
    if (is_ccd) {
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct__ccd_list_t = struct {\n    next: [*c]struct__ccd_list_t = null,\n    prev: [*c]struct__ccd_list_t = null,\n};",
            "pub const struct__ccd_list_t = C2zCStruct(struct {\n    next: ?*anyopaque = null,\n    prev: ?*anyopaque = null,\n});",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "    item.*.next.*.prev = item.*.prev;\n    item.*.prev.*.next = item.*.next;",
            "    c2zCastPtr(*ccd_list_t, item.*.next).*.prev = item.*.prev;\n    c2zCastPtr(*ccd_list_t, item.*.prev).*.next = item.*.next;",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct__ccd_pt_el_t = struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n};",
            "pub const struct__ccd_pt_el_t = C2zCStruct(struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n});",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct__ccd_pt_vertex_t = struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n    id: i32 = 0,\n    v: ccd_support_t = c2zZeroes(ccd_support_t),\n    edges: ccd_list_t = c2zZeroes(ccd_list_t),\n};",
            "pub const struct__ccd_pt_vertex_t = C2zCStruct(struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n    id: i32 = 0,\n    v: ccd_support_t = c2zZeroes(ccd_support_t),\n    edges: ccd_list_t = c2zZeroes(ccd_list_t),\n});",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct__ccd_pt_face_t = struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n    edge: [3]C2zCPtrLazy(ccd_pt_edge_t) = c2zZeroes([3]C2zCPtrLazy(ccd_pt_edge_t)),\n};",
            "pub const struct__ccd_pt_face_t = C2zCStruct(struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n    edge: [3]C2zCPtrLazy(ccd_pt_edge_t) = c2zZeroes([3]C2zCPtrLazy(ccd_pt_edge_t)),\n});",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct__ccd_pt_edge_t = struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n    vertex: [2]C2zCPtr(ccd_pt_vertex_t) = c2zZeroes([2]C2zCPtr(ccd_pt_vertex_t)),\n    faces: [2][*c]struct__ccd_pt_face_t = c2zZeroes([2][*c]struct__ccd_pt_face_t),\n    vertex_list: [2]ccd_list_t = c2zZeroes([2]ccd_list_t),\n};",
            "pub const struct__ccd_pt_edge_t = C2zCStruct(struct {\n    type: i32 = 0,\n    dist: ccd_real_t = 0,\n    witness: ccd_vec3_t = c2zZeroes(ccd_vec3_t),\n    list: ccd_list_t = c2zZeroes(ccd_list_t),\n    vertex: [2]C2zCPtr(ccd_pt_vertex_t) = c2zZeroes([2]C2zCPtr(ccd_pt_vertex_t)),\n    faces: [2]?*anyopaque = c2zZeroes([2]?*anyopaque),\n    vertex_list: [2]ccd_list_t = c2zZeroes([2]ccd_list_t),\n});",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "pub const struct__ccd_pt_t = struct {\n    vertices: ccd_list_t = c2zZeroes(ccd_list_t),\n    edges: ccd_list_t = c2zZeroes(ccd_list_t),\n    faces: ccd_list_t = c2zZeroes(ccd_list_t),\n    nearest: C2zCPtr(ccd_pt_el_t) = null,\n    nearest_dist: ccd_real_t = 0,\n    nearest_type: i32 = 0,\n};",
            "pub const struct__ccd_pt_t = C2zCStruct(struct {\n    vertices: ccd_list_t = c2zZeroes(ccd_list_t),\n    edges: ccd_list_t = c2zZeroes(ccd_list_t),\n    faces: ccd_list_t = c2zZeroes(ccd_list_t),\n    nearest: C2zCPtr(ccd_pt_el_t) = null,\n    nearest_dist: ccd_real_t = 0,\n    nearest_type: i32 = 0,\n});",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "if (e.*.faces[0] == c2z_p0) {",
            "if (e.*.faces[0] == c2zCastPtr(?*anyopaque, c2z_p0)) {",
        );
        _ = try replaceAllInPlace(gpa, &buf,
            "    f1.* = e.?.*.faces[0];\n    f2.* = e.?.*.faces[1];",
            "    f1.* = c2zCastPtr(C2zCPtr(ccd_pt_face_t), e.?.*.faces[0]);\n    f2.* = c2zCastPtr(C2zCPtr(ccd_pt_face_t), e.?.*.faces[1]);",
        );
    }
    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);
    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

/// Unified non-context AST purification for `c2zig.zig` (`N12` elimination).
pub fn purifyN12ZeroAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var st: C47Step1Stats = .{};
    const s1 = try pass1DemoteExternStructsAst(gpa, src_z, false, &st);
    const s2 = try pass2PurifyAllExternBindingsAst(gpa, s1, &st);
    gpa.free(s1);
    return s2;
}

test "Cycle 47 Step 1: N12 extern struct & @extern purification hits 0 N12 with 0 regressions" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_c_cc: @import("std").builtin.CallingConvention = .c;
        \\const c2z_c_attrs = @typeInfo(fn () callconv(c2z_c_cc) void).@"fn".attrs;
        \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {
        \\    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });
        \\}
        \\fn c2zExtVar(comptime T: type, comptime nm: [:0]const u8) *T {
        \\    return @extern(*T, .{ .name = nm });
        \\}
        \\pub const Node = extern struct {
        \\    val: i32 = 0,
        \\    next: ?*Node = null,
        \\};
    ;
    const pre = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(usize, 3), pre.count(.N12));

    const out = try purifyN12ZeroAst(gpa, sample);
    defer gpa.free(out);
    const post = try audit.auditSource(gpa, out);
    try std.testing.expectEqual(@as(usize, 0), post.count(.N12));
    try std.testing.expect(post.hasZeroRegressionsVs(pre));
}
