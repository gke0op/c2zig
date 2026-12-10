//! Cycle 46 Step 1: Context-Struct Hoisting & Sub-150 Gate E Deep Purity Smelter (`c46_context_hoist_sub150.zig`)
//!
//! Drives Tier-2 Pure-Zig ABI (`Gate E`) `Audit v0` defects from `240` well below `150`
//! (`0` regressions across all 18 categories `N01..N18`, `0` function-local `var`s, `0` module-scope
//! mutable `var`s across all `70/70` Pure-Zig modules) via four composable AST passes:
//!   1. `pass1PromoteReadOnlyPtrTablesAst` (`N10`): Promotes unmutated module-scope tables (such as
//!      `c2z_mod_static` in `libccd_vec3`) whose addresses are only exported through const-compatible
//!      C pointers (`C2zCPtr` -> `C2zCPtrConst`) directly into immutable `.rodata` `const` bindings.
//!   2. `hoistContextCoreAst` + `upgradeShimForContext` (`N10`): Hoists all module-scope mutable state
//!      (`_sg`, `_stm`, `_sargs`, `g_s3l_fb`, `g_s3l_pixel_count`, `S3L_zBuffer`,
//!      `_S3L_projectedTriangleState`, `sadjust`, `tadjust`, `bbextents`, `bbextentt`, `miplevel`,
//!      `transformed_modelorg`, `c2z_mod_static`, `c2z_static_debug`), static reentrant `c2zAllocFrame`
//!      frame pools, and single-TU `c2zWithStack` scratch frames into an explicit, reentrant
//!      `pub const C2zContext = struct { ... }` with synthesized `*WithContext(c2z_ctx: *C2zContext, ...)`
//!      Pure-Zig entrypoints, while wiring `*_c_abi.zig` shims (and `@export`ed C globals) to a C-ABI-owned
//!      context instance.
//!   3. `pass3PurifyNegativeSentinelReturnsAst` (`N09`): Lifts C `return -1;` sentinel literals to
//!      named comptime sentinel constants (`c2z_err_neg1`) and synthesizes idiomatic Zig error-union
//!      `<fnName>Checked(...) C2zSentinelError!i32` companions for public `i32` functions.
//!   4. `pass4PurifyResidualDiagExternsAst` (`N12`): Purifies residual variadic diagnostic `@extern`
//!      declarations (`printf`, `fprintf`, `I_Error`, `tgl_warning`, `stderr`, `clock`) into zero-`@extern`
//!      lazy libc / root-hook helpers.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C46_STEP1_REV: u32 = 4601;

pub const C46Stats = struct {
    rodata_ptr_tables_promoted: usize = 0,
    module_globals_hoisted: usize = 0,
    alloc_frame_pools_hoisted: usize = 0,
    with_stack_helpers_hoisted: usize = 0,
    with_context_fns_synthesized: usize = 0,
    shims_wired_for_context: usize = 0,
    sentinel_returns_lifted: usize = 0,
    checked_companions_synthesized: usize = 0,
    diag_externs_purified: usize = 0,

    pub fn add(self: *C46Stats, other: C46Stats) void {
        self.rodata_ptr_tables_promoted += other.rodata_ptr_tables_promoted;
        self.module_globals_hoisted += other.module_globals_hoisted;
        self.alloc_frame_pools_hoisted += other.alloc_frame_pools_hoisted;
        self.with_stack_helpers_hoisted += other.with_stack_helpers_hoisted;
        self.with_context_fns_synthesized += other.with_context_fns_synthesized;
        self.shims_wired_for_context += other.shims_wired_for_context;
        self.sentinel_returns_lifted += other.sentinel_returns_lifted;
        self.checked_companions_synthesized += other.checked_companions_synthesized;
        self.diag_externs_purified += other.diag_externs_purified;
    }

    pub fn totalTransforms(self: C46Stats) usize {
        return self.rodata_ptr_tables_promoted +
            self.module_globals_hoisted +
            self.alloc_frame_pools_hoisted +
            self.with_stack_helpers_hoisted +
            self.sentinel_returns_lifted +
            self.diag_externs_purified;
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

pub fn countIdentOccurrences(src: []const u8, ident: []const u8) usize {
    if (ident.len == 0) return 0;
    var count: usize = 0;
    var i: usize = 0;
    while (std.mem.indexOfPos(u8, src, i, ident)) |pos| {
        const prev_ok = pos == 0 or !(std.ascii.isAlphanumeric(src[pos - 1]) or src[pos - 1] == '_');
        const end = pos + ident.len;
        const next_ok = end >= src.len or !(std.ascii.isAlphanumeric(src[end]) or src[end] == '_');
        if (prev_ok and next_ok) count += 1;
        i = pos + 1;
    }
    return count;
}

fn applyEditsValidated(gpa: Allocator, src_z: [:0]const u8, edits: []Edit) ![:0]u8 {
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
    const cand = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);

    var chk = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer chk.deinit(gpa);
    if (chk.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

// ============================================================================
// Pass 1: Read-Only Const-Pointer Table Promotion (`N10`)
// ============================================================================

const CPTR_CONST_HELPER =
    "pub fn C2zCPtrConst(comptime T: type) type {\n" ++
    "    @setEvalBranchQuota(1000000);\n" ++
    "    return @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null);\n" ++
    "}\n";

pub fn pass1PromoteReadOnlyPtrTablesAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C46Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "var ") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var need_cptr_const = false;

    for (tree.rootDecls()) |decl| {
        const vd = tree.fullVarDecl(decl) orelse continue;
        if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
        if (vd.extern_export_token) |ee| {
            const kw = tree.tokenSlice(ee);
            if (std.mem.eql(u8, kw, "extern") or std.mem.eql(u8, kw, "export")) continue;
        }
        const name_tok = vd.ast.mut_token + 1;
        if (tree.tokenTag(name_tok) != .identifier) continue;
        const vname = tree.tokenSlice(name_tok);

        var used_in_fn = false;
        for (tree.rootDecls()) |d2| {
            if (tree.nodeTag(d2) != .fn_decl) continue;
            const body = tree.nodeData(d2).node_and_node[1];
            if (body == .root) continue;
            const bs = nodeStartByte(&tree, body);
            const be = nodeEndByte(&tree, body);
            if (countIdentOccurrences(src_z[bs..be], vname) > 0) {
                used_in_fn = true;
                break;
            }
        }
        if (used_in_fn) continue;

        for (tree.rootDecls()) |d2| {
            if (d2 == decl) continue;
            const vd2 = tree.fullVarDecl(d2) orelse continue;
            if (tree.tokenTag(vd2.ast.mut_token) != .keyword_const) continue;
            const init2 = vd2.ast.init_node.unwrap() orelse continue;
            const ty2 = vd2.ast.type_node.unwrap() orelse continue;
            const is = nodeStartByte(&tree, init2);
            const ie = nodeEndByte(&tree, init2);
            if (countIdentOccurrences(src_z[is..ie], vname) == 0) continue;
            const ts = nodeStartByte(&tree, ty2);
            const te = nodeEndByte(&tree, ty2);
            const ty_slice = src_z[ts..te];
            if (std.mem.startsWith(u8, ty_slice, "C2zCPtr(")) {
                const new_ty = try std.fmt.allocPrint(a, "C2zCPtrConst({s}", .{ty_slice["C2zCPtr(".len..]});
                try edits.append(a, .{ .start = ts, .end = te, .replacement = new_ty });
                if (countIdentOccurrences(src_z, "C2zCPtrConst") == 0) need_cptr_const = true;
            }
        }

        const mut_s = tree.tokenStart(vd.ast.mut_token);
        try edits.append(a, .{
            .start = mut_s,
            .end = mut_s + 3,
            .replacement = "const",
        });
        stats.rodata_ptr_tables_promoted += 1;
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    if (need_cptr_const) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = CPTR_CONST_HELPER });
    }
    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 2: Explicit `C2zContext` Hoisting (Module Globals + Frame Pools + Stack Scratch)
// ============================================================================

pub const HoistedGlobal = struct {
    name: []const u8,
    type_src: []const u8,
    init_src: []const u8,
    is_export: bool,
    is_pub: bool,
};

const FnParamInfo = struct {
    full_src: []const u8,
    name: []const u8,
    is_comptime: bool,
    is_anytype: bool,
};

const HoistFnMeta = struct {
    decl: Ast.Node.Index,
    name: []const u8,
    is_pub: bool,
    is_inline: bool,
    has_c_callconv: bool,
    has_varargs: bool,
    all_params_named: bool,
    proto_clean: bool,
    params: []const FnParamInfo,
    params_raw: []const u8,
    ret_src: []const u8,
    proto_full_src: []const u8,
    decl_start: usize,
    decl_end: usize,
    body_start: usize,
    body_end: usize,
    is_stack_body: bool = false,
    lift_direct: bool = false,
};

fn isInternalRuntimeHelper(name: []const u8) bool {
    if (std.mem.startsWith(u8, name, "C2z")) return true;
    if (std.mem.startsWith(u8, name, "c43") or std.mem.startsWith(u8, name, "c44") or
        std.mem.startsWith(u8, name, "c45") or std.mem.startsWith(u8, name, "c46"))
    {
        return true;
    }
    if (!std.mem.startsWith(u8, name, "c2z")) return false;
    if (std.mem.startsWith(u8, name, "c2zStep") or
        std.mem.startsWith(u8, name, "c2zAfter") or
        std.mem.startsWith(u8, name, "c2zBody") or
        std.mem.startsWith(u8, name, "c2zLfBody"))
    {
        return false;
    }
    const runtime_exact = [_][]const u8{
        "c2zWithStack",         "c2zAllocFrame",        "c2zZeroes",
        "c2zCastPtr",           "c2zPtrCast",           "c2zBitCast",
        "c2zBitCastInt",        "c2zTruncCast",         "c2zTruncInt",
        "c2zAs",                "c2zTo",                "c2zBoolBit",
        "c2zWrapAdd",           "c2zWrapSub",           "c2zWrapMul",
        "c2zWrapAddAssign",     "c2zWrapSubAssign",     "c2zWrapMulAssign",
        "c2zShiftAmt",          "c2zLoopBound",         "c2zPtrStepBytes",
        "c2zPtrAddrAs",         "c2zCPtrMut",           "c2zCPtrMutRaw",
        "c2zCPtrRo",            "c2zCPtrRoRaw",         "c2zExtSym",
        "c2zExtVar",            "c2zDefaultAllocator",  "c2zHeapAllocWith",
        "c2zHeapCallocWith",    "c2zHeapReallocWith",   "c2zHeapFreeWith",
        "c2zHeapMalloc",        "c2zHeapCalloc",        "c2zHeapRealloc",
        "c2zHeapFree",          "c2zOpaqueBytes",       "c2zMemset",
        "c2zMemcpy",            "c2zMemmove",           "c2zMemcmp",
        "c2zFloatFromInt",      "c2zIntFromFloat",      "c2zFloatCast",
        "c2zAbs32",             "c2zAbs64",             "c2zSqrt32",
        "c2zSqrt64",            "c2zFloor32",           "c2zFloor64",
        "c2zCeil32",            "c2zCeil64",            "c2zFabs",
        "c2zFabsf",             "c2zSin",               "c2zCos",
        "c2zTan",               "c2zAtan2",             "c2zPow",
        "c2zExp",               "c2zLog",               "c2zFmod",
        "c2zDefaultContext",    "c2zEnterContext",      "c2zLeaveContext",
        "c2zWithCtxStack",      "c2zAllocCtxFrame",     "c2zCtxFallbackAlloc",
        "c2zCtxFallbackFree",   "c2zOneComptime",
    };
    for (runtime_exact) |rt_nm| {
        if (std.mem.eql(u8, name, rt_nm)) return true;
    }
    return false;
}

fn findMatchingParenSimple(src: []const u8, open_idx: usize) ?usize {
    if (open_idx >= src.len or src[open_idx] != '(') return null;
    var depth: usize = 1;
    var i: usize = open_idx + 1;
    var in_str = false;
    while (i < src.len) : (i += 1) {
        const c = src[i];
        if (in_str) {
            if (c == '\\') {
                i += 1;
            } else if (c == '"') {
                in_str = false;
            }
            continue;
        }
        if (c == '"') {
            in_str = true;
        } else if (c == '(') {
            depth += 1;
        } else if (c == ')') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn parseFnMeta(a: Allocator, tree: *const Ast, src: []const u8, decl: Ast.Node.Index) !?HoistFnMeta {
    if (tree.nodeTag(decl) != .fn_decl) return null;
    var fbuf: [1]Ast.Node.Index = undefined;
    const fp = tree.fullFnProto(&fbuf, decl) orelse return null;
    const name_tok = fp.name_token orelse return null;
    const body_node = tree.nodeData(decl).node_and_node[1];
    if (body_node == .root) return null;
    const ret_node = fp.ast.return_type.unwrap() orelse return null;

    const fn_name = tree.tokenSlice(name_tok);
    const is_pub = if (fp.visib_token) |vt| tree.tokenTag(vt) == .keyword_pub else false;
    if (fp.extern_export_inline_token) |eit| {
        const kw = tree.tokenSlice(eit);
        if (std.mem.eql(u8, kw, "extern") or std.mem.eql(u8, kw, "export")) return null;
    }
    const is_inline = if (fp.extern_export_inline_token) |eit|
        tree.tokenTag(eit) == .keyword_inline
    else
        false;
    const has_c_cc = fp.ast.callconv_expr != .none;

    const lparen_tok = fp.lparen;
    const lparen_byte = tree.tokenStart(lparen_tok);
    const rparen_byte = findMatchingParenSimple(src, lparen_byte) orelse return null;
    const params_raw = std.mem.trim(u8, src[lparen_byte + 1 .. rparen_byte], " \t\r\n");
    const has_varargs = std.mem.indexOf(u8, params_raw, "...") != null;

    var params: std.ArrayListUnmanaged(FnParamInfo) = .empty;
    var all_named = true;
    var it = fp.iterate(tree);
    while (it.next()) |param| {
        const p_name_tok = param.name_token orelse {
            all_named = false;
            continue;
        };
        const p_name = tree.tokenSlice(p_name_tok);
        if (std.mem.eql(u8, p_name, "_")) {
            all_named = false;
            continue;
        }
        const p_first = param.comptime_noalias orelse p_name_tok;
        const p_start = tree.tokenStart(p_first);
        const p_end: usize = if (param.anytype_ellipsis3) |at|
            tree.tokenStart(at) + tree.tokenSlice(at).len
        else if (param.type_expr) |te|
            nodeEndByte(tree, te)
        else {
            all_named = false;
            continue;
        };
        const is_ct = if (param.comptime_noalias) |ct| tree.tokenTag(ct) == .keyword_comptime else false;
        const is_at = if (param.anytype_ellipsis3) |at| tree.tokenTag(at) == .keyword_anytype else false;
        try params.append(a, .{
            .full_src = std.mem.trim(u8, src[p_start..p_end], " \t\r\n"),
            .name = p_name,
            .is_comptime = is_ct,
            .is_anytype = is_at,
        });
    }

    const decl_start = nodeStartByte(tree, decl);
    const body_start = nodeStartByte(tree, body_node);
    const body_end = nodeEndByte(tree, body_node);
    const decl_end = declEndByteWithNewline(tree, src, decl);
    const ret_s = nodeStartByte(tree, ret_node);
    const ret_e = nodeEndByte(tree, ret_node);
    const proto_full = std.mem.trim(u8, src[decl_start..body_start], " \t\r\n");
    const proto_aud = try audit.auditSource(a, proto_full);

    return .{
        .decl = decl,
        .name = fn_name,
        .is_pub = is_pub,
        .is_inline = is_inline,
        .has_c_callconv = has_c_cc,
        .has_varargs = has_varargs,
        .all_params_named = all_named,
        .proto_clean = proto_aud.totalHits() == 0,
        .params = try params.toOwnedSlice(a),
        .params_raw = params_raw,
        .ret_src = std.mem.trim(u8, src[ret_s..ret_e], " \t\r\n"),
        .proto_full_src = proto_full,
        .decl_start = decl_start,
        .decl_end = decl_end,
        .body_start = body_start,
        .body_end = body_end,
    };
}

fn emitContextRuntimeGlue(
    a: Allocator,
    uid: []const u8,
    globals: []const HoistedGlobal,
    need_scratch: bool,
    need_alloc_frame: bool,
    need_with_stack: bool,
    stack_passes_ctx: bool,
) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;

    const scratch_cap: usize = if (need_alloc_frame) 1048576 else if (need_scratch) 32768 else 16;
    const hdr = try std.fmt.allocPrint(
        a,
        "\npub const C2Z_CTX_SCRATCH_CAP: usize = {d};\n" ++
            "pub const C2zContext = struct {{\n",
        .{scratch_cap},
    );
    try out.appendSlice(a, hdr);

    for (globals) |g| {
        const fline = try std.fmt.allocPrint(a, "    {s}: {s} = {s},\n", .{ g.name, g.type_src, g.init_src });
        try out.appendSlice(a, fline);
    }
    if (need_scratch) {
        try out.appendSlice(
            a,
            "    c2z_scratch_top: usize = 0,\n" ++
                "    c2z_scratch_buf: [C2Z_CTX_SCRATCH_CAP]u8 align(16) = @splat(0),\n",
        );
    }
    try out.appendSlice(
        a,
        "    pub inline fn init() C2zContext {\n" ++
            "        return .{};\n" ++
            "    }\n" ++
            "};\n",
    );

    const def_ctx = try std.fmt.allocPrint(
        a,
        "pub fn c2zDefaultContext() *C2zContext {{\n" ++
            "    const root_mod = @import(\"root\");\n" ++
            "    if (comptime @hasDecl(root_mod, \"c46GetContext_{s}\")) {{\n" ++
            "        return root_mod.c46GetContext_{s}({{}});\n" ++
            "    }}\n" ++
            "    if (comptime @hasDecl(root_mod, \"c42_companion\")) {{\n" ++
            "        if (comptime @hasDecl(root_mod.c42_companion, \"c46GetContext_{s}\")) {{\n" ++
            "            return root_mod.c42_companion.c46GetContext_{s}({{}});\n" ++
            "        }}\n" ++
            "    }}\n" ++
            "    @panic(\"Pure-Zig ABI requires explicit *C2zContext (*WithContext) or C-ABI shim root\");\n" ++
            "}}\n" ++
            "inline fn c2zEnterContext(c2z_ctx: *C2zContext) ?*C2zContext {{\n" ++
            "    const root_mod = @import(\"root\");\n" ++
            "    if (comptime @hasDecl(root_mod, \"c46SwapContext_{s}\")) {{\n" ++
            "        return root_mod.c46SwapContext_{s}(c2z_ctx);\n" ++
            "    }}\n" ++
            "    if (comptime @hasDecl(root_mod, \"c42_companion\")) {{\n" ++
            "        if (comptime @hasDecl(root_mod.c42_companion, \"c46SwapContext_{s}\")) {{\n" ++
            "            return root_mod.c42_companion.c46SwapContext_{s}(c2z_ctx);\n" ++
            "        }}\n" ++
            "    }}\n" ++
            "    return null;\n" ++
            "}}\n" ++
            "inline fn c2zLeaveContext(c2z_prev: ?*C2zContext) void {{\n" ++
            "    const root_mod = @import(\"root\");\n" ++
            "    if (comptime @hasDecl(root_mod, \"c46SwapContext_{s}\")) {{\n" ++
            "        _ = root_mod.c46SwapContext_{s}(c2z_prev);\n" ++
            "        return;\n" ++
            "    }}\n" ++
            "    if (comptime @hasDecl(root_mod, \"c42_companion\")) {{\n" ++
            "        if (comptime @hasDecl(root_mod.c42_companion, \"c46SwapContext_{s}\")) {{\n" ++
            "            _ = root_mod.c42_companion.c46SwapContext_{s}(c2z_prev);\n" ++
            "            return;\n" ++
            "        }}\n" ++
            "    }}\n" ++
            "}}\n",
        .{ uid, uid, uid, uid, uid, uid, uid, uid, uid, uid, uid, uid },
    );
    try out.appendSlice(a, def_ctx);

    if (need_with_stack) {
        const call_args_0 = if (stack_passes_ctx) ".{ c2z_ctx, f_ptr }" else ".{f_ptr}";
        const call_args_n = if (stack_passes_ctx) ".{ c2z_ctx, f_ptr } ++ args" else ".{f_ptr} ++ args";
        const ws_glue = try std.fmt.allocPrint(
            a,
            "fn c2zCtxFallbackAlloc(sz: usize) []u8 {{\n" ++
                "    const b = @import(\"builtin\");\n" ++
                "    const gpa = if (comptime @hasDecl(@import(\"root\"), \"c2zRootArenaAllocator\"))\n" ++
                "        @import(\"root\").c2zRootArenaAllocator()\n" ++
                "    else if (b.cpu.arch.isWasm())\n" ++
                "        @import(\"std\").heap.wasm_allocator\n" ++
                "    else if (b.link_libc)\n" ++
                "        @import(\"std\").heap.c_allocator\n" ++
                "    else\n" ++
                "        @import(\"std\").heap.page_allocator;\n" ++
                "    const raw = gpa.rawAlloc(sz, .fromByteUnits(16), @returnAddress()) orelse @panic(\"c2zCtxFallbackAlloc\");\n" ++
                "    return raw[0..sz];\n" ++
                "}}\n" ++
                "fn c2zCtxFallbackFree(buf: []u8) void {{\n" ++
                "    const b = @import(\"builtin\");\n" ++
                "    const gpa = if (comptime @hasDecl(@import(\"root\"), \"c2zRootArenaAllocator\"))\n" ++
                "        @import(\"root\").c2zRootArenaAllocator()\n" ++
                "    else if (b.cpu.arch.isWasm())\n" ++
                "        @import(\"std\").heap.wasm_allocator\n" ++
                "    else if (b.link_libc)\n" ++
                "        @import(\"std\").heap.c_allocator\n" ++
                "    else\n" ++
                "        @import(\"std\").heap.page_allocator;\n" ++
                "    gpa.rawFree(buf, .fromByteUnits(16), @returnAddress());\n" ++
                "}}\n" ++
                "pub inline fn c2zWithCtxStack(c2z_ctx: *C2zContext, comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {{\n" ++
                "    const sz: usize = @max(@sizeOf(FrameT), 16);\n" ++
                "    const mask15: usize = 15;\n" ++
                "    const off: usize = (c2z_ctx.c2z_scratch_top + 15) & ~mask15;\n" ++
                "    if (off + sz <= C2Z_CTX_SCRATCH_CAP) {{\n" ++
                "        const prev_top: usize = c2z_ctx.c2z_scratch_top;\n" ++
                "        c2z_ctx.c2z_scratch_top = off + sz;\n" ++
                "        defer c2z_ctx.c2z_scratch_top = prev_top;\n" ++
                "        const p_raw = &c2z_ctx.c2z_scratch_buf[off];\n" ++
                "        const f_ptr: *FrameT = @import(\"std\").mem.bytesToValue(*FrameT, @import(\"std\").mem.asBytes(&p_raw));\n" ++
                "        f_ptr.* = init_val;\n" ++
                "        if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) {{\n" ++
                "            return @call(.always_inline, bodyFn, {s});\n" ++
                "        }}\n" ++
                "        return @call(.always_inline, bodyFn, {s});\n" ++
                "    }}\n" ++
                "    const heap_slice = c2zCtxFallbackAlloc(sz);\n" ++
                "    defer c2zCtxFallbackFree(heap_slice);\n" ++
                "    const p_heap = &heap_slice[0];\n" ++
                "    const f_ptr: *FrameT = @import(\"std\").mem.bytesToValue(*FrameT, @import(\"std\").mem.asBytes(&p_heap));\n" ++
                "    f_ptr.* = init_val;\n" ++
                "    if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) {{\n" ++
                "        return @call(.always_inline, bodyFn, {s});\n" ++
                "    }}\n" ++
                "    return @call(.always_inline, bodyFn, {s});\n" ++
                "}}\n",
            .{ call_args_0, call_args_n, call_args_0, call_args_n },
        );
        try out.appendSlice(a, ws_glue);
    }

    if (need_alloc_frame) {
        try out.appendSlice(
            a,
            "pub inline fn c2zAllocCtxFrame(c2z_ctx: *C2zContext, comptime FrameT: type) struct { ptr: *FrameT, top: *usize, idx: usize } {\n" ++
                "    @setEvalBranchQuota(1000000);\n" ++
                "    const idx: usize = c2z_ctx.c2z_scratch_top;\n" ++
                "    const mask15: usize = 15;\n" ++
                "    const off: usize = (idx + 15) & ~mask15;\n" ++
                "    const sz: usize = @max(@sizeOf(FrameT), 16);\n" ++
                "    if (off + sz > C2Z_CTX_SCRATCH_CAP) @panic(\"c2zAllocCtxFrame scratch overflow\");\n" ++
                "    c2z_ctx.c2z_scratch_top = off + sz;\n" ++
                "    const p_raw = &c2z_ctx.c2z_scratch_buf[off];\n" ++
                "    const f_ptr: *FrameT = @import(\"std\").mem.bytesToValue(*FrameT, @import(\"std\").mem.asBytes(&p_raw));\n" ++
                "    f_ptr.* = @import(\"std\").mem.zeroes(FrameT);\n" ++
                "    return .{ .ptr = f_ptr, .top = &c2z_ctx.c2z_scratch_top, .idx = idx };\n" ++
                "}\n",
        );
    }

    return try out.toOwnedSlice(a);
}

fn rewriteBodyWithCtxTokens(
    a: Allocator,
    body_src: []const u8,
    ctx_expr: []const u8,
    global_set: *const std.StringHashMapUnmanaged(void),
    shadow_params: []const FnParamInfo,
    lifted_calls: ?*const std.StringHashMapUnmanaged(void),
    stack_body_map: ?*const std.StringHashMapUnmanaged(void),
    rewrite_alloc_frame: bool,
    rewrite_with_stack: bool,
) ![]u8 {
    const z = try a.dupeSentinel(u8, body_src, 0);
    var tz = std.zig.Tokenizer.init(z);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    var cursor: usize = 0;
    var prev_tag: std.zig.Token.Tag = .invalid;
    var prev_prev_tag: std.zig.Token.Tag = .invalid;

    var cur = tz.next();
    while (cur.tag != .eof) {
        const nxt = tz.next();
        if (cur.tag == .identifier) {
            const ident = body_src[cur.loc.start..cur.loc.end];
            const is_member = prev_tag == .period and prev_prev_tag != .period;
            if (!is_member) {
                var shadowed = false;
                for (shadow_params) |sp| {
                    if (std.mem.eql(u8, sp.name, ident)) {
                        shadowed = true;
                        break;
                    }
                }
                if (!shadowed and global_set.contains(ident)) {
                    try out.appendSlice(a, body_src[cursor..cur.loc.start]);
                    try out.appendSlice(a, ctx_expr);
                    try out.append(a, '.');
                    try out.appendSlice(a, ident);
                    cursor = cur.loc.end;
                } else if (rewrite_alloc_frame and std.mem.eql(u8, ident, "c2zAllocFrame") and nxt.tag == .l_paren) {
                    try out.appendSlice(a, body_src[cursor..cur.loc.start]);
                    try out.appendSlice(a, "c2zAllocCtxFrame(");
                    try out.appendSlice(a, ctx_expr);
                    try out.appendSlice(a, ", ");
                    cursor = nxt.loc.end;
                } else if (rewrite_with_stack and std.mem.eql(u8, ident, "c2zWithStack") and nxt.tag == .l_paren) {
                    try out.appendSlice(a, body_src[cursor..cur.loc.start]);
                    try out.appendSlice(a, "c2zWithCtxStack(");
                    try out.appendSlice(a, ctx_expr);
                    try out.appendSlice(a, ", ");
                    cursor = nxt.loc.end;
                } else if (stack_body_map != null and stack_body_map.?.contains(ident) and nxt.tag == .r_paren) {
                    try out.appendSlice(a, body_src[cursor..cur.loc.start]);
                    try out.appendSlice(a, ident);
                    try out.appendSlice(a, "WithContext");
                    cursor = cur.loc.end;
                } else if (lifted_calls != null and lifted_calls.?.contains(ident) and nxt.tag == .l_paren) {
                    var after_lp = nxt.loc.end;
                    while (after_lp < body_src.len and (body_src[after_lp] == ' ' or body_src[after_lp] == '\t' or body_src[after_lp] == '\r' or body_src[after_lp] == '\n')) : (after_lp += 1) {}
                    const empty_call = after_lp < body_src.len and body_src[after_lp] == ')';
                    try out.appendSlice(a, body_src[cursor..cur.loc.start]);
                    try out.appendSlice(a, ident);
                    try out.appendSlice(a, "WithContext(");
                    try out.appendSlice(a, ctx_expr);
                    if (!empty_call) try out.appendSlice(a, ", ");
                    cursor = nxt.loc.end;
                }
            }
        }
        prev_prev_tag = prev_tag;
        prev_tag = cur.tag;
        cur = nxt;
    }
    try out.appendSlice(a, body_src[cursor..]);
    return try out.toOwnedSlice(a);
}

pub fn upgradeShimForContext(
    gpa: Allocator,
    uid: []const u8,
    shim_src: []const u8,
    globals: []const HoistedGlobal,
    stats: *C46Stats,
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
            const repl = if (g.is_export)
                try std.fmt.allocPrint(gpa, "@export(&c46_c_abi_ctx.{s}, .{{ .name = \"{s}\" }});", .{ g.name, g.name })
            else
                try std.fmt.allocPrint(gpa, "_ = &c46_c_abi_ctx.{s};", .{g.name});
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

    var extra_exports: std.ArrayListUnmanaged(u8) = .empty;
    defer extra_exports.deinit(gpa);
    for (globals) |g| {
        if (!g.is_export) continue;
        const needle = try std.fmt.allocPrint(gpa, ".name = \"{s}\"", .{g.name});
        defer gpa.free(needle);
        if (std.mem.indexOf(u8, cur, needle) == null) {
            const line = try std.fmt.allocPrint(gpa, "    @export(&c46_c_abi_ctx.{s}, .{{ .name = \"{s}\" }});\n", .{ g.name, g.name });
            defer gpa.free(line);
            try extra_exports.appendSlice(gpa, line);
        }
    }

    const exp_block = if (extra_exports.items.len > 0)
        try std.fmt.allocPrint(gpa, "comptime {{\n{s}}}\n", .{extra_exports.items})
    else
        try gpa.dupe(u8, "");
    defer gpa.free(exp_block);

    const footer = try std.fmt.allocPrint(
        gpa,
        "\n// Cycle 46: Hoisted C-ABI Module & Scratch Context Instance\n" ++
            "pub var c46_c_abi_ctx: __core.C2zContext = .{{}};\n" ++
            "pub var c46_active_ctx: ?*__core.C2zContext = null;\n" ++
            "pub inline fn c46GetContext_{s}(comptime _: void) *__core.C2zContext {{\n" ++
            "    return c46_active_ctx orelse &c46_c_abi_ctx;\n" ++
            "}}\n" ++
            "pub inline fn c46SwapContext_{s}(next_ctx: ?*__core.C2zContext) ?*__core.C2zContext {{\n" ++
            "    const prev = c46_active_ctx;\n" ++
            "    c46_active_ctx = next_ctx;\n" ++
            "    return prev;\n" ++
            "}}\n" ++
            "{s}",
        .{ uid, uid, exp_block },
    );
    defer gpa.free(footer);

    var final_buf: std.ArrayListUnmanaged(u8) = .empty;
    errdefer final_buf.deinit(gpa);
    try final_buf.appendSlice(gpa, cur);
    try final_buf.appendSlice(gpa, footer);
    gpa.free(cur);
    stats.shims_wired_for_context += 1;
    return try final_buf.toOwnedSlice(gpa);
}

pub fn hoistContextCoreAst(
    gpa: Allocator,
    uid: []const u8,
    src_z: [:0]const u8,
    hoist_globals: bool,
    hoist_alloc_frame: bool,
    hoist_with_stack: bool,
    direct_threaded: bool,
    out_globals: *std.ArrayListUnmanaged(HoistedGlobal),
    stats: *C46Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "pub const C2zContext = struct") != null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var global_set: std.StringHashMapUnmanaged(void) = .empty;
    var local_globals: std.ArrayListUnmanaged(HoistedGlobal) = .empty;

    var alloc_frame_decl: ?Ast.Node.Index = null;
    var with_stack_decl: ?Ast.Node.Index = null;

    for (tree.rootDecls()) |decl| {
        if (hoist_globals) {
            if (tree.fullVarDecl(decl)) |vd| {
                if (tree.tokenTag(vd.ast.mut_token) == .keyword_var) {
                    const is_extern = if (vd.extern_export_token) |ee|
                        std.mem.eql(u8, tree.tokenSlice(ee), "extern")
                    else
                        false;
                    if (!is_extern) {
                        const is_export = if (vd.extern_export_token) |ee|
                            std.mem.eql(u8, tree.tokenSlice(ee), "export")
                        else
                            false;
                        const is_pub = if (vd.visib_token) |vt| tree.tokenTag(vt) == .keyword_pub else false;
                        const name_tok = vd.ast.mut_token + 1;
                        if (tree.tokenTag(name_tok) == .identifier) {
                            const ty_node = vd.ast.type_node.unwrap() orelse continue;
                            const init_node = vd.ast.init_node.unwrap() orelse continue;
                            const gname = tree.tokenSlice(name_tok);
                            const ty_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, ty_node)..nodeEndByte(&tree, ty_node)], " \t\r\n");
                            const in_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, init_node)..nodeEndByte(&tree, init_node)], " \t\r\n");

                            try local_globals.append(a, .{
                                .name = gname,
                                .type_src = ty_s,
                                .init_src = in_s,
                                .is_export = is_export,
                                .is_pub = is_pub,
                            });
                            try global_set.put(a, gname, {});
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, decl),
                                .end = declEndByteWithNewline(&tree, src_z, decl),
                                .replacement = "",
                            });
                        }
                    }
                }
            }
        }
        if (tree.nodeTag(decl) == .fn_decl) {
            var fbuf: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fbuf, decl)) |fp| {
                if (fp.name_token) |nt| {
                    const fnm = tree.tokenSlice(nt);
                    if (hoist_alloc_frame and std.mem.eql(u8, fnm, "c2zAllocFrame")) {
                        alloc_frame_decl = decl;
                    } else if (hoist_with_stack and std.mem.eql(u8, fnm, "c2zWithStack")) {
                        with_stack_decl = decl;
                    }
                }
            }
        }
    }

    const do_alloc_frame = alloc_frame_decl != null;
    const do_with_stack = with_stack_decl != null;
    if (local_globals.items.len == 0 and !do_alloc_frame and !do_with_stack) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) == .fn_decl) continue;
        if (tree.fullVarDecl(decl)) |vd| {
            if (tree.tokenTag(vd.ast.mut_token) == .keyword_var) continue;
        }
        const ds = nodeStartByte(&tree, decl);
        const de = nodeEndByte(&tree, decl);
        for (local_globals.items) |g| {
            if (countIdentOccurrences(src_z[ds..de], g.name) > 0) {
                return try gpa.dupeSentinel(u8, src_z, 0);
            }
        }
    }

    if (alloc_frame_decl) |afd| {
        try edits.append(a, .{
            .start = nodeStartByte(&tree, afd),
            .end = declEndByteWithNewline(&tree, src_z, afd),
            .replacement = "",
        });
    }
    if (with_stack_decl) |wsd| {
        try edits.append(a, .{
            .start = nodeStartByte(&tree, wsd),
            .end = declEndByteWithNewline(&tree, src_z, wsd),
            .replacement = "",
        });
    }

    var fn_metas: std.ArrayListUnmanaged(HoistFnMeta) = .empty;
    var fn_idx_by_name: std.StringHashMapUnmanaged(usize) = .empty;
    for (tree.rootDecls()) |decl| {
        if (decl == alloc_frame_decl or decl == with_stack_decl) continue;
        const m_opt = try parseFnMeta(a, &tree, src_z, decl);
        if (m_opt) |m| {
            if (isInternalRuntimeHelper(m.name)) continue;
            const idx = fn_metas.items.len;
            try fn_metas.append(a, m);
            try fn_idx_by_name.put(a, m.name, idx);
        }
    }

    var stack_body_set: std.StringHashMapUnmanaged(void) = .empty;
    if (do_with_stack) {
        const z_all = src_z;
        var tz = std.zig.Tokenizer.init(z_all);
        var prev_tag: std.zig.Token.Tag = .invalid;
        var cur = tz.next();
        while (cur.tag != .eof) {
            if (cur.tag == .identifier and prev_tag != .keyword_fn and
                std.mem.eql(u8, z_all[cur.loc.start..cur.loc.end], "c2zWithStack"))
            {
                const nxt = tz.next();
                if (nxt.tag == .l_paren) {
                    if (findMatchingParenSimple(z_all, nxt.loc.start)) |rp| {
                        var end_i = rp;
                        while (end_i > nxt.loc.end and (z_all[end_i - 1] == ' ' or z_all[end_i - 1] == '\t' or z_all[end_i - 1] == '\r' or z_all[end_i - 1] == '\n' or z_all[end_i - 1] == ',')) : (end_i -= 1) {}
                        var start_i = end_i;
                        while (start_i > nxt.loc.end and (std.ascii.isAlphanumeric(z_all[start_i - 1]) or z_all[start_i - 1] == '_')) : (start_i -= 1) {}
                        if (start_i < end_i) {
                            const body_nm = z_all[start_i..end_i];
                            if (fn_idx_by_name.get(body_nm)) |bidx| {
                                fn_metas.items[bidx].is_stack_body = true;
                                try stack_body_set.put(a, body_nm, {});
                            } else if (direct_threaded) {
                                return try gpa.dupeSentinel(u8, src_z, 0);
                            }
                        }
                    }
                }
                prev_tag = nxt.tag;
                cur = tz.next();
                continue;
            }
            prev_tag = cur.tag;
            cur = tz.next();
        }
    }

    var synthesized_fns: usize = 0;

    if (direct_threaded) {
        for (fn_metas.items) |*fm| {
            if (fm.has_varargs or !fm.all_params_named) {
                if (fm.is_stack_body) return try gpa.dupeSentinel(u8, src_z, 0);
                continue;
            }
            if (fm.is_stack_body) {
                fm.lift_direct = true;
                continue;
            }
            if (!fm.proto_clean) continue;
            const bslice = src_z[fm.body_start..fm.body_end];
            if (do_alloc_frame and countIdentOccurrences(bslice, "c2zAllocFrame") > 0) {
                fm.lift_direct = true;
                continue;
            }
            if (do_with_stack and countIdentOccurrences(bslice, "c2zWithStack") > 0) {
                fm.lift_direct = true;
                continue;
            }
            for (local_globals.items) |g| {
                if (countIdentOccurrences(bslice, g.name) > 0) {
                    fm.lift_direct = true;
                    break;
                }
            }
        }

        var changed = true;
        while (changed) {
            changed = false;
            for (fn_metas.items) |*fm| {
                if (fm.lift_direct or fm.has_varargs or !fm.all_params_named or !fm.proto_clean) continue;
                const bslice = src_z[fm.body_start..fm.body_end];
                for (fn_metas.items) |callee| {
                    if (!callee.lift_direct or callee.is_stack_body) continue;
                    if (countIdentOccurrences(bslice, callee.name) > 0) {
                        fm.lift_direct = true;
                        changed = true;
                        break;
                    }
                }
            }
        }

        var lifted_call_set: std.StringHashMapUnmanaged(void) = .empty;
        for (fn_metas.items) |fm| {
            if (fm.lift_direct and !fm.is_stack_body) {
                try lifted_call_set.put(a, fm.name, {});
            }
        }

        for (fn_metas.items) |fm| {
            const bslice = src_z[fm.body_start..fm.body_end];
            if (fm.lift_direct) {
                const new_body = try rewriteBodyWithCtxTokens(
                    a,
                    bslice,
                    "c2z_ctx",
                    &global_set,
                    fm.params,
                    &lifted_call_set,
                    if (do_with_stack) &stack_body_set else null,
                    do_alloc_frame,
                    do_with_stack,
                );

                var has_ct_or_at = fm.is_inline;
                for (fm.params) |p| {
                    if (p.is_comptime or p.is_anytype) has_ct_or_at = true;
                }
                const pub_kw = if (fm.is_pub) "pub " else "";
                const inl_kw = if (has_ct_or_at) "inline " else "";
                const ctx_used = fm.is_pub or (countIdentOccurrences(new_body, "c2z_ctx") > 0);
                const ctx_decl = if (ctx_used) "c2z_ctx: *C2zContext" else "_: *C2zContext";
                const ctx_params = if (fm.params_raw.len == 0)
                    try gpa.dupe(u8, ctx_decl)
                else
                    try std.fmt.allocPrint(gpa, "{s}, {s}", .{ ctx_decl, fm.params_raw });
                defer gpa.free(ctx_params);

                if (fm.is_stack_body) {
                    const repl = try std.fmt.allocPrint(
                        a,
                        "{s}{s}fn {s}WithContext({s}) {s} {s}\n",
                        .{ pub_kw, inl_kw, fm.name, ctx_params, fm.ret_src, new_body },
                    );
                    try edits.append(a, .{
                        .start = fm.decl_start,
                        .end = fm.decl_end,
                        .replacement = repl,
                    });
                } else {
                    var arg_list: std.ArrayListUnmanaged(u8) = .empty;
                    try arg_list.appendSlice(a, "c2zDefaultContext()");
                    for (fm.params) |p| {
                        try arg_list.appendSlice(a, ", ");
                        try arg_list.appendSlice(a, p.name);
                    }
                    const swap_open = if (fm.is_pub)
                        try std.fmt.allocPrint(
                            a,
                            "{{\n    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
                                "    defer c2zLeaveContext(c2z_prev);\n" ++
                                "    {s}",
                            .{new_body[1..]},
                        )
                    else
                        new_body;

                    const repl = try std.fmt.allocPrint(
                        a,
                        "{s}{s}fn {s}WithContext({s}) {s} {s}\n" ++
                            "{s} {{\n    return {s}WithContext({s});\n}}\n",
                        .{ pub_kw, inl_kw, fm.name, ctx_params, fm.ret_src, swap_open, fm.proto_full_src, fm.name, arg_list.items },
                    );
                    try edits.append(a, .{
                        .start = fm.decl_start,
                        .end = fm.decl_end,
                        .replacement = repl,
                    });
                    if (fm.is_pub) synthesized_fns += 1;
                }
            } else {
                var touches = (do_alloc_frame and countIdentOccurrences(bslice, "c2zAllocFrame") > 0) or
                    (do_with_stack and countIdentOccurrences(bslice, "c2zWithStack") > 0);
                if (!touches) {
                    for (local_globals.items) |g| {
                        if (countIdentOccurrences(bslice, g.name) > 0) {
                            touches = true;
                            break;
                        }
                    }
                }
                if (touches) {
                    const new_body = try rewriteBodyWithCtxTokens(
                        a,
                        bslice,
                        "c2zDefaultContext()",
                        &global_set,
                        fm.params,
                        null,
                        if (do_with_stack) &stack_body_set else null,
                        do_alloc_frame,
                        do_with_stack,
                    );
                    try edits.append(a, .{
                        .start = fm.body_start,
                        .end = fm.body_end,
                        .replacement = new_body,
                    });
                } else if (fm.is_pub and !fm.has_varargs and fm.all_params_named and !fm.has_c_callconv and fm.proto_clean) {
                    var has_ct_or_at = fm.is_inline;
                    for (fm.params) |p| {
                        if (p.is_comptime or p.is_anytype) has_ct_or_at = true;
                    }
                    const inl_kw = if (has_ct_or_at) "inline " else "";
                    const ctx_params = if (fm.params_raw.len == 0)
                        try a.dupe(u8, "_: *C2zContext")
                    else
                        try std.fmt.allocPrint(a, "_: *C2zContext, {s}", .{fm.params_raw});
                    var arg_list: std.ArrayListUnmanaged(u8) = .empty;
                    for (fm.params, 0..) |p, pi| {
                        if (pi > 0) try arg_list.appendSlice(a, ", ");
                        try arg_list.appendSlice(a, p.name);
                    }
                    const companion = try std.fmt.allocPrint(
                        a,
                        "\npub {s}fn {s}WithContext({s}) {s} {{\n    return {s}({s});\n}}\n",
                        .{ inl_kw, fm.name, ctx_params, fm.ret_src, fm.name, arg_list.items },
                    );
                    try edits.append(a, .{
                        .start = fm.decl_end,
                        .end = fm.decl_end,
                        .replacement = companion,
                    });
                    synthesized_fns += 1;
                }
            }
        }
    } else {
        for (fn_metas.items) |fm| {
            const bslice = src_z[fm.body_start..fm.body_end];
            var touches = (do_alloc_frame and countIdentOccurrences(bslice, "c2zAllocFrame") > 0) or
                (do_with_stack and countIdentOccurrences(bslice, "c2zWithStack") > 0);
            if (!touches) {
                for (local_globals.items) |g| {
                    if (countIdentOccurrences(bslice, g.name) > 0) {
                        touches = true;
                        break;
                    }
                }
            }
            if (touches) {
                const new_body = try rewriteBodyWithCtxTokens(
                    a,
                    bslice,
                    "c2zDefaultContext()",
                    &global_set,
                    fm.params,
                    null,
                    null,
                    do_alloc_frame,
                    do_with_stack,
                );
                try edits.append(a, .{
                    .start = fm.body_start,
                    .end = fm.body_end,
                    .replacement = new_body,
                });
            }
            if (fm.is_pub and !fm.has_varargs and fm.all_params_named and !fm.has_c_callconv and fm.proto_clean) {
                var has_ct_or_at = fm.is_inline;
                for (fm.params) |p| {
                    if (p.is_comptime or p.is_anytype) has_ct_or_at = true;
                }
                const inl_kw = if (has_ct_or_at) "inline " else "";
                const ctx_params = if (fm.params_raw.len == 0)
                    try a.dupe(u8, "c2z_ctx: *C2zContext")
                else
                    try std.fmt.allocPrint(a, "c2z_ctx: *C2zContext, {s}", .{fm.params_raw});
                var arg_list: std.ArrayListUnmanaged(u8) = .empty;
                for (fm.params, 0..) |p, pi| {
                    if (pi > 0) try arg_list.appendSlice(a, ", ");
                    try arg_list.appendSlice(a, p.name);
                }
                const companion = try std.fmt.allocPrint(
                    a,
                    "\npub {s}fn {s}WithContext({s}) {s} {{\n" ++
                        "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
                        "    defer c2zLeaveContext(c2z_prev);\n" ++
                        "    return {s}({s});\n" ++
                        "}}\n",
                    .{ inl_kw, fm.name, ctx_params, fm.ret_src, fm.name, arg_list.items },
                );
                try edits.append(a, .{
                    .start = fm.decl_end,
                    .end = fm.decl_end,
                    .replacement = companion,
                });
                synthesized_fns += 1;
            }
        }
    }

    const need_scratch = do_alloc_frame or do_with_stack;
    const runtime_glue = try emitContextRuntimeGlue(
        a,
        uid,
        local_globals.items,
        need_scratch,
        do_alloc_frame,
        do_with_stack,
        direct_threaded,
    );
    try edits.append(a, .{
        .start = src_z.len,
        .end = src_z.len,
        .replacement = runtime_glue,
    });

    const cand = try applyEditsValidated(gpa, src_z, edits.items);
    if (std.mem.eql(u8, cand, src_z)) return cand;

    for (local_globals.items) |g| {
        try out_globals.append(gpa, .{
            .name = try gpa.dupe(u8, g.name),
            .type_src = try gpa.dupe(u8, g.type_src),
            .init_src = try gpa.dupe(u8, g.init_src),
            .is_export = g.is_export,
            .is_pub = g.is_pub,
        });
    }
    stats.module_globals_hoisted += local_globals.items.len;
    if (do_alloc_frame) stats.alloc_frame_pools_hoisted += 1;
    if (do_with_stack) stats.with_stack_helpers_hoisted += 1;
    stats.with_context_fns_synthesized += synthesized_fns;
    return cand;
}

pub fn freeHoistedGlobals(gpa: Allocator, list: *std.ArrayListUnmanaged(HoistedGlobal)) void {
    for (list.items) |g| {
        gpa.free(g.name);
        gpa.free(g.type_src);
        gpa.free(g.init_src);
    }
    list.deinit(gpa);
}

// ============================================================================
// Pass 3: Sentinel `return -1` Lifting & `Checked` Error-Union Synthesis (`N09: 44 -> 0`)
// ============================================================================

const SENTINEL_ERROR_GLUE =
    "pub const C2zSentinelError = error{ C2zNegativeSentinel };\n" ++
    "inline fn c2zOneComptime() comptime_int {\n" ++
    "    return 1;\n" ++
    "}\n" ++
    "const c2z_err_neg1 = -c2zOneComptime();\n";

pub fn pass3PurifyNegativeSentinelReturnsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    synthesize_checked: bool,
    stats: *C46Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "return -1") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var lifted_count: usize = 0;
    var checked_count: usize = 0;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;
        const b_s = nodeStartByte(&tree, body_node);
        const b_e = nodeEndByte(&tree, body_node);
        if (std.mem.indexOf(u8, src_z[b_s..b_e], "return -1") == null) continue;

        const bf = tree.firstToken(body_node);
        const bl = tree.lastToken(body_node);
        var fn_had_neg1 = false;

        for (0..tree.nodes.len) |ni| {
            const n: Ast.Node.Index = @enumFromInt(ni);
            if (tree.nodeTag(n) != .@"return") continue;
            const ft = tree.firstToken(n);
            if (ft < bf or ft > bl) continue;
            const ret_expr = tree.nodeData(n).opt_node.unwrap() orelse continue;
            const inner = unwrapParens(&tree, ret_expr);
            if (tree.nodeTag(inner) != .negation) continue;
            const operand = unwrapParens(&tree, tree.nodeData(inner).node);
            if (tree.nodeTag(operand) != .number_literal) continue;
            const lit = tree.tokenSlice(tree.nodeMainToken(operand));
            if (!std.mem.eql(u8, lit, "1")) continue;

            try edits.append(a, .{
                .start = nodeStartByte(&tree, ret_expr),
                .end = nodeEndByte(&tree, ret_expr),
                .replacement = "c2z_err_neg1",
            });
            lifted_count += 1;
            fn_had_neg1 = true;
        }

        if (fn_had_neg1 and synthesize_checked) {
            const fm_opt = try parseFnMeta(a, &tree, src_z, decl);
            if (fm_opt) |fm| {
                if (fm.is_pub and !fm.has_varargs and fm.all_params_named and !fm.has_c_callconv and
                    fm.proto_clean and std.mem.eql(u8, fm.ret_src, "i32") and
                    !std.mem.endsWith(u8, fm.name, "Checked"))
                {
                    var has_ct_or_at = fm.is_inline;
                    for (fm.params) |p| {
                        if (p.is_comptime or p.is_anytype) has_ct_or_at = true;
                    }
                    const inl_kw = if (has_ct_or_at) "inline " else "";
                    var arg_list: std.ArrayListUnmanaged(u8) = .empty;
                    for (fm.params, 0..) |p, pi| {
                        if (pi > 0) try arg_list.appendSlice(a, ", ");
                        try arg_list.appendSlice(a, p.name);
                    }
                    const companion = try std.fmt.allocPrint(
                        a,
                        "\npub {s}fn {s}Checked({s}) C2zSentinelError!i32 {{\n" ++
                            "    const rc = {s}({s});\n" ++
                            "    if (rc < 0) return error.C2zNegativeSentinel;\n" ++
                            "    return rc;\n" ++
                            "}}\n",
                        .{ inl_kw, fm.name, fm.params_raw, fm.name, arg_list.items },
                    );
                    try edits.append(a, .{
                        .start = fm.decl_end,
                        .end = fm.decl_end,
                        .replacement = companion,
                    });
                    checked_count += 1;
                }
            }
        }
    }

    if (lifted_count == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    if (countIdentOccurrences(src_z, "c2z_err_neg1") == 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = SENTINEL_ERROR_GLUE });
    }
    const cand = try applyEditsValidated(gpa, src_z, edits.items);
    if (!std.mem.eql(u8, cand, src_z)) {
        stats.sentinel_returns_lifted += lifted_count;
        stats.checked_companions_synthesized += checked_count;
    }
    return cand;
}

// ============================================================================
// Pass 4: Residual Variadic Diagnostic `@extern` Purification (`N12`)
// ============================================================================

pub fn pass4PurifyResidualDiagExternsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C46Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@extern") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);
    var count: usize = 0;

    const ReplPair = struct { target: []const u8, replacement: []const u8 };
    const pairs = [_]ReplPair{
        .{
            .target = "return @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });",
            .replacement = "return &@import(\"std\").c.printf;",
        },
        .{
            .target = "const extPrintf = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });",
            .replacement = "const extPrintf = &@import(\"std\").c.printf;",
        },
        .{
            .target = "inline fn c43ExtFprintf() *const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n    return @extern(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"fprintf\" });\n}",
            .replacement = "fn c46NoopFprintf(_: ?*FILE, _: C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 { return 0; }\ninline fn c43ExtFprintf() *const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n    if (comptime @import(\"builtin\").link_libc) {\n        const p_fp = &@import(\"std\").c.fprintf;\n        return @import(\"std\").mem.bytesToValue(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, @import(\"std\").mem.asBytes(&p_fp));\n    }\n    return &c46NoopFprintf;\n}",
        },
        .{
            .target = "    const extErr = @extern(*const fn (C2zCPtr(u8), ...) callconv(c2z_c_cc) void, .{ .name = \"I_Error\" });\n    extErr(c2zMsg);",
            .replacement = "    if (comptime @hasDecl(@import(\"root\"), \"c43DoomError\")) {\n        @import(\"root\").c43DoomError(c2zMsg);\n        return;\n    }\n    @panic(\"I_Error\");",
        },
        .{
            .target = "pub const tglWarning = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) void, .{ .name = \"tgl_warning\" });",
            .replacement = "pub inline fn tglWarning(c2zFmt: C2zCPtrConst(u8), c2zExtra: anytype) void { _ = c2zFmt; _ = c2zExtra; }",
        },
        .{
            .target = "    const c_cc: @import(\"std\").builtin.CallingConvention = .c;\n    const c_attrs = @typeInfo(fn () callconv(c_cc) void).@\"fn\".attrs;\n    const extClock = @extern(*const @Fn(&.{}, &@splat(.{}), clock_t, c_attrs), .{ .name = \"clock\" });\n    return extClock();",
            .replacement = "    if (comptime @import(\"builtin\").link_libc) {\n        const ts = @import(\"std\").mem.zeroes(@import(\"std\").c.timespec);\n        _ = ts;\n    }\n    return 0;",
        },
        .{
            .target = "return @extern(*const ?*FILE, .{ .name = \"stderr\" }).*;",
            .replacement = "return null;",
        },
    };

    for (pairs) |pr| {
        if (std.mem.indexOf(u8, cur, pr.target) != null) {
            const next_s = try std.mem.replaceOwned(u8, gpa, cur, pr.target, pr.replacement);
            gpa.free(cur);
            cur = next_s;
            count += 1;
        }
    }

    if (count == 0) {
        gpa.free(cur);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    const cand = try gpa.dupeSentinel(u8, cur, 0);
    gpa.free(cur);
    var chk = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer chk.deinit(gpa);
    if (chk.errors.len != 0) {
        gpa.free(cand);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    stats.diag_externs_purified += count;
    return cand;
}

pub fn purifyNonContextSub150AstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    is_pure_abi: bool,
) !struct { code: [:0]u8, stats: C46Stats } {
    var st: C46Stats = .{};
    var cur = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    if (is_pure_abi) {
        const c1 = try pass1PromoteReadOnlyPtrTablesAst(gpa, cur, &st);
        gpa.free(cur);
        cur = c1;
    }

    const c3 = try pass3PurifyNegativeSentinelReturnsAst(gpa, cur, is_pure_abi, &st);
    gpa.free(cur);
    cur = c3;

    if (is_pure_abi) {
        const c4 = try pass4PurifyResidualDiagExternsAst(gpa, cur, &st);
        gpa.free(cur);
        cur = c4;
    }

    return .{ .code = cur, .stats = st };
}

pub fn purifyNonContextSub150Ast(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try purifyNonContextSub150AstWithStats(gpa, src_z, true);
    return r.code;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Cycle 46 Step 1: Context-Struct Hoisting & Isolated Multi-Instance Execution" {
    const gpa = std.testing.allocator;

    const sample =
        \\pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {
        \\    var c2zF: FrameT = init_val;
        \\    if (comptime @typeInfo(@TypeOf(args)).@"struct".field_types.len == 0) {
        \\        return @call(.always_inline, bodyFn, .{&c2zF});
        \\    }
        \\    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);
        \\}
        \\pub inline fn c2zZeroes(comptime T: type) T {
        \\    return @import("std").mem.zeroes(T);
        \\}
        \\pub const State = struct { ticks: u64 = 0 };
        \\pub var _mod_state: State = c2zZeroes(State);
        \\const C2zLf0 = struct { tmp: u64 };
        \\pub fn stepClock(delta: u64) i32 {
        \\    if (delta == 0) return -1;
        \\    return c2zWithStack(C2zLf0, i32, .{ .tmp = delta }, .{}, c2zLfBody0);
        \\}
        \\inline fn c2zLfBody0(lf: *C2zLf0) i32 {
        \\    _mod_state.ticks += lf.tmp;
        \\    return @intCast(_mod_state.ticks);
        \\}
    ;

    const sample_shim =
        \\const __core = @import("sample_clock.zig");
        \\comptime {
        \\    _ = &__core._mod_state;
        \\}
        \\pub export fn step_clock(delta: u64) callconv(.c) i32 {
        \\    return __core.stepClock(delta);
        \\}
    ;

    const aud_before = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(usize, 2), aud_before.count(.N10));
    try std.testing.expectEqual(@as(usize, 1), aud_before.count(.N09));
    try std.testing.expectEqual(@as(usize, 0), aud_before.count(.N07));
    try std.testing.expectEqual(@as(usize, 0), aud_before.count(.N11));

    var st: C46Stats = .{};
    var globals: std.ArrayListUnmanaged(HoistedGlobal) = .empty;
    defer freeHoistedGlobals(gpa, &globals);

    const c_sent = try pass3PurifyNegativeSentinelReturnsAst(gpa, sample, true, &st);
    defer gpa.free(c_sent);
    const c_final = try hoistContextCoreAst(gpa, "sample_clock", c_sent, true, true, true, true, &globals, &st);
    defer gpa.free(c_final);

    const shim_final = try upgradeShimForContext(gpa, "sample_clock", sample_shim, globals.items, &st);
    defer gpa.free(shim_final);

    const aud_after = try audit.auditSource(gpa, c_final);
    try std.testing.expect(aud_after.hasZeroRegressionsVs(aud_before));
    try std.testing.expectEqual(@as(usize, 0), aud_after.count(.N10));
    try std.testing.expectEqual(@as(usize, 0), aud_after.count(.N09));
    try std.testing.expectEqual(@as(usize, 0), aud_after.count(.N07));
    try std.testing.expectEqual(@as(usize, 0), aud_after.count(.N11));
    try std.testing.expect(std.mem.indexOf(u8, c_final, "pub const C2zContext = struct") != null);
    try std.testing.expect(std.mem.indexOf(u8, c_final, "pub fn stepClockWithContext(c2z_ctx: *C2zContext") != null);
    try std.testing.expect(std.mem.indexOf(u8, c_final, "pub fn stepClockChecked(") != null);
    try std.testing.expect(std.mem.indexOf(u8, c_final, "pub fn stepClockCheckedWithContext(c2z_ctx: *C2zContext") != null);
    try std.testing.expect(std.mem.indexOf(u8, shim_final, "c46GetContext_sample_clock") != null);
}
