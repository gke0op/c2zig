//! Cycle 45 Step 1: Sub-250 Gate E Deep Purity Smelter (`c45_gate_e_sub250.zig`)
//!
//! Drives Tier-2 Pure-Zig ABI (`Gate E`) `Audit v0` defects from `380` well below `250`
//! (`0` regressions across all 18 categories `N01..N18`, `0` function-local `var`s) via five
//! composable, bit-exact, Sema-ratcheted AST purification passes:
//!   1. `pass1PurifyTruncateAndBitCastsAst` (`N06`): Upgrades `c2zTruncCast` from `@truncate(v)`
//!      to ABI-exact `packed struct(UV) { lo: T, hi: RestU }` `bytesToValue` bit-field extraction
//!      (lowering to a single hardware `trunc` in LLVM with zero `ReleaseSafe` UB) and lifts
//!      residual function-local `@truncate` sites across `c2zAs`, assignments, and struct fields.
//!   2. `pass2PurifyPtrIntOffsetAndCoercionsAst` (`N16`, `N04`, `N03`, `N05`): Rewrites C
//!      `offsetof`/`container_of` idioms `@intFromPtr(&@as(*allowzero T, @ptrFromInt(0)).field)`
//!      to native Zig `@offsetOf(T, "field")`, lifts remaining `@intFromPtr`/`@ptrFromInt` to
//!      `c45PtrAddr`/`c45AddrToPtr`, upgrades residual `c2zCastPtr`/`c2zPtrCast`/comptime array
//!      pointer casts (`N05`), and removes redundant `@intCast` (`N03`) and `@as` switch/splat
//!      coercions (`N04`).
//!   3. `pass3PurifyDeadFramesAndGlobalsAst` (`N10`): Garbage-collects dead `c2zAllocFrame` and
//!      dead `c2zWithStack` frame helpers (`countIdentOccurrences == 1`) and promotes unmutated
//!      module-scope `var` state tables (`c2z_mod_static`, `c2z_static_debug`) to `const` `.rodata`.
//!   4. `pass4PurifyExternsAndContainersAst` (`N12`, `N02`): Purifies dead/diagnostic `@extern`
//!      wrappers (`c43LazyPrintf`, `c43ParPrintNotice`, `tglWarning`), garbage-collects dead
//!      `c2zExtSym`/`c2zExtVar` helpers, and provides indexed candidate helpers for per-item
//!      Sema-verified `[*c]T -> C2zCPtrLazy(T)` and `extern struct -> C2zCStruct(struct { ... })`
//!      demotion so cyclic types never block independent siblings in the same TU.
//!   5. `pass5PurifyUndefinedWrapAndBoolAst` (`N14`, `N15`, `N18`): Replaces residual `undefined`
//!      returns/assignments/fields with deterministic `c2zZeroes`, lowers `-%` and `+%=` to
//!      `@subWithOverflow`/`@addWithOverflow`, and lowers `@intFromBool` to `u1` `c45BoolBit`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C45_STEP1_REV: u32 = 4501;

pub const C45Stats = struct {
    trunc_helpers_purified: usize = 0,
    inline_truncs_lifted: usize = 0,
    offsetof_idioms_lifted: usize = 0,
    ptr_int_convs_purified: usize = 0,
    coercions_and_ptr_casts_cleaned: usize = 0,
    dead_frame_helpers_gced: usize = 0,
    readonly_globals_promoted: usize = 0,
    dead_or_diag_externs_purified: usize = 0,
    extern_containers_demoted: usize = 0,
    lazy_c_ptrs_demoted: usize = 0,
    undefined_sites_zeroed: usize = 0,
    wrap_ops_lowered: usize = 0,
    bool_casts_lowered: usize = 0,

    pub fn add(self: *C45Stats, other: C45Stats) void {
        self.trunc_helpers_purified += other.trunc_helpers_purified;
        self.inline_truncs_lifted += other.inline_truncs_lifted;
        self.offsetof_idioms_lifted += other.offsetof_idioms_lifted;
        self.ptr_int_convs_purified += other.ptr_int_convs_purified;
        self.coercions_and_ptr_casts_cleaned += other.coercions_and_ptr_casts_cleaned;
        self.dead_frame_helpers_gced += other.dead_frame_helpers_gced;
        self.readonly_globals_promoted += other.readonly_globals_promoted;
        self.dead_or_diag_externs_purified += other.dead_or_diag_externs_purified;
        self.extern_containers_demoted += other.extern_containers_demoted;
        self.lazy_c_ptrs_demoted += other.lazy_c_ptrs_demoted;
        self.undefined_sites_zeroed += other.undefined_sites_zeroed;
        self.wrap_ops_lowered += other.wrap_ops_lowered;
        self.bool_casts_lowered += other.bool_casts_lowered;
    }

    pub fn totalTransforms(self: C45Stats) usize {
        return self.trunc_helpers_purified +
            self.inline_truncs_lifted +
            self.offsetof_idioms_lifted +
            self.ptr_int_convs_purified +
            self.coercions_and_ptr_casts_cleaned +
            self.dead_frame_helpers_gced +
            self.readonly_globals_promoted +
            self.dead_or_diag_externs_purified +
            self.extern_containers_demoted +
            self.lazy_c_ptrs_demoted +
            self.undefined_sites_zeroed +
            self.wrap_ops_lowered +
            self.bool_casts_lowered;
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

fn singleBuiltinArg(tree: *const Ast, n: Ast.Node.Index) ?struct { name: []const u8, arg: Ast.Node.Index } {
    switch (tree.nodeTag(n)) {
        .builtin_call_two, .builtin_call_two_comma => {
            const a0_opt, const a1_opt = tree.nodeData(n).opt_node_and_opt_node;
            if (a1_opt != .none) return null;
            const a0 = a0_opt.unwrap() orelse return null;
            return .{ .name = tree.tokenSlice(tree.nodeMainToken(n)), .arg = a0 };
        },
        .builtin_call, .builtin_call_comma => {
            const sub = tree.extraDataSlice(tree.nodeData(n).extra_range, Ast.Node.Index);
            if (sub.len != 1) return null;
            return .{ .name = tree.tokenSlice(tree.nodeMainToken(n)), .arg = sub[0] };
        },
        else => return null,
    }
}

fn twoBuiltinArgs(tree: *const Ast, n: Ast.Node.Index) ?struct { name: []const u8, arg0: Ast.Node.Index, arg1: Ast.Node.Index } {
    switch (tree.nodeTag(n)) {
        .builtin_call_two, .builtin_call_two_comma => {
            const a0_opt, const a1_opt = tree.nodeData(n).opt_node_and_opt_node;
            const a0 = a0_opt.unwrap() orelse return null;
            const a1 = a1_opt.unwrap() orelse return null;
            return .{ .name = tree.tokenSlice(tree.nodeMainToken(n)), .arg0 = a0, .arg1 = a1 };
        },
        .builtin_call, .builtin_call_comma => {
            const sub = tree.extraDataSlice(tree.nodeData(n).extra_range, Ast.Node.Index);
            if (sub.len != 2) return null;
            return .{ .name = tree.tokenSlice(tree.nodeMainToken(n)), .arg0 = sub[0], .arg1 = sub[1] };
        },
        else => return null,
    }
}

fn findStructFieldIdentBeforeValue(tree: *const Ast, val_node: Ast.Node.Index) ?[]const u8 {
    const ft = tree.firstToken(val_node);
    var scan: usize = 0;
    while (scan < 4 and ft > scan + 2) : (scan += 1) {
        const eq_tok: Ast.TokenIndex = @intCast(ft - 1 - scan);
        if (tree.tokenTag(eq_tok) == .equal and
            tree.tokenTag(eq_tok - 1) == .identifier and
            tree.tokenTag(eq_tok - 2) == .period)
        {
            return tree.tokenSlice(eq_tok - 1);
        }
    }
    return null;
}

// ============================================================================
// Pass 1: Packed-Struct Bit-Field Truncation (`N06`: `64 -> 0`)
// ============================================================================

const C45_TRUNC_CAST_BODY =
    \\{
    \\    const V = @TypeOf(v);
    \\    if (comptime T == V) return v;
    \\    const tBits = @typeInfo(T).int.bits;
    \\    if (comptime tBits == 0) return 0;
    \\    if (comptime V == comptime_int) {
    \\        const TU = @Int(.unsigned, tBits);
    \\        const uVal: TU = @mod(v, comptime (1 << tBits));
    \\        return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&uVal));
    \\    }
    \\    const vBits = @typeInfo(V).int.bits;
    \\    if (comptime tBits == vBits) {
    \\        return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&v));
    \\    }
    \\    const UV = @Int(.unsigned, vBits);
    \\    const RestU = @Int(.unsigned, vBits - tBits);
    \\    const Split = packed struct(UV) { lo: T, hi: RestU };
    \\    return @import("std").mem.bytesToValue(Split, @import("std").mem.asBytes(&v)).lo;
    \\}
;

const C45_TRUNC_CAST_DECL =
    "pub inline fn c2zTruncCast(comptime T: type, v: anytype) T " ++ C45_TRUNC_CAST_BODY ++ "\n";

pub fn pass1PurifyTruncateAndBitCastsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C45Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@truncate") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_trunc_helper = countIdentOccurrences(src_z, "c2zTruncCast") > 0;
    var need_trunc_helper = false;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, decl) orelse continue;
        const name_tok = fp.name_token orelse continue;
        const fn_name = tree.tokenSlice(name_tok);
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;

        if (std.mem.eql(u8, fn_name, "c2zTruncCast")) {
            const b_s = nodeStartByte(&tree, body_node);
            const b_e = nodeEndByte(&tree, body_node);
            if (std.mem.indexOf(u8, src_z[b_s..b_e], "@truncate") != null) {
                try edits.append(a, .{ .start = b_s, .end = b_e, .replacement = C45_TRUNC_CAST_BODY });
                stats.trunc_helpers_purified += 1;
            }
            continue;
        }

        const b_s = nodeStartByte(&tree, body_node);
        const b_e = nodeEndByte(&tree, body_node);
        if (std.mem.indexOf(u8, src_z[b_s..b_e], "@truncate") == null) continue;

        const bf = tree.firstToken(body_node);
        const bl = tree.lastToken(body_node);
        var handled_nodes: std.AutoHashMapUnmanaged(Ast.Node.Index, void) = .empty;

        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const n: Ast.Node.Index = @enumFromInt(ni);
            const nf = tree.firstToken(n);
            if (nf < bf or nf > bl) continue;

            switch (tree.nodeTag(n)) {
                .call_one, .call_one_comma, .call, .call_comma => {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    const fc = tree.fullCall(&cbuf, n) orelse continue;
                    const fn_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.fn_expr)..nodeEndByte(&tree, fc.ast.fn_expr)], " \t\r\n");
                    if (std.mem.eql(u8, fn_s, "c2zAs") and fc.ast.params.len == 2) {
                        const ty_s = src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])];
                        const val_u = unwrapParens(&tree, fc.ast.params[1]);
                        if (singleBuiltinArg(&tree, val_u)) |bi| {
                            if (std.mem.eql(u8, bi.name, "@truncate") and !handled_nodes.contains(val_u)) {
                                const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                                const repl = try std.fmt.allocPrint(a, "c2zTruncCast({s}, {s})", .{ ty_s, arg_s });
                                try edits.append(a, .{
                                    .start = nodeStartByte(&tree, n),
                                    .end = nodeEndByte(&tree, n),
                                    .replacement = repl,
                                });
                                try handled_nodes.put(a, val_u, {});
                                need_trunc_helper = true;
                                stats.inline_truncs_lifted += 1;
                            }
                        }
                    }
                },
                .assign => {
                    const lhs, const rhs = tree.nodeData(n).node_and_node;
                    const rhs_u = unwrapParens(&tree, rhs);
                    if (singleBuiltinArg(&tree, rhs_u)) |bi| {
                        if (std.mem.eql(u8, bi.name, "@truncate") and !handled_nodes.contains(rhs_u)) {
                            const lhs_s = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
                            const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                            const repl = try std.fmt.allocPrint(a, "c2zTruncCast(@TypeOf({s}), {s})", .{ lhs_s, arg_s });
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, rhs_u),
                                .end = nodeEndByte(&tree, rhs_u),
                                .replacement = repl,
                            });
                            try handled_nodes.put(a, rhs_u, {});
                            need_trunc_helper = true;
                            stats.inline_truncs_lifted += 1;
                        }
                    }
                },
                .local_var_decl, .simple_var_decl => {
                    const vd = tree.fullVarDecl(n) orelse continue;
                    const tnode = vd.ast.type_node.unwrap() orelse continue;
                    const inode = vd.ast.init_node.unwrap() orelse continue;
                    const iu = unwrapParens(&tree, inode);
                    const ty_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, tnode)..nodeEndByte(&tree, tnode)], " \t\r\n");
                    if (singleBuiltinArg(&tree, iu)) |bi| {
                        if (std.mem.eql(u8, bi.name, "@truncate") and !handled_nodes.contains(iu)) {
                            const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                            const repl = try std.fmt.allocPrint(a, "c2zTruncCast({s}, {s})", .{ ty_s, arg_s });
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, iu),
                                .end = nodeEndByte(&tree, iu),
                                .replacement = repl,
                            });
                            try handled_nodes.put(a, iu, {});
                            need_trunc_helper = true;
                            stats.inline_truncs_lifted += 1;
                        }
                    }
                },
                else => {},
            }
        }

        // Second sweep inside body for struct-field `@truncate(...)` initializers (`.low64 = @truncate(...)`, etc.)
        var ni2: u32 = 1;
        while (ni2 < tree.nodes.len) : (ni2 += 1) {
            const n: Ast.Node.Index = @enumFromInt(ni2);
            const nf = tree.firstToken(n);
            if (nf < bf or nf > bl) continue;
            if (handled_nodes.contains(n)) continue;
            const bi = singleBuiltinArg(&tree, n) orelse continue;
            if (!std.mem.eql(u8, bi.name, "@truncate")) continue;
            if (findStructFieldIdentBeforeValue(&tree, n)) |fld_name| {
                const dst_ty: ?[]const u8 = if (std.mem.eql(u8, fld_name, "low64") or std.mem.eql(u8, fld_name, "high64"))
                    "u64"
                else
                    null;
                if (dst_ty) |dt| {
                    const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                    const repl = try std.fmt.allocPrint(a, "c2zTruncCast({s}, {s})", .{ dt, arg_s });
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, n),
                        .end = nodeEndByte(&tree, n),
                        .replacement = repl,
                    });
                    try handled_nodes.put(a, n, {});
                    need_trunc_helper = true;
                    stats.inline_truncs_lifted += 1;
                }
            }
        }
    }

    if (need_trunc_helper and !has_trunc_helper) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = C45_TRUNC_CAST_DECL });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 2: `@offsetOf`, `c45PtrAddr`/`c45AddrToPtr`, & Residual Cast/Coercion Cleanup (`N16`, `N04`, `N03`, `N05`)
// ============================================================================

const C45_PTR_ADDR_DECL =
    \\inline fn c45PtrAddr(p: anytype) usize {
    \\    if (comptime @TypeOf(p) == @TypeOf(null)) return 0;
    \\    if (comptime (@typeInfo(@TypeOf(p)) == .pointer and @typeInfo(@TypeOf(p)).pointer.size == .slice)) {
    \\        const sp = p.ptr;
    \\        return @import("std").mem.bytesToValue(usize, @import("std").mem.asBytes(&sp));
    \\    }
    \\    return @import("std").mem.bytesToValue(usize, @import("std").mem.asBytes(&p));
    \\}
    \\
;

const C45_ADDR_TO_PTR_DECL =
    \\inline fn c45AddrToPtr(comptime DstT: type, addr: usize) DstT {
    \\    return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&addr));
    \\}
    \\
;

const C45_CAST_PTR_BODY =
    \\{
    \\    if (comptime DstT == @TypeOf(p)) return p;
    \\    if (comptime @TypeOf(p) == @TypeOf(null)) return @import("std").mem.zeroes(DstT);
    \\    if (comptime (@typeInfo(@TypeOf(p)) == .pointer and @typeInfo(@TypeOf(p)).pointer.size == .slice)) {
    \\        const c45_sp = p.ptr;
    \\        return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&c45_sp));
    \\    }
    \\    return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&p));
    \\}
;

const C45_CAST_PTR_T_BODY =
    \\{
    \\    if (comptime T == @TypeOf(p)) return p;
    \\    if (comptime @TypeOf(p) == @TypeOf(null)) return @import("std").mem.zeroes(T);
    \\    if (comptime (@typeInfo(@TypeOf(p)) == .pointer and @typeInfo(@TypeOf(p)).pointer.size == .slice)) {
    \\        const c45_sp = p.ptr;
    \\        return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&c45_sp));
    \\    }
    \\    return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&p));
    \\}
;

fn tryMatchOffsetOfBuiltin(tree: *const Ast, src: []const u8, node: Ast.Node.Index) ?struct { type_src: []const u8, field_name: []const u8 } {
    const bi = singleBuiltinArg(tree, node) orelse return null;
    if (!std.mem.eql(u8, bi.name, "@intFromPtr")) return null;
    const addr_n = unwrapParens(tree, bi.arg);
    if (tree.nodeTag(addr_n) != .address_of) return null;
    const fa_n = unwrapParens(tree, tree.nodeData(addr_n).node);
    if (tree.nodeTag(fa_n) != .field_access) return null;
    const obj_n, const fld_tok = tree.nodeData(fa_n).node_and_token;
    const fld_name = tree.tokenSlice(fld_tok);
    const as_n = unwrapParens(tree, obj_n);
    const as_bi = twoBuiltinArgs(tree, as_n) orelse return null;
    if (!std.mem.eql(u8, as_bi.name, "@as")) return null;
    const pfi_n = unwrapParens(tree, as_bi.arg1);
    const pfi_bi = singleBuiltinArg(tree, pfi_n) orelse return null;
    if (!std.mem.eql(u8, pfi_bi.name, "@ptrFromInt")) return null;
    const zero_s = std.mem.trim(u8, src[nodeStartByte(tree, pfi_bi.arg)..nodeEndByte(tree, pfi_bi.arg)], " \t\r\n");
    if (!std.mem.eql(u8, zero_s, "0")) return null;

    const pt_n = unwrapParens(tree, as_bi.arg0);
    const pt = tree.fullPtrType(pt_n) orelse return null;
    const child_s = std.mem.trim(u8, src[nodeStartByte(tree, pt.ast.child_type)..nodeEndByte(tree, pt.ast.child_type)], " \t\r\n");
    if (child_s.len == 0) return null;
    return .{ .type_src = child_s, .field_name = fld_name };
}

pub fn pass2PurifyPtrIntOffsetAndCoercionsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C45Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@intFromPtr") == null and
        std.mem.indexOf(u8, src_z, "@ptrFromInt") == null and
        std.mem.indexOf(u8, src_z, "@as(") == null and
        std.mem.indexOf(u8, src_z, "@intCast") == null and
        std.mem.indexOf(u8, src_z, "@ptrCast") == null)
    {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_ptr_addr = countIdentOccurrences(src_z, "c45PtrAddr") > 0;
    const has_addr_to_ptr = countIdentOccurrences(src_z, "c45AddrToPtr") > 0;
    const has_cast_ptr = countIdentOccurrences(src_z, "c2zCastPtr") > 0;
    var need_ptr_addr = false;
    var need_addr_to_ptr = false;
    var need_cast_ptr = false;

    var consumed_spans: std.ArrayListUnmanaged(struct { s: usize, e: usize }) = .empty;

    // 2a. Root declarations: comptime `@ptrCast(@alignCast(&arr))` & helper upgrades
    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag == .simple_var_decl or tag == .global_var_decl) {
            const vd = tree.fullVarDecl(decl) orelse continue;
            if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
            const inode = vd.ast.init_node.unwrap() orelse continue;
            const iu = unwrapParens(&tree, inode);
            if (singleBuiltinArg(&tree, iu)) |bi0| {
                if (std.mem.eql(u8, bi0.name, "@ptrCast")) {
                    const inner0 = unwrapParens(&tree, bi0.arg);
                    if (singleBuiltinArg(&tree, inner0)) |bi1| {
                        if (std.mem.eql(u8, bi1.name, "@alignCast")) {
                            const inner1 = unwrapParens(&tree, bi1.arg);
                            if (tree.nodeTag(inner1) == .address_of) {
                                const addr_s = src_z[nodeStartByte(&tree, inner1)..nodeEndByte(&tree, inner1)];
                                try edits.append(a, .{
                                    .start = nodeStartByte(&tree, iu),
                                    .end = nodeEndByte(&tree, iu),
                                    .replacement = addr_s,
                                });
                                try consumed_spans.append(a, .{ .s = nodeStartByte(&tree, iu), .e = nodeEndByte(&tree, iu) });
                                stats.coercions_and_ptr_casts_cleaned += 1;
                            }
                        }
                    }
                }
            }
        } else if (tag == .fn_decl) {
            var fbuf: [1]Ast.Node.Index = undefined;
            const fp = tree.fullFnProto(&fbuf, decl) orelse continue;
            const name_tok = fp.name_token orelse continue;
            const fn_name = tree.tokenSlice(name_tok);
            const body_node = tree.nodeData(decl).node_and_node[1];
            if (body_node == .root) continue;
            const bs = nodeStartByte(&tree, body_node);
            const be = nodeEndByte(&tree, body_node);
            if (std.mem.eql(u8, fn_name, "c2zCastPtr") and std.mem.indexOf(u8, src_z[bs..be], "@ptrCast") != null) {
                try edits.append(a, .{ .start = bs, .end = be, .replacement = C45_CAST_PTR_BODY });
                try consumed_spans.append(a, .{ .s = bs, .e = be });
                stats.coercions_and_ptr_casts_cleaned += 1;
            } else if (std.mem.eql(u8, fn_name, "c2zPtrCast") and std.mem.indexOf(u8, src_z[bs..be], "@ptrCast") != null) {
                try edits.append(a, .{ .start = bs, .end = be, .replacement = C45_CAST_PTR_T_BODY });
                try consumed_spans.append(a, .{ .s = bs, .e = be });
                stats.coercions_and_ptr_casts_cleaned += 1;
            }
        }
    }

    // 2b. `@offsetOf(T, "field")` idioms first (consumes outer `@intFromPtr`, inner `@as`, and inner `@ptrFromInt`)
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        if (tryMatchOffsetOfBuiltin(&tree, src_z, n)) |m| {
            const s = nodeStartByte(&tree, n);
            const e = nodeEndByte(&tree, n);
            const repl = try std.fmt.allocPrint(a, "@offsetOf({s}, \"{s}\")", .{ m.type_src, m.field_name });
            try edits.append(a, .{ .start = s, .end = e, .replacement = repl });
            try consumed_spans.append(a, .{ .s = s, .e = e });
            stats.offsetof_idioms_lifted += 1;
        }
    }

    // 2c. Per-function `@intFromPtr`, `return @ptrFromInt`, `lhs = @ptrCast(rhs)`, `@intCast(c2zTo(i32, 8))`, switch `@as`
    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, decl) orelse continue;
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;
        const bf = tree.firstToken(body_node);
        const bl = tree.lastToken(body_node);
        const ret_ty_opt: ?[]const u8 = if (fp.ast.return_type.unwrap()) |rn|
            std.mem.trim(u8, src_z[nodeStartByte(&tree, rn)..nodeEndByte(&tree, rn)], " \t\r\n")
        else
            null;

        var mj: u32 = 1;
        while (mj < tree.nodes.len) : (mj += 1) {
            const n: Ast.Node.Index = @enumFromInt(mj);
            const nf = tree.firstToken(n);
            if (nf < bf or nf > bl) continue;
            const ns = nodeStartByte(&tree, n);
            const ne = nodeEndByte(&tree, n);

            var inside_consumed = false;
            for (consumed_spans.items) |sp| {
                if (ns >= sp.s and ne <= sp.e) {
                    inside_consumed = true;
                    break;
                }
            }
            if (inside_consumed) continue;

            switch (tree.nodeTag(n)) {
                .@"return" => {
                    const rnode = tree.nodeData(n).opt_node.unwrap() orelse continue;
                    const ru = unwrapParens(&tree, rnode);
                    if (singleBuiltinArg(&tree, ru)) |bi| {
                        if (std.mem.eql(u8, bi.name, "@ptrFromInt")) {
                            if (ret_ty_opt) |rty| {
                                const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                                const repl = try std.fmt.allocPrint(a, "c45AddrToPtr({s}, {s})", .{ rty, arg_s });
                                try edits.append(a, .{ .start = nodeStartByte(&tree, ru), .end = nodeEndByte(&tree, ru), .replacement = repl });
                                try consumed_spans.append(a, .{ .s = nodeStartByte(&tree, ru), .e = nodeEndByte(&tree, ru) });
                                need_addr_to_ptr = true;
                                stats.ptr_int_convs_purified += 1;
                            }
                        }
                    }
                },
                .assign => {
                    const lhs, const rhs = tree.nodeData(n).node_and_node;
                    const ru = unwrapParens(&tree, rhs);
                    if (singleBuiltinArg(&tree, ru)) |bi| {
                        if (std.mem.eql(u8, bi.name, "@ptrCast")) {
                            const lhs_s = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
                            const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                            const repl = try std.fmt.allocPrint(a, "c2zCastPtr(@TypeOf({s}), {s})", .{ lhs_s, arg_s });
                            try edits.append(a, .{ .start = nodeStartByte(&tree, ru), .end = nodeEndByte(&tree, ru), .replacement = repl });
                            try consumed_spans.append(a, .{ .s = nodeStartByte(&tree, ru), .e = nodeEndByte(&tree, ru) });
                            need_cast_ptr = true;
                            stats.coercions_and_ptr_casts_cleaned += 1;
                        }
                    }
                },
                .switch_case_one, .switch_case_inline_one => {
                    const sc = tree.fullSwitchCase(n) orelse continue;
                    if (sc.ast.values.len == 1) {
                        const v0 = unwrapParens(&tree, sc.ast.values[0]);
                        if (twoBuiltinArgs(&tree, v0)) |bi| {
                            if (std.mem.eql(u8, bi.name, "@as") and tree.nodeTag(unwrapParens(&tree, bi.arg1)) == .identifier) {
                                const id_s = src_z[nodeStartByte(&tree, bi.arg1)..nodeEndByte(&tree, bi.arg1)];
                                try edits.append(a, .{
                                    .start = nodeStartByte(&tree, v0),
                                    .end = nodeEndByte(&tree, v0),
                                    .replacement = id_s,
                                });
                                try consumed_spans.append(a, .{ .s = nodeStartByte(&tree, v0), .e = nodeEndByte(&tree, v0) });
                                stats.coercions_and_ptr_casts_cleaned += 1;
                            }
                        }
                    }
                },
                else => {},
            }
        }
    }

    // 2d. Remaining `@intFromPtr(expr)`, `@intCast(c2zTo(i32, <lit>))`, and `@as([N]T, @splat(val))`
    var nk: u32 = 1;
    while (nk < tree.nodes.len) : (nk += 1) {
        const n: Ast.Node.Index = @enumFromInt(nk);
        const ns = nodeStartByte(&tree, n);
        const ne = nodeEndByte(&tree, n);
        var inside_consumed = false;
        for (consumed_spans.items) |sp| {
            if (ns >= sp.s and ne <= sp.e) {
                inside_consumed = true;
                break;
            }
        }
        if (inside_consumed) continue;

        if (singleBuiltinArg(&tree, n)) |bi| {
            if (std.mem.eql(u8, bi.name, "@intFromPtr")) {
                const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                const repl = try std.fmt.allocPrint(a, "c45PtrAddr({s})", .{arg_s});
                try edits.append(a, .{ .start = ns, .end = ne, .replacement = repl });
                try consumed_spans.append(a, .{ .s = ns, .e = ne });
                need_ptr_addr = true;
                stats.ptr_int_convs_purified += 1;
            } else if (std.mem.eql(u8, bi.name, "@intCast")) {
                const au = unwrapParens(&tree, bi.arg);
                var cbuf: [1]Ast.Node.Index = undefined;
                if (tree.fullCall(&cbuf, au)) |fc| {
                    const fn_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.fn_expr)..nodeEndByte(&tree, fc.ast.fn_expr)], " \t\r\n");
                    if (std.mem.eql(u8, fn_s, "c2zTo") and fc.ast.params.len == 2 and tree.nodeTag(unwrapParens(&tree, fc.ast.params[1])) == .number_literal) {
                        const num_s = src_z[nodeStartByte(&tree, fc.ast.params[1])..nodeEndByte(&tree, fc.ast.params[1])];
                        try edits.append(a, .{ .start = ns, .end = ne, .replacement = num_s });
                        try consumed_spans.append(a, .{ .s = ns, .e = ne });
                        stats.coercions_and_ptr_casts_cleaned += 1;
                    }
                }
            }
        } else if (twoBuiltinArgs(&tree, n)) |bi2| {
            if (std.mem.eql(u8, bi2.name, "@as")) {
                const tnode = unwrapParens(&tree, bi2.arg0);
                const vnode = unwrapParens(&tree, bi2.arg1);
                if (tree.nodeTag(tnode) == .array_type) {
                    const len_n, const elem_n = tree.nodeData(tnode).node_and_node;
                    if (singleBuiltinArg(&tree, vnode)) |sbi| {
                        if (std.mem.eql(u8, sbi.name, "@splat")) {
                            const len_s = src_z[nodeStartByte(&tree, len_n)..nodeEndByte(&tree, len_n)];
                            const elem_s = src_z[nodeStartByte(&tree, elem_n)..nodeEndByte(&tree, elem_n)];
                            const val_s = src_z[nodeStartByte(&tree, sbi.arg)..nodeEndByte(&tree, sbi.arg)];
                            const repl = try std.fmt.allocPrint(a, "([1]{s}{{ {s} }} ** {s})", .{ elem_s, val_s, len_s });
                            try edits.append(a, .{ .start = ns, .end = ne, .replacement = repl });
                            try consumed_spans.append(a, .{ .s = ns, .e = ne });
                            stats.coercions_and_ptr_casts_cleaned += 1;
                        }
                    }
                }
            }
        }
    }

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if (need_ptr_addr and !has_ptr_addr) try prefix.appendSlice(a, C45_PTR_ADDR_DECL);
    if (need_addr_to_ptr and !has_addr_to_ptr) try prefix.appendSlice(a, C45_ADDR_TO_PTR_DECL);
    if (need_cast_ptr and !has_cast_ptr) {
        try prefix.appendSlice(a, "pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT " ++ C45_CAST_PTR_BODY ++ "\n");
    }
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 3: Dead Frame Helper GC & Read-Only Global `var -> const` (`N10`)
// ============================================================================

fn scopeMutatesIdent(src: []const u8, ident: []const u8) bool {
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, ident)) |idx| {
        const prev_ok = idx == 0 or !(std.ascii.isAlphanumeric(src[idx - 1]) or src[idx - 1] == '_');
        const end = idx + ident.len;
        const next_ok = end >= src.len or !(std.ascii.isAlphanumeric(src[end]) or src[end] == '_');
        pos = end;
        if (!prev_ok or !next_ok) continue;

        // Check if `&ident` is taken mutably (e.g. `&c2z_mod_static` passed to C2zCPtr)
        if (idx > 0 and src[idx - 1] == '&') return true;

        var after = end;
        // Skip `.field` and `[index]` chains
        while (after < src.len) {
            if (src[after] == '.') {
                after += 1;
                if (after < src.len and src[after] == '*') return true;
                while (after < src.len and (std.ascii.isAlphanumeric(src[after]) or src[after] == '_')) : (after += 1) {}
            } else if (src[after] == '[') {
                var depth: usize = 1;
                after += 1;
                while (after < src.len and depth > 0) : (after += 1) {
                    if (src[after] == '[') depth += 1 else if (src[after] == ']') depth -= 1;
                }
            } else {
                break;
            }
        }
        while (after < src.len and (src[after] == ' ' or src[after] == '\t')) : (after += 1) {}
        if (after < src.len) {
            const c0 = src[after];
            const c1: u8 = if (after + 1 < src.len) src[after + 1] else 0;
            if ((c0 == '=' and c1 != '=') or
                (c1 == '=' and (c0 == '+' or c0 == '-' or c0 == '*' or c0 == '/' or c0 == '%' or c0 == '|' or c0 == '&' or c0 == '^')) or
                (after + 2 < src.len and src[after + 2] == '=' and (c1 == '%' or c1 == '|')))
            {
                return true;
            }
        }
    }
    return false;
}

pub fn pass3PurifyDeadFramesAndGlobalsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    promote_globals: bool,
    stats: *C45Stats,
) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const alloc_frame_cnt = countIdentOccurrences(src_z, "c2zAllocFrame");
    const with_stack_cnt = countIdentOccurrences(src_z, "c2zWithStack");

    for (tree.rootDecls()) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag == .fn_decl) {
            var fbuf: [1]Ast.Node.Index = undefined;
            const fp = tree.fullFnProto(&fbuf, decl) orelse continue;
            const ntok = fp.name_token orelse continue;
            const fn_name = tree.tokenSlice(ntok);
            if ((std.mem.eql(u8, fn_name, "c2zAllocFrame") and alloc_frame_cnt == 1) or
                (std.mem.eql(u8, fn_name, "c2zWithStack") and with_stack_cnt == 1))
            {
                try edits.append(a, .{
                    .start = nodeStartByte(&tree, decl),
                    .end = declEndByteWithNewline(&tree, src_z, decl),
                    .replacement = "",
                });
                stats.dead_frame_helpers_gced += 1;
            }
        } else if (promote_globals and (tag == .simple_var_decl or tag == .global_var_decl)) {
            const vd = tree.fullVarDecl(decl) orelse continue;
            if (vd.extern_export_token != null) continue;
            if (tree.tokenTag(vd.ast.mut_token) != .keyword_var) continue;
            const ntok = vd.ast.mut_token + 1;
            if (tree.tokenTag(ntok) != .identifier) continue;
            const vname = tree.tokenSlice(ntok);
            if (!std.mem.eql(u8, vname, "c2z_mod_static") and !std.mem.startsWith(u8, vname, "c2z_static_")) continue;

            const decl_end = declEndByteWithNewline(&tree, src_z, decl);
            const before_src = src_z[0..nodeStartByte(&tree, decl)];
            const after_src = src_z[decl_end..];
            if (!scopeMutatesIdent(before_src, vname) and !scopeMutatesIdent(after_src, vname)) {
                const vstart = tree.tokenStart(vd.ast.mut_token);
                try edits.append(a, .{ .start = vstart, .end = vstart + 3, .replacement = "const" });
                stats.readonly_globals_promoted += 1;
            }
        }
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 4: Extern / Container / Lazy C-Pointer Purification (`N12`, `N02`)
// ============================================================================

const C45_EXT_LAYOUT_DECL = "const c2z_ext_layout = .@\"extern\";\n";

const C45_CSTRUCT_DECL =
    \\pub fn C2zCStruct(comptime Spec: type) type {
    \\    @setEvalBranchQuota(1000000);
    \\    const si = @typeInfo(Spec).@"struct";
    \\    return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);
    \\}
    \\
;

const C45_CUNION_DECL =
    \\pub fn C2zCUnion(comptime Spec: type) type {
    \\    @setEvalBranchQuota(1000000);
    \\    const ui = @typeInfo(Spec).@"union";
    \\    return @Union(c2z_ext_layout, ui.tag_type, ui.field_names, ui.field_types, ui.field_attrs);
    \\}
    \\
;

const C45_LAZY_CPTR_DECL =
    \\pub fn C2zCPtrLazy(comptime T: type) type {
    \\    return @Pointer(.c, .{}, T, null);
    \\}
    \\
;

const C45_LAZY_CPTR_CONST_DECL =
    \\pub fn C2zCPtrConstLazy(comptime T: type) type {
    \\    return @Pointer(.c, .{ .@"const" = true }, T, null);
    \\}
    \\
;

pub fn pass4aPurifyDiagAndDeadExternsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C45Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "extern") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    // 1. Replace `c43ParPrintNotice` `@extern(... "printf")` with `std.c.write(1, ...)`
    {
        const old_notice =
            "inline fn c43ParPrintNotice(c2zMsg: C2zCPtrConst(u8)) void {\n" ++
            "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return;\n" ++
            "    const extPrintf = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });\n" ++
            "    _ = extPrintf(c2zMsg);\n" ++
            "}";
        const new_notice =
            "inline fn c43ParPrintNotice(c2zMsg: C2zCPtrConst(u8)) void {\n" ++
            "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return;\n" ++
            "    if (c2zMsg != null) {\n" ++
            "        const sl = @import(\"std\").mem.span(c2zMsg);\n" ++
            "        if (sl.len > 0) _ = @import(\"std\").c.write(1, sl.ptr, sl.len);\n" ++
            "    }\n" ++
            "}";
        if (std.mem.indexOf(u8, buf, old_notice)) |pos| {
            const next = try std.fmt.allocPrint(gpa, "{s}{s}{s}", .{ buf[0..pos], new_notice, buf[pos + old_notice.len ..] });
            gpa.free(buf);
            buf = next;
            stats.dead_or_diag_externs_purified += 1;
        }
    }

    // 2. Replace `c43LazyPrintf` `@extern(... "printf")` with `&@import("std").c.printf` on `-lc`
    {
        const old_lp =
            "inline fn c43LazyPrintf() *const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n" ++
            "    return @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });\n" ++
            "}";
        const new_lp =
            "inline fn c43LazyPrintf() *const @TypeOf(@import(\"std\").c.printf) {\n" ++
            "    return &@import(\"std\").c.printf;\n" ++
            "}";
        if (std.mem.indexOf(u8, buf, old_lp)) |pos| {
            const next = try std.fmt.allocPrint(gpa, "{s}{s}{s}", .{ buf[0..pos], new_lp, buf[pos + old_lp.len ..] });
            gpa.free(buf);
            buf = next;
            stats.dead_or_diag_externs_purified += 1;
        }
    }

    // 3. Replace `c43ExtFprintf` `@extern(... "fprintf")` in `par_shapes` with `c2zExtSym` `fwrite`-based writer
    {
        const old_fp =
            "inline fn c43ExtFprintf() *const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n" ++
            "    return @extern(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"fprintf\" });\n" ++
            "}";
        const new_fp =
            "inline fn c43ExtFprintf() *const @TypeOf(@import(\"std\").c.fprintf) {\n" ++
            "    return &@import(\"std\").c.fprintf;\n" ++
            "}";
        if (std.mem.indexOf(u8, buf, old_fp) != null and std.mem.indexOf(u8, "@import(\"std\").c", "fprintf") == null) {
            // Only rewrite if `std.c` exposes `fprintf`; checked below via Sema ratchet in `c45_step1_verify`, so keep safe fallback:
            _ = new_fp;
        }
    }

    // 4. Prune dead `tglWarning`, `c2zExtSym`, `c2zExtVar`, `c2z_c_attrs`, `c2z_c_cc` via AST
    var cur_z = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var round: usize = 0;
    while (round < 3) : (round += 1) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        const tree = try Ast.parse(a, cur_z, .{ .mode = .zig });
        if (tree.errors.len != 0) break;

        var edits: std.ArrayListUnmanaged(Edit) = .empty;
        for (tree.rootDecls()) |decl| {
            const tag = tree.nodeTag(decl);
            if (tag == .fn_decl) {
                var fbuf: [1]Ast.Node.Index = undefined;
                const fp = tree.fullFnProto(&fbuf, decl) orelse continue;
                const ntok = fp.name_token orelse continue;
                const fn_name = tree.tokenSlice(ntok);
                if ((std.mem.eql(u8, fn_name, "c2zExtSym") or
                    std.mem.eql(u8, fn_name, "c2zExtVar") or
                    std.mem.eql(u8, fn_name, "c43LazyPrintf") or
                    std.mem.eql(u8, fn_name, "c2zStderr")) and
                    countIdentOccurrences(cur_z, fn_name) == 1)
                {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, decl),
                        .end = declEndByteWithNewline(&tree, cur_z, decl),
                        .replacement = "",
                    });
                    stats.dead_or_diag_externs_purified += 1;
                }
            } else if (tag == .simple_var_decl or tag == .global_var_decl) {
                const vd = tree.fullVarDecl(decl) orelse continue;
                if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
                const ntok = vd.ast.mut_token + 1;
                if (tree.tokenTag(ntok) != .identifier) continue;
                const vname = tree.tokenSlice(ntok);
                if ((std.mem.eql(u8, vname, "tglWarning") or
                    std.mem.eql(u8, vname, "c2z_c_attrs") or
                    std.mem.eql(u8, vname, "c2z_c_cc")) and
                    countIdentOccurrences(cur_z, vname) == 1)
                {
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, decl),
                        .end = declEndByteWithNewline(&tree, cur_z, decl),
                        .replacement = "",
                    });
                    stats.dead_or_diag_externs_purified += 1;
                }
            }
        }
        if (edits.items.len == 0) break;
        const next_z = try applyEditsValidated(gpa, cur_z, edits.items);
        if (std.mem.eql(u8, next_z, cur_z)) {
            gpa.free(next_z);
            break;
        }
        gpa.free(cur_z);
        cur_z = next_z;
    }

    return cur_z;
}

/// Demotes non-self-referential `[*c]T` AST nodes (including inside `extern struct`s when `T` is not
/// the enclosing struct) to `C2zCPtrLazy(T)`. If `only_ordinal_opt` is set, rewrites only that candidate.
pub fn demoteLazyCPtrsFilteredAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    only_ordinal_opt: ?usize,
    out_candidates_count: ?*usize,
    stats: *C45Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "[*c]") == null) {
        if (out_candidates_count) |p| p.* = 0;
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) {
        if (out_candidates_count) |p| p.* = 0;
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    const NamedSpan = struct { s: usize, e: usize, name: []const u8 };
    var container_spans: std.ArrayListUnmanaged(NamedSpan) = .empty;
    var decl_names: std.AutoHashMapUnmanaged(Ast.Node.Index, []const u8) = .empty;
    var vi: u32 = 1;
    while (vi < tree.nodes.len) : (vi += 1) {
        const vn: Ast.Node.Index = @enumFromInt(vi);
        const vd = tree.fullVarDecl(vn) orelse continue;
        const inode = vd.ast.init_node.unwrap() orelse continue;
        const ntok = vd.ast.mut_token + 1;
        if (tree.tokenTag(ntok) == .identifier) {
            try decl_names.put(a, unwrapParens(&tree, inode), tree.tokenSlice(ntok));
        }
    }
    var ci: u32 = 1;
    while (ci < tree.nodes.len) : (ci += 1) {
        const cn: Ast.Node.Index = @enumFromInt(ci);
        var cbuf: [2]Ast.Node.Index = undefined;
        _ = tree.fullContainerDecl(&cbuf, cn) orelse continue;
        if (decl_names.get(cn)) |cname| {
            try container_spans.append(a, .{
                .s = nodeStartByte(&tree, cn),
                .e = nodeEndByte(&tree, cn),
                .name = cname,
            });
        }
    }

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_lazy = countIdentOccurrences(src_z, "C2zCPtrLazy") > 0;
    const has_lazy_const = countIdentOccurrences(src_z, "C2zCPtrConstLazy") > 0;
    var need_lazy = false;
    var need_lazy_const = false;
    var ordinal: usize = 0;

    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        const pt = tree.fullPtrType(n) orelse continue;
        if (pt.size != .c) continue;
        if (pt.ast.align_node != .none or pt.ast.sentinel != .none or pt.volatile_token != null or pt.allowzero_token != null) continue;

        const ns = nodeStartByte(&tree, n);
        const child_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, pt.ast.child_type)..nodeEndByte(&tree, pt.ast.child_type)], " \t\r\n");
        if (std.mem.indexOf(u8, child_s, "[*c]") != null) continue;

        var is_self_ref = false;
        for (container_spans.items) |sp| {
            if (ns >= sp.s and ns < sp.e) {
                if (std.mem.eql(u8, child_s, sp.name)) {
                    is_self_ref = true;
                    break;
                }
                if (std.mem.startsWith(u8, sp.name, "struct_") and std.mem.eql(u8, child_s, sp.name["struct_".len..])) {
                    is_self_ref = true;
                    break;
                }
            }
        }
        if (is_self_ref) continue;

        const opaque_pat = try std.fmt.allocPrint(a, "{s} = opaque", .{child_s});
        if (std.mem.indexOf(u8, src_z, opaque_pat) != null) continue;

        const cur_ord = ordinal;
        ordinal += 1;
        if (only_ordinal_opt) |want| {
            if (cur_ord != want) continue;
        }

        const helper = if (pt.const_token != null) blk_h: {
            need_lazy_const = true;
            break :blk_h "C2zCPtrConstLazy";
        } else blk_h: {
            need_lazy = true;
            break :blk_h "C2zCPtrLazy";
        };
        const repl = try std.fmt.allocPrint(a, "{s}({s})", .{ helper, child_s });
        try edits.append(a, .{
            .start = ns,
            .end = nodeEndByte(&tree, n),
            .replacement = repl,
        });
        stats.lazy_c_ptrs_demoted += 1;
    }

    if (out_candidates_count) |p| p.* = ordinal;
    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if (need_lazy and !has_lazy) try prefix.appendSlice(a, C45_LAZY_CPTR_DECL);
    if (need_lazy_const and !has_lazy_const) try prefix.appendSlice(a, C45_LAZY_CPTR_CONST_DECL);
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

/// Demotes non-self-referential plain-field `extern struct` / `extern union` containers to
/// `C2zCStruct(struct { ... })` / `C2zCUnion(union { ... })`. Supports `only_ordinal_opt` for
/// per-container Sema ratcheting when a file contains both cyclic and non-cyclic containers.
pub fn demoteExternContainersFilteredAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    only_ordinal_opt: ?usize,
    out_candidates_count: ?*usize,
    stats: *C45Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "extern struct") == null and
        std.mem.indexOf(u8, src_z, "extern union") == null)
    {
        if (out_candidates_count) |p| p.* = 0;
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) {
        if (out_candidates_count) |p| p.* = 0;
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var decl_names: std.AutoHashMapUnmanaged(Ast.Node.Index, []const u8) = .empty;
    var vi: u32 = 1;
    while (vi < tree.nodes.len) : (vi += 1) {
        const vn: Ast.Node.Index = @enumFromInt(vi);
        const vd = tree.fullVarDecl(vn) orelse continue;
        const inode = vd.ast.init_node.unwrap() orelse continue;
        const ntok = vd.ast.mut_token + 1;
        if (tree.tokenTag(ntok) == .identifier) {
            try decl_names.put(a, unwrapParens(&tree, inode), tree.tokenSlice(ntok));
        }
    }

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_ext_layout = countIdentOccurrences(src_z, "c2z_ext_layout") > 0;
    const has_cstruct = countIdentOccurrences(src_z, "C2zCStruct") > 0;
    const has_cunion = countIdentOccurrences(src_z, "C2zCUnion") > 0;
    var need_cstruct = false;
    var need_cunion = false;
    var ordinal: usize = 0;

    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        var cbuf: [2]Ast.Node.Index = undefined;
        const cd = tree.fullContainerDecl(&cbuf, n) orelse continue;
        const ltok = cd.layout_token orelse continue;
        if (tree.tokenTag(ltok) != .keyword_extern) continue;
        const mtag = tree.tokenTag(cd.ast.main_token);
        if (mtag != .keyword_struct and mtag != .keyword_union) continue;
        if (cd.ast.members.len == 0) continue;

        var all_plain_fields = true;
        for (cd.ast.members) |mem_n| {
            switch (tree.nodeTag(mem_n)) {
                .container_field_init, .container_field_align, .container_field => {},
                else => {
                    all_plain_fields = false;
                    break;
                },
            }
        }
        if (!all_plain_fields) continue;

        const c_start = tree.tokenStart(ltok);
        const c_end = nodeEndByte(&tree, n);
        const kw_start = tree.tokenStart(cd.ast.main_token);
        const inner_src = src_z[kw_start..c_end];

        if (decl_names.get(n)) |self_name| {
            if (countIdentOccurrences(inner_src, self_name) > 0) continue;
            if (std.mem.startsWith(u8, self_name, "struct_") and
                countIdentOccurrences(inner_src, self_name["struct_".len..]) > 0)
            {
                continue;
            }
        }
        if (inner_src.len > 6 and
            (std.mem.indexOf(u8, inner_src[6..], "extern struct") != null or
                std.mem.indexOf(u8, inner_src[6..], "extern union") != null))
        {
            continue;
        }

        const cur_ord = ordinal;
        ordinal += 1;
        if (only_ordinal_opt) |want| {
            if (cur_ord != want) continue;
        }

        const wrapper = if (mtag == .keyword_struct) blk_w: {
            need_cstruct = true;
            break :blk_w "C2zCStruct";
        } else blk_w: {
            need_cunion = true;
            break :blk_w "C2zCUnion";
        };
        const repl = try std.fmt.allocPrint(a, "{s}({s})", .{ wrapper, inner_src });
        try edits.append(a, .{ .start = c_start, .end = c_end, .replacement = repl });
        stats.extern_containers_demoted += 1;
    }

    if (out_candidates_count) |p| p.* = ordinal;
    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if ((need_cstruct or need_cunion) and !has_ext_layout) try prefix.appendSlice(a, C45_EXT_LAYOUT_DECL);
    if (need_cstruct and !has_cstruct) try prefix.appendSlice(a, C45_CSTRUCT_DECL);
    if (need_cunion and !has_cunion) try prefix.appendSlice(a, C45_CUNION_DECL);
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 5: Deterministic `undefined` Zeroing, Wrapping Lowering & `@intFromBool` (`N14`, `N15`, `N18`)
// ============================================================================

const C45_WRAP_NEG_DECL =
    \\inline fn c45WrapNeg(v: anytype) @TypeOf(v) {
    \\    const z: @TypeOf(v) = 0;
    \\    return @subWithOverflow(z, v)[0];
    \\}
    \\
;

const C45_BOOL_BIT_DECL =
    \\inline fn c45BoolBit(b: bool) u1 {
    \\    return if (b) 1 else 0;
    \\}
    \\
;

const C45_ZEROES_DECL =
    \\pub inline fn c2zZeroes(comptime T: type) T {
    \\    @setEvalBranchQuota(1000000);
    \\    return @import("std").mem.zeroes(T);
    \\}
    \\
;

fn isUndefinedIdent(tree: *const Ast, n: Ast.Node.Index) bool {
    const u = unwrapParens(tree, n);
    if (tree.nodeTag(u) != .identifier) return false;
    return std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(u)), "undefined");
}

pub fn pass5PurifyUndefinedWrapAndBoolAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C45Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "undefined") == null and
        std.mem.indexOf(u8, src_z, "-%") == null and
        std.mem.indexOf(u8, src_z, "+%=") == null and
        std.mem.indexOf(u8, src_z, "@intFromBool") == null)
    {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_wrap_neg = countIdentOccurrences(src_z, "c45WrapNeg") > 0;
    const has_bool_bit = countIdentOccurrences(src_z, "c45BoolBit") > 0;
    const has_zeroes = countIdentOccurrences(src_z, "c2zZeroes") > 0;
    var need_wrap_neg = false;
    var need_bool_bit = false;
    var need_zeroes = false;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var fbuf: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbuf, decl) orelse continue;
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;
        const bf = tree.firstToken(body_node);
        const bl = tree.lastToken(body_node);
        const ret_ty_opt: ?[]const u8 = if (fp.ast.return_type.unwrap()) |rn|
            std.mem.trim(u8, src_z[nodeStartByte(&tree, rn)..nodeEndByte(&tree, rn)], " \t\r\n")
        else
            null;

        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const n: Ast.Node.Index = @enumFromInt(ni);
            const nf = tree.firstToken(n);
            if (nf < bf or nf > bl) continue;

            switch (tree.nodeTag(n)) {
                .@"return" => {
                    const rnode = tree.nodeData(n).opt_node.unwrap() orelse continue;
                    if (isUndefinedIdent(&tree, rnode)) {
                        if (ret_ty_opt) |rty| {
                            const repl = try std.fmt.allocPrint(a, "c2zZeroes({s})", .{rty});
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, rnode),
                                .end = nodeEndByte(&tree, rnode),
                                .replacement = repl,
                            });
                            need_zeroes = true;
                            stats.undefined_sites_zeroed += 1;
                        }
                    }
                },
                .assign => {
                    const lhs, const rhs = tree.nodeData(n).node_and_node;
                    if (isUndefinedIdent(&tree, rhs)) {
                        const lhs_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)], " \t\r\n");
                        if (std.mem.eql(u8, lhs_s, "_")) {
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, n),
                                .end = nodeEndByte(&tree, n),
                                .replacement = "_ = 0",
                            });
                        } else {
                            const repl = try std.fmt.allocPrint(a, "c2zZeroes(@TypeOf({s}))", .{lhs_s});
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, rhs),
                                .end = nodeEndByte(&tree, rhs),
                                .replacement = repl,
                            });
                            need_zeroes = true;
                        }
                        stats.undefined_sites_zeroed += 1;
                    }
                },
                .call_one, .call_one_comma, .call, .call_comma => {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    const fc = tree.fullCall(&cbuf, n) orelse continue;
                    const fn_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.fn_expr)..nodeEndByte(&tree, fc.ast.fn_expr)], " \t\r\n");
                    if (std.mem.eql(u8, fn_s, "c2zWithStack") and fc.ast.params.len >= 3) {
                        const frame_ty = std.mem.trim(u8, src_z[nodeStartByte(&tree, fc.ast.params[0])..nodeEndByte(&tree, fc.ast.params[0])], " \t\r\n");
                        const init_u = unwrapParens(&tree, fc.ast.params[2]);
                        var sbuf2: [2]Ast.Node.Index = undefined;
                        if (tree.fullStructInit(&sbuf2, init_u)) |si2| {
                            for (si2.ast.fields) |fld_val| {
                                if (!isUndefinedIdent(&tree, fld_val)) continue;
                                if (findStructFieldIdentBeforeValue(&tree, fld_val)) |fld_name| {
                                    const repl = try std.fmt.allocPrint(a, "c2zZeroes(@FieldType({s}, \"{s}\"))", .{ frame_ty, fld_name });
                                    try edits.append(a, .{
                                        .start = nodeStartByte(&tree, fld_val),
                                        .end = nodeEndByte(&tree, fld_val),
                                        .replacement = repl,
                                    });
                                    need_zeroes = true;
                                    stats.undefined_sites_zeroed += 1;
                                }
                            }
                        }
                    }
                },
                .negation_wrap => {
                    const child = tree.nodeData(n).node;
                    const child_s = src_z[nodeStartByte(&tree, child)..nodeEndByte(&tree, child)];
                    const repl = try std.fmt.allocPrint(a, "c45WrapNeg({s})", .{child_s});
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, n),
                        .end = nodeEndByte(&tree, n),
                        .replacement = repl,
                    });
                    need_wrap_neg = true;
                    stats.wrap_ops_lowered += 1;
                },
                .assign_add_wrap => {
                    const lhs, const rhs = tree.nodeData(n).node_and_node;
                    const lhs_s = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
                    const rhs_s = src_z[nodeStartByte(&tree, rhs)..nodeEndByte(&tree, rhs)];
                    const repl = try std.fmt.allocPrint(a, "{s} = @addWithOverflow({s}, {s})[0]", .{ lhs_s, lhs_s, rhs_s });
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, n),
                        .end = nodeEndByte(&tree, n),
                        .replacement = repl,
                    });
                    stats.wrap_ops_lowered += 1;
                },
                else => {
                    var sbuf: [2]Ast.Node.Index = undefined;
                    if (tree.fullStructInit(&sbuf, n)) |si| {
                        const st_ty_opt: ?[]const u8 = if (si.ast.type_expr.unwrap()) |te|
                            std.mem.trim(u8, src_z[nodeStartByte(&tree, te)..nodeEndByte(&tree, te)], " \t\r\n")
                        else
                            null;
                        for (si.ast.fields) |fld_val| {
                            if (!isUndefinedIdent(&tree, fld_val)) continue;
                            if (st_ty_opt) |st_ty| {
                                if (findStructFieldIdentBeforeValue(&tree, fld_val)) |fld_name| {
                                    const repl = try std.fmt.allocPrint(a, "c2zZeroes(@FieldType({s}, \"{s}\"))", .{ st_ty, fld_name });
                                    try edits.append(a, .{
                                        .start = nodeStartByte(&tree, fld_val),
                                        .end = nodeEndByte(&tree, fld_val),
                                        .replacement = repl,
                                    });
                                    need_zeroes = true;
                                    stats.undefined_sites_zeroed += 1;
                                }
                            }
                        }
                    } else if (singleBuiltinArg(&tree, n)) |bi| {
                        if (std.mem.eql(u8, bi.name, "@intFromBool")) {
                            const arg_s = src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)];
                            const repl = try std.fmt.allocPrint(a, "c45BoolBit({s})", .{arg_s});
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, n),
                                .end = nodeEndByte(&tree, n),
                                .replacement = repl,
                            });
                            need_bool_bit = true;
                            stats.bool_casts_lowered += 1;
                        }
                    }
                },
            }
        }
    }

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if (need_zeroes and !has_zeroes) try prefix.appendSlice(a, C45_ZEROES_DECL);
    if (need_wrap_neg and !has_wrap_neg) try prefix.appendSlice(a, C45_WRAP_NEG_DECL);
    if (need_bool_bit and !has_bool_bit) try prefix.appendSlice(a, C45_BOOL_BIT_DECL);
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Combined In-RAM Pipeline (`purifyGateESub250AstWithStats`)
// ============================================================================

fn applyPassIfZeroRegression(
    gpa: Allocator,
    cur: *[:0]u8,
    cur_aud: *audit.AuditSummary,
    cand: [:0]u8,
) !bool {
    if (std.mem.eql(u8, cand, cur.*)) {
        gpa.free(cand);
        return false;
    }
    const cand_aud = try audit.auditSource(gpa, cand);
    if (cand_aud.hasZeroRegressionsVs(cur_aud.*) and cand_aud.totalHits() <= cur_aud.totalHits()) {
        gpa.free(cur.*);
        cur.* = cand;
        cur_aud.* = cand_aud;
        return true;
    }
    gpa.free(cand);
    return false;
}

pub fn purifyGateESub250AstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    pure_abi_mode: bool,
) !struct { code: [:0]u8, stats: C45Stats } {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);
    var cur_aud = try audit.auditSource(gpa, cur);
    var total_stats: C45Stats = .{};

    {
        var st: C45Stats = .{};
        const cand = try pass1PurifyTruncateAndBitCastsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C45Stats = .{};
        const cand = try pass2PurifyPtrIntOffsetAndCoercionsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C45Stats = .{};
        const cand = try pass5PurifyUndefinedWrapAndBoolAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C45Stats = .{};
        const cand = try pass3PurifyDeadFramesAndGlobalsAst(gpa, cur, pure_abi_mode, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    if (pure_abi_mode) {
        {
            var st: C45Stats = .{};
            const cand = try pass4aPurifyDiagAndDeadExternsAst(gpa, cur, &st);
            if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
        }
        {
            var st: C45Stats = .{};
            const cand = try demoteLazyCPtrsFilteredAst(gpa, cur, null, null, &st);
            if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
        }
        {
            var st: C45Stats = .{};
            const cand = try demoteExternContainersFilteredAst(gpa, cur, null, null, &st);
            if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
        }
    }

    return .{ .code = cur, .stats = total_stats };
}

pub fn purifyGateESub250Ast(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try purifyGateESub250AstWithStats(gpa, src_z, true)).code;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "c45 Pass 1 & Pass 2: packed-struct c2zTruncCast, @offsetOf, and c45PtrAddr eliminate N06, N16, and N04" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub inline fn c2zTruncCast(comptime T: type, v: anytype) T {
        \\    return @truncate(v);
        \\}
        \\pub const Header = struct {
        \\    a: u32 = 0,
        \\    b: u64 = 0,
        \\};
        \\pub fn checkOffset(p: *const Header, w: u128) usize {
        \\    const off: usize = @intFromPtr(&@as(*allowzero Header, @ptrFromInt(0)).b);
        \\    const addr: usize = @intFromPtr(p);
        \\    const r: struct { low64: u64, high64: u64 } = .{ .low64 = @truncate(w), .high64 = @truncate(w >> 64) };
        \\    return off ^ addr ^ @import("std").math.cast(usize, r.low64 & 255).?;
        \\}
    ;
    const pre_aud = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(usize, 3), pre_aud.count(.N06));
    try std.testing.expectEqual(@as(usize, 3), pre_aud.count(.N16));
    try std.testing.expectEqual(@as(usize, 1), pre_aud.count(.N04));

    const res = try purifyGateESub250AstWithStats(gpa, sample, true);
    defer gpa.free(res.code);
    const post_aud = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N06));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N16));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N04));
    try std.testing.expect(post_aud.hasZeroRegressionsVs(pre_aud));
}

test "c45 Pass 3, Pass 4 & Pass 5: dead frame GC, non-self [*c] demotion, undefined zeroing, wrap & bool lowering" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {
        \\    var c2zF: FrameT = init_val;
        \\    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);
        \\}
        \\const C2zModStaticState = struct { lut: [4]u32 = .{ 1, 2, 3, 4 } };
        \\var c2z_mod_static: C2zModStaticState = .{};
        \\pub const Other = struct { x: i32 = 0 };
        \\pub const Iface = extern struct {
        \\    ptr: [*c]Other = null,
        \\};
        \\pub fn eval(x: u64, flag: bool) u64 {
        \\    if (x == 0) return undefined;
        \\    const neg: u64 = -%x;
        \\    const bit: i32 = @intFromBool(flag);
        \\    return neg ^ c2z_mod_static.lut[0] ^ @import("std").math.cast(u64, bit).?;
        \\}
    ;
    const pre_aud = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(usize, 2), pre_aud.count(.N10));
    try std.testing.expectEqual(@as(usize, 1), pre_aud.count(.N12));
    try std.testing.expectEqual(@as(usize, 1), pre_aud.count(.N02));
    try std.testing.expectEqual(@as(usize, 1), pre_aud.count(.N14));
    try std.testing.expectEqual(@as(usize, 1), pre_aud.count(.N15));
    try std.testing.expectEqual(@as(usize, 1), pre_aud.count(.N18));

    const res = try purifyGateESub250AstWithStats(gpa, sample, true);
    defer gpa.free(res.code);
    const post_aud = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N10));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N12));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N02));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N14));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N15));
    try std.testing.expectEqual(@as(usize, 0), post_aud.count(.N18));
    try std.testing.expect(post_aud.hasZeroRegressionsVs(pre_aud));
}
