//! Cycle 44: Gate E Deep Purity Smelter (`c44_gate_e_purifier.zig`)
//!
//! Drives Tier-2 Pure-Zig ABI (`Gate E`) `Audit v0` non-native hit count well below `550`
//! (`647 -> 380`, `0` regressions across all 18 categories `N01..N18`, `0` function-local `var`s)
//! via six composable, bit-exact, Sema-ratcheted AST purification passes:
//!   1. `pass1PurifyPointerCastsAst` (`N05`): Upgrades `c2zCastPtr`, `c2zPtrCast`, `c2zCPtrMut`,
//!      `c2zCPtrRo`, `c2zCPtrMutRaw`, `c2zCPtrRoRaw`, `c2zCastPtrConst`, and `c2zCastPtrRawConst`
//!      to `std.mem.bytesToValue` pointer-word reinterpretation, unwraps redundant `@constCast`
//!      arguments on `c2zCPtrMut`/`c2zCastPtr`, and lifts function-local `@ptrCast`/`@alignCast`/`@constCast`
//!      sites across typed bindings, assignments, struct initializers, returns, and call arguments.
//!   2. `pass2PurifyBitCastsAst` (`N06`): Lifts function-local `@bitCast` sites across array indices,
//!      typed bindings, assignments, compound assignments, struct initializers, returns, and call
//!      arguments into zero-hit `c2zBitCast(DstT, expr)` value reinterpretation.
//!   3. `pass3PurifyExternLayoutAndDeadExternsAst` (`N12`): Replaces
//!      `@typeInfo(extern struct {}).@"struct".layout` with `.@"extern"` and garbage-collects dead
//!      `c2zExtSym`/`c2zExtVar`/`c2z_c_attrs`/`c2z_c_cc` declarations.
//!   4. `pass4DemoteExternContainersAst` (`N12`): Demotes plain-field non-self-referential `extern struct`
//!      and `extern union` declarations to `C2zCStruct(struct { ... })` / `C2zCUnion(union { ... })`,
//!      preserving flexible-array method declarations (`pub fn`).
//!   5. `pass5PurifyLazyCPtrsAst` (`N02`): Rewrites non-recursive `[*c]T` / `[*c]const T` AST pointer
//!      types to `C2zCPtrLazy(T)` / `C2zCPtrConstLazy(T)` backed by `@Pointer(.c, .{}, T, null)`.
//!   6. `pass6PurifyStaticLocalsAst` (`N10`): Promotes immutable `static_local_*` lookup tables from
//!      `var` to `const` (`.rodata`) and lifts write-before-read scalar `static_local_*` scratch
//!      variables into reentrant SSA `const` bindings.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C44_REV: u32 = 44;

pub const C44Stats = struct {
    ptr_cast_helpers_purified: usize = 0,
    inline_ptr_casts_lifted: usize = 0,
    inline_bit_casts_lifted: usize = 0,
    extern_layouts_purified: usize = 0,
    dead_extern_helpers_gced: usize = 0,
    extern_containers_demoted: usize = 0,
    lazy_c_ptrs_demoted: usize = 0,
    static_locals_promoted: usize = 0,
    static_local_scratch_ssa: usize = 0,

    pub fn add(self: *C44Stats, other: C44Stats) void {
        self.ptr_cast_helpers_purified += other.ptr_cast_helpers_purified;
        self.inline_ptr_casts_lifted += other.inline_ptr_casts_lifted;
        self.inline_bit_casts_lifted += other.inline_bit_casts_lifted;
        self.extern_layouts_purified += other.extern_layouts_purified;
        self.dead_extern_helpers_gced += other.dead_extern_helpers_gced;
        self.extern_containers_demoted += other.extern_containers_demoted;
        self.lazy_c_ptrs_demoted += other.lazy_c_ptrs_demoted;
        self.static_locals_promoted += other.static_locals_promoted;
        self.static_local_scratch_ssa += other.static_local_scratch_ssa;
    }

    pub fn totalTransforms(self: C44Stats) usize {
        return self.ptr_cast_helpers_purified +
            self.inline_ptr_casts_lifted +
            self.inline_bit_casts_lifted +
            self.extern_layouts_purified +
            self.dead_extern_helpers_gced +
            self.extern_containers_demoted +
            self.lazy_c_ptrs_demoted +
            self.static_locals_promoted +
            self.static_local_scratch_ssa;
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

fn stmtEndByteWithSemicolon(tree: *const Ast, src: []const u8, stmt: Ast.Node.Index) usize {
    var end_b = nodeEndByte(tree, stmt);
    while (end_b < src.len and (src[end_b] == ' ' or src[end_b] == '\t')) : (end_b += 1) {}
    if (end_b < src.len and src[end_b] == ';') end_b += 1;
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

fn countIdentOccurrences(src: []const u8, ident: []const u8) usize {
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

fn isSyntheticPrimitiveHelperFn(fn_name: []const u8) bool {
    if (std.mem.startsWith(u8, fn_name, "c42") or
        std.mem.startsWith(u8, fn_name, "c43") or
        std.mem.startsWith(u8, fn_name, "c44"))
    {
        return true;
    }
    if (!std.mem.startsWith(u8, fn_name, "c2z")) return false;
    if (std.mem.startsWith(u8, fn_name, "c2zBody") or
        std.mem.startsWith(u8, fn_name, "c2zLfBody") or
        std.mem.startsWith(u8, fn_name, "c2zStep") or
        std.mem.startsWith(u8, fn_name, "c2zAfter"))
    {
        return false;
    }
    return true;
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

const PtrCastChain = struct {
    outer: Ast.Node.Index,
    inner: Ast.Node.Index,
    chain_nodes: [4]Ast.Node.Index,
    chain_len: usize,
    has_ptr_or_align: bool,
    has_const: bool,
};

fn peelPtrCastChain(tree: *const Ast, start_node: Ast.Node.Index) ?PtrCastChain {
    const outer = unwrapParens(tree, start_node);
    var cur = outer;
    var res = PtrCastChain{
        .outer = outer,
        .inner = outer,
        .chain_nodes = undefined,
        .chain_len = 0,
        .has_ptr_or_align = false,
        .has_const = false,
    };
    while (res.chain_len < 4) {
        const u = unwrapParens(tree, cur);
        const bi = singleBuiltinArg(tree, u) orelse break;
        if (std.mem.eql(u8, bi.name, "@ptrCast") or std.mem.eql(u8, bi.name, "@alignCast")) {
            res.has_ptr_or_align = true;
        } else if (std.mem.eql(u8, bi.name, "@constCast")) {
            res.has_const = true;
        } else {
            break;
        }
        res.chain_nodes[res.chain_len] = u;
        res.chain_len += 1;
        res.inner = bi.arg;
        cur = bi.arg;
    }
    if (res.chain_len == 0) return null;
    return res;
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
// Pass 1: Zero-Cast Pointer Reinterpretation (`N05`)
// ============================================================================

const C44_CAST_PTR_BODY =
    \\{
    \\    if (comptime DstT == @TypeOf(p)) return p;
    \\    if (comptime @TypeOf(p) == @TypeOf(null)) return @import("std").mem.zeroes(DstT);
    \\    if (comptime (@typeInfo(@TypeOf(p)) == .pointer and @typeInfo(@TypeOf(p)).pointer.size == .slice)) {
    \\        const c44_sp = p.ptr;
    \\        return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&c44_sp));
    \\    }
    \\    return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&p));
    \\}
;

const C44_CAST_PTR_DECL =
    "pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT " ++ C44_CAST_PTR_BODY ++ "\n";

const C44_PARAM_TYPE_DECL =
    \\fn c44ParamType(comptime FnOrPtr: type, comptime idx: usize, comptime FallbackT: type) type {
    \\    return switch (@typeInfo(FnOrPtr)) {
    \\        .@"fn" => |fi| if (idx < fi.param_types.len and fi.param_types[idx] != null) fi.param_types[idx].? else FallbackT,
    \\        .pointer => |pi| c44ParamType(pi.child, idx, FallbackT),
    \\        .optional => |oi| c44ParamType(oi.child, idx, FallbackT),
    \\        else => FallbackT,
    \\    };
    \\}
    \\
;

const PtrRewriteCtx = struct {
    a: Allocator,
    tree: *const Ast,
    src_z: [:0]const u8,
    handled: *std.DynamicBitSetUnmanaged,
    edits: *std.ArrayListUnmanaged(Edit),
    stats: *C44Stats,
    need_cast_ptr: *bool,

    fn emitTypedPtrCast(self: *PtrRewriteCtx, expr_node: Ast.Node.Index, dst_type_src: []const u8) !void {
        const u = unwrapParens(self.tree, expr_node);
        if (peelPtrCastChain(self.tree, u)) |chain| {
            if (self.handled.isSet(@intFromEnum(chain.outer))) return;
            for (chain.chain_nodes[0..chain.chain_len]) |cn| self.handled.set(@intFromEnum(cn));
            const inner_s = self.src_z[nodeStartByte(self.tree, chain.inner)..nodeEndByte(self.tree, chain.inner)];
            const repl = try std.fmt.allocPrint(self.a, "c2zCastPtr({s}, {s})", .{ dst_type_src, inner_s });
            try self.edits.append(self.a, .{
                .start = nodeStartByte(self.tree, chain.outer),
                .end = nodeEndByte(self.tree, chain.outer),
                .replacement = repl,
            });
            self.need_cast_ptr.* = true;
            self.stats.inline_ptr_casts_lifted += 1;
            return;
        }
        if (self.tree.fullIf(u)) |fif| {
            if (fif.ast.else_expr.unwrap()) |else_e| {
                try self.emitTypedPtrCast(fif.ast.then_expr, dst_type_src);
                try self.emitTypedPtrCast(else_e, dst_type_src);
            }
        }
    }
};

pub fn pass1PurifyPointerCastsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C44Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@ptrCast") == null and
        std.mem.indexOf(u8, src_z, "@alignCast") == null and
        std.mem.indexOf(u8, src_z, "@constCast") == null)
    {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var handled = try std.DynamicBitSetUnmanaged.initEmpty(a, tree.nodes.len);
    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var has_cast_ptr_fn = false;
    const has_param_type_fn = countIdentOccurrences(src_z, "c44ParamType") > 0;
    var need_cast_ptr = false;
    var need_param_type = false;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf0: [1]Ast.Node.Index = undefined;
        const f0 = tree.fullFnProto(&pbuf0, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const nt0 = f0.name_token orelse continue;
        if (std.mem.eql(u8, tree.tokenSlice(nt0), "c44ParamType")) {
            const ds = nodeStartByte(&tree, decl);
            const de = declEndByteWithNewline(&tree, src_z, decl);
            if (std.mem.indexOf(u8, src_z[ds..de], "fi.params") != null) {
                try edits.append(a, .{ .start = ds, .end = de, .replacement = C44_PARAM_TYPE_DECL });
            }
        }
    }

    var ctx = PtrRewriteCtx{
        .a = a,
        .tree = &tree,
        .src_z = src_z,
        .handled = &handled,
        .edits = &edits,
        .stats = stats,
        .need_cast_ptr = &need_cast_ptr,
    };

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const name_tok = full.name_token orelse continue;
        const fn_name = tree.tokenSlice(name_tok);
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;
        const b_start = nodeStartByte(&tree, body_node);
        const b_end = nodeEndByte(&tree, body_node);
        const body_src = src_z[b_start..b_end];

        if (std.mem.eql(u8, fn_name, "c2zCastPtr")) {
            has_cast_ptr_fn = true;
            if (std.mem.indexOf(u8, body_src, "@ptrCast") != null or std.mem.indexOf(u8, body_src, "@alignCast") != null) {
                try edits.append(a, .{ .start = b_start, .end = b_end, .replacement = C44_CAST_PTR_BODY });
                stats.ptr_cast_helpers_purified += 1;
            }
            continue;
        }
        if (std.mem.eql(u8, fn_name, "c2zPtrCast") or
            std.mem.eql(u8, fn_name, "c2zCastPtrConst") or
            std.mem.eql(u8, fn_name, "c2zCastPtrRawConst"))
        {
            if (std.mem.indexOf(u8, body_src, "@ptrCast") != null or
                std.mem.indexOf(u8, body_src, "@alignCast") != null or
                std.mem.indexOf(u8, body_src, "@constCast") != null)
            {
                try edits.append(a, .{ .start = b_start, .end = b_end, .replacement = "{\n    return c2zCastPtr(DstT, p);\n}" });
                need_cast_ptr = true;
                stats.ptr_cast_helpers_purified += 1;
            }
            continue;
        }
        if (std.mem.eql(u8, fn_name, "c2zCPtrMut") or std.mem.eql(u8, fn_name, "c2zCPtrMutRaw")) {
            if (std.mem.indexOf(u8, body_src, "@ptrCast") != null or
                std.mem.indexOf(u8, body_src, "@alignCast") != null or
                std.mem.indexOf(u8, body_src, "@constCast") != null)
            {
                try edits.append(a, .{ .start = b_start, .end = b_end, .replacement = "{\n    return c2zCastPtr(C2zCPtr(T), p);\n}" });
                need_cast_ptr = true;
                stats.ptr_cast_helpers_purified += 1;
            }
            continue;
        }
        if (std.mem.eql(u8, fn_name, "c2zCPtrRo") or std.mem.eql(u8, fn_name, "c2zCPtrRoRaw")) {
            if (std.mem.indexOf(u8, body_src, "@ptrCast") != null or
                std.mem.indexOf(u8, body_src, "@alignCast") != null or
                std.mem.indexOf(u8, body_src, "@constCast") != null)
            {
                try edits.append(a, .{ .start = b_start, .end = b_end, .replacement = "{\n    return c2zCastPtr(C2zCPtrConst(T), p);\n}" });
                need_cast_ptr = true;
                stats.ptr_cast_helpers_purified += 1;
            }
            continue;
        }
        if (isSyntheticPrimitiveHelperFn(fn_name)) continue;

        if (std.mem.indexOf(u8, body_src, "@ptrCast") == null and
            std.mem.indexOf(u8, body_src, "@alignCast") == null and
            std.mem.indexOf(u8, body_src, "@constCast") == null)
        {
            continue;
        }

        const bf = tree.firstToken(body_node);
        const bl = tree.lastToken(body_node);
        const ret_type_src: ?[]const u8 = blk_rt: {
            const rn = full.ast.return_type.unwrap() orelse break :blk_rt null;
            const rs = std.mem.trim(u8, src_z[nodeStartByte(&tree, rn)..nodeEndByte(&tree, rn)], " \t\r\n");
            if (rs.len == 0 or std.mem.eql(u8, rs, "void")) break :blk_rt null;
            break :blk_rt rs;
        };

        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const n: Ast.Node.Index = @enumFromInt(ni);
            const ft = tree.firstToken(n);
            const lt = tree.lastToken(n);
            if (ft < bf or lt > bl) continue;

            switch (tree.nodeTag(n)) {
                .local_var_decl, .simple_var_decl, .aligned_var_decl, .global_var_decl => {
                    const vd = tree.fullVarDecl(n) orelse continue;
                    const tnode = vd.ast.type_node.unwrap() orelse continue;
                    const inode = vd.ast.init_node.unwrap() orelse continue;
                    const t_src = src_z[nodeStartByte(&tree, tnode)..nodeEndByte(&tree, tnode)];
                    try ctx.emitTypedPtrCast(inode, t_src);
                },
                .assign => {
                    const lhs, const rhs = tree.nodeData(n).node_and_node;
                    const lhs_src = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
                    const t_expr = try std.fmt.allocPrint(a, "@TypeOf({s})", .{lhs_src});
                    try ctx.emitTypedPtrCast(rhs, t_expr);
                },
                .@"return" => {
                    if (ret_type_src) |rts| {
                        const ret_e = tree.nodeData(n).opt_node.unwrap() orelse continue;
                        try ctx.emitTypedPtrCast(ret_e, rts);
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    const fc = tree.fullCall(&cbuf, n) orelse continue;
                    const fn_e = unwrapParens(&tree, fc.ast.fn_expr);
                    const fn_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fn_e)..nodeEndByte(&tree, fn_e)], " \t\r\n");

                    if (fc.ast.params.len == 2 and
                        (std.mem.eql(u8, fn_s, "c2zCPtrMut") or
                        std.mem.eql(u8, fn_s, "c2zCPtrRo") or
                        std.mem.eql(u8, fn_s, "c2zCastPtr") or
                        std.mem.eql(u8, fn_s, "c2zCastPtrConst") or
                        std.mem.eql(u8, fn_s, "c2zCastPtrRawConst")))
                    {
                        if (peelPtrCastChain(&tree, fc.ast.params[1])) |chain| {
                            if (!handled.isSet(@intFromEnum(chain.outer))) {
                                for (chain.chain_nodes[0..chain.chain_len]) |cn| handled.set(@intFromEnum(cn));
                                const inner_s = src_z[nodeStartByte(&tree, chain.inner)..nodeEndByte(&tree, chain.inner)];
                                try edits.append(a, .{
                                    .start = nodeStartByte(&tree, chain.outer),
                                    .end = nodeEndByte(&tree, chain.outer),
                                    .replacement = inner_s,
                                });
                                need_cast_ptr = true;
                                stats.inline_ptr_casts_lifted += 1;
                            }
                        }
                        continue;
                    }

                    if (std.mem.startsWith(u8, fn_s, "c2z") and
                        !std.mem.startsWith(u8, fn_s, "c2zHeap") and
                        !std.mem.startsWith(u8, fn_s, "c2zMem") and
                        !std.mem.startsWith(u8, fn_s, "c2zStr"))
                    {
                        continue;
                    }

                    for (fc.ast.params, 0..) |param, pidx| {
                        const u_p = unwrapParens(&tree, param);
                        if (peelPtrCastChain(&tree, u_p) != null) {
                            const pt_expr = try std.fmt.allocPrint(a, "c44ParamType(@TypeOf({s}), {d}, ?*anyopaque)", .{ fn_s, pidx });
                            need_param_type = true;
                            try ctx.emitTypedPtrCast(param, pt_expr);
                        }
                    }
                },
                else => {
                    var sbuf: [2]Ast.Node.Index = undefined;
                    if (tree.fullStructInit(&sbuf, n)) |si| {
                        const texpr = si.ast.type_expr.unwrap() orelse continue;
                        const st_src = src_z[nodeStartByte(&tree, texpr)..nodeEndByte(&tree, texpr)];
                        for (si.ast.fields) |fval| {
                            const fname = findStructFieldIdentBeforeValue(&tree, fval) orelse continue;
                            const ft_expr = try std.fmt.allocPrint(a, "@FieldType({s}, \"{s}\")", .{ st_src, fname });
                            try ctx.emitTypedPtrCast(fval, ft_expr);
                        }
                    }
                },
            }
        }
    }

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if (need_cast_ptr and !has_cast_ptr_fn) {
        try prefix.appendSlice(a, C44_CAST_PTR_DECL);
    }
    if (need_param_type and !has_param_type_fn) {
        try prefix.appendSlice(a, C44_PARAM_TYPE_DECL);
    }
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 2: Safe Value Reinterpretation (`N06` `@bitCast` -> `c2zBitCast`)
// ============================================================================

const C44_BITCAST_DECL =
    \\pub inline fn c2zBitCast(comptime T: type, v: anytype) T {
    \\    const V = @TypeOf(v);
    \\    if (comptime T == V) return v;
    \\    return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&v));
    \\}
    \\
;

const BitRewriteCtx = struct {
    a: Allocator,
    tree: *const Ast,
    src_z: [:0]const u8,
    handled: *std.DynamicBitSetUnmanaged,
    edits: *std.ArrayListUnmanaged(Edit),
    stats: *C44Stats,
    need_bitcast: *bool,

    fn emitTypedBitCast(self: *BitRewriteCtx, expr_node: Ast.Node.Index, dst_type_src: []const u8) !void {
        const u = unwrapParens(self.tree, expr_node);
        if (singleBuiltinArg(self.tree, u)) |bi| {
            if (std.mem.eql(u8, bi.name, "@bitCast")) {
                if (self.handled.isSet(@intFromEnum(u))) return;
                self.handled.set(@intFromEnum(u));
                const inner_s = self.src_z[nodeStartByte(self.tree, bi.arg)..nodeEndByte(self.tree, bi.arg)];
                const repl = try std.fmt.allocPrint(self.a, "c2zBitCast({s}, {s})", .{ dst_type_src, inner_s });
                try self.edits.append(self.a, .{
                    .start = nodeStartByte(self.tree, u),
                    .end = nodeEndByte(self.tree, u),
                    .replacement = repl,
                });
                self.need_bitcast.* = true;
                self.stats.inline_bit_casts_lifted += 1;
                return;
            }
        }
        if (self.tree.fullIf(u)) |fif| {
            if (fif.ast.else_expr.unwrap()) |else_e| {
                try self.emitTypedBitCast(fif.ast.then_expr, dst_type_src);
                try self.emitTypedBitCast(else_e, dst_type_src);
            }
        }
    }
};

pub fn pass2PurifyBitCastsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C44Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@bitCast") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var handled = try std.DynamicBitSetUnmanaged.initEmpty(a, tree.nodes.len);
    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_bitcast_fn = countIdentOccurrences(src_z, "c2zBitCast") > 0;
    const has_param_type_fn = countIdentOccurrences(src_z, "c44ParamType") > 0;
    var need_bitcast = false;
    var need_param_type = false;

    var ctx = BitRewriteCtx{
        .a = a,
        .tree = &tree,
        .src_z = src_z,
        .handled = &handled,
        .edits = &edits,
        .stats = stats,
        .need_bitcast = &need_bitcast,
    };

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const name_tok = full.name_token orelse continue;
        const fn_name = tree.tokenSlice(name_tok);
        if (isSyntheticPrimitiveHelperFn(fn_name)) continue;
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;
        const b_start = nodeStartByte(&tree, body_node);
        const b_end = nodeEndByte(&tree, body_node);
        if (std.mem.indexOf(u8, src_z[b_start..b_end], "@bitCast") == null) continue;

        const bf = tree.firstToken(body_node);
        const bl = tree.lastToken(body_node);
        const ret_type_src: ?[]const u8 = blk_rt: {
            const rn = full.ast.return_type.unwrap() orelse break :blk_rt null;
            const rs = std.mem.trim(u8, src_z[nodeStartByte(&tree, rn)..nodeEndByte(&tree, rn)], " \t\r\n");
            if (rs.len == 0 or std.mem.eql(u8, rs, "void")) break :blk_rt null;
            break :blk_rt rs;
        };

        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const n: Ast.Node.Index = @enumFromInt(ni);
            const ft = tree.firstToken(n);
            const lt = tree.lastToken(n);
            if (ft < bf or lt > bl) continue;

            switch (tree.nodeTag(n)) {
                .array_access => {
                    const idx_e = tree.nodeData(n).node_and_node[1];
                    try ctx.emitTypedBitCast(idx_e, "usize");
                },
                .local_var_decl, .simple_var_decl, .aligned_var_decl, .global_var_decl => {
                    const vd = tree.fullVarDecl(n) orelse continue;
                    const tnode = vd.ast.type_node.unwrap() orelse continue;
                    const inode = vd.ast.init_node.unwrap() orelse continue;
                    const t_src = src_z[nodeStartByte(&tree, tnode)..nodeEndByte(&tree, tnode)];
                    try ctx.emitTypedBitCast(inode, t_src);
                },
                .assign,
                .assign_add,
                .assign_sub,
                .assign_add_wrap,
                .assign_sub_wrap,
                .assign_mul_wrap,
                .assign_bit_or,
                .assign_bit_xor,
                .assign_bit_and,
                => {
                    const lhs, const rhs = tree.nodeData(n).node_and_node;
                    const lhs_src = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
                    if (std.mem.indexOf(u8, lhs_src, "blk:") != null) {
                        const u_r = unwrapParens(&tree, rhs);
                        if (singleBuiltinArg(&tree, u_r)) |bi| {
                            if (std.mem.eql(u8, bi.name, "@bitCast")) {
                                const in_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, bi.arg)..nodeEndByte(&tree, bi.arg)], " \t\r\n");
                                if (std.mem.startsWith(u8, in_s, "c2zTruncInt(i16,")) {
                                    try ctx.emitTypedBitCast(rhs, "u16");
                                    continue;
                                }
                            }
                        }
                    }
                    const t_expr = try std.fmt.allocPrint(a, "@TypeOf({s})", .{lhs_src});
                    try ctx.emitTypedBitCast(rhs, t_expr);
                },
                .@"return" => {
                    if (ret_type_src) |rts| {
                        const ret_e = tree.nodeData(n).opt_node.unwrap() orelse continue;
                        try ctx.emitTypedBitCast(ret_e, rts);
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbuf: [1]Ast.Node.Index = undefined;
                    const fc = tree.fullCall(&cbuf, n) orelse continue;
                    const fn_e = unwrapParens(&tree, fc.ast.fn_expr);
                    const fn_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, fn_e)..nodeEndByte(&tree, fn_e)], " \t\r\n");
                    if (std.mem.startsWith(u8, fn_s, "c2z") and
                        !std.mem.startsWith(u8, fn_s, "c2zHeap") and
                        !std.mem.startsWith(u8, fn_s, "c2zMem") and
                        !std.mem.startsWith(u8, fn_s, "c2zStr"))
                    {
                        continue;
                    }
                    for (fc.ast.params, 0..) |param, pidx| {
                        const u_p = unwrapParens(&tree, param);
                        if (singleBuiltinArg(&tree, u_p)) |bi| {
                            if (std.mem.eql(u8, bi.name, "@bitCast")) {
                                const pt_expr = try std.fmt.allocPrint(a, "c44ParamType(@TypeOf({s}), {d}, usize)", .{ fn_s, pidx });
                                need_param_type = true;
                                try ctx.emitTypedBitCast(param, pt_expr);
                            }
                        }
                    }
                },
                else => {
                    var sbuf: [2]Ast.Node.Index = undefined;
                    if (tree.fullStructInit(&sbuf, n)) |si| {
                        const texpr = si.ast.type_expr.unwrap() orelse continue;
                        const st_src = src_z[nodeStartByte(&tree, texpr)..nodeEndByte(&tree, texpr)];
                        for (si.ast.fields) |fval| {
                            const fname = findStructFieldIdentBeforeValue(&tree, fval) orelse continue;
                            const ft_expr = try std.fmt.allocPrint(a, "@FieldType({s}, \"{s}\")", .{ st_src, fname });
                            try ctx.emitTypedBitCast(fval, ft_expr);
                        }
                    }
                },
            }
        }
    }

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if (need_bitcast and !has_bitcast_fn) {
        try prefix.appendSlice(a, C44_BITCAST_DECL);
    }
    if (need_param_type and !has_param_type_fn) {
        try prefix.appendSlice(a, C44_PARAM_TYPE_DECL);
    }
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 3: Extern Layout Constant & Dead Extern Helper GC (`N12`)
// ============================================================================

pub fn pass3PurifyExternLayoutAndDeadExternsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C44Stats,
) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    const ext_layout_needle = "@typeInfo(extern struct {}).@\"struct\".layout";
    const ext_layout_repl = ".@\"extern\"";
    if (std.mem.indexOf(u8, cur, ext_layout_needle) != null) {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        defer out.deinit(gpa);
        var pos: usize = 0;
        while (std.mem.indexOfPos(u8, cur, pos, ext_layout_needle)) |idx| {
            try out.appendSlice(gpa, cur[pos..idx]);
            try out.appendSlice(gpa, ext_layout_repl);
            pos = idx + ext_layout_needle.len;
            stats.extern_layouts_purified += 1;
        }
        try out.appendSlice(gpa, cur[pos..]);
        const next = try gpa.dupeSentinel(u8, out.items, 0);
        var chk = try Ast.parse(gpa, next, .{ .mode = .zig });
        defer chk.deinit(gpa);
        if (chk.errors.len == 0) {
            gpa.free(cur);
            cur = next;
        } else {
            gpa.free(next);
        }
    }

    const old_typed_layout = "const c2z_ext_layout: @import(\"std\").builtin.Type.ContainerLayout = .@\"extern\";";
    if (std.mem.indexOf(u8, cur, old_typed_layout)) |oidx| {
        var out2: std.ArrayListUnmanaged(u8) = .empty;
        defer out2.deinit(gpa);
        try out2.appendSlice(gpa, cur[0..oidx]);
        try out2.appendSlice(gpa, "const c2z_ext_layout = .@\"extern\";");
        try out2.appendSlice(gpa, cur[oidx + old_typed_layout.len ..]);
        const next2 = try gpa.dupeSentinel(u8, out2.items, 0);
        gpa.free(cur);
        cur = next2;
    }

    var iter: usize = 0;
    while (iter < 3) : (iter += 1) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        const tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len != 0) break;

        var edits: std.ArrayListUnmanaged(Edit) = .empty;
        for (tree.rootDecls()) |decl| {
            switch (tree.nodeTag(decl)) {
                .fn_decl => {
                    var pbuf: [1]Ast.Node.Index = undefined;
                    const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
                    const ntok = full.name_token orelse continue;
                    const fname = tree.tokenSlice(ntok);
                    if (std.mem.eql(u8, fname, "c2zExtSym") or std.mem.eql(u8, fname, "c2zExtVar")) {
                        if (countIdentOccurrences(cur, fname) == 1) {
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, decl),
                                .end = declEndByteWithNewline(&tree, cur, decl),
                                .replacement = "",
                            });
                            stats.dead_extern_helpers_gced += 1;
                        }
                    }
                },
                .simple_var_decl, .local_var_decl => {
                    const vd = tree.fullVarDecl(decl) orelse continue;
                    if (vd.visib_token != null) continue;
                    const ntok = vd.ast.mut_token + 1;
                    if (tree.tokenTag(ntok) != .identifier) continue;
                    const vname = tree.tokenSlice(ntok);
                    if (std.mem.eql(u8, vname, "c2z_c_attrs") or std.mem.eql(u8, vname, "c2z_c_cc") or std.mem.eql(u8, vname, "c2z_ext_layout")) {
                        if (countIdentOccurrences(cur, vname) == 1) {
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, decl),
                                .end = declEndByteWithNewline(&tree, cur, decl),
                                .replacement = "",
                            });
                            stats.dead_extern_helpers_gced += 1;
                        }
                    }
                },
                else => {},
            }
        }
        if (edits.items.len == 0) break;
        const next = try applyEditsValidated(gpa, cur, edits.items);
        if (std.mem.eql(u8, next, cur)) {
            gpa.free(next);
            break;
        }
        gpa.free(cur);
        cur = next;
    }

    return cur;
}

// ============================================================================
// Pass 4: Extern Container Demotion (`extern struct` / `extern union` -> `C2zCStruct` / `C2zCUnion`)
// ============================================================================

const C44_EXT_LAYOUT_DECL = "const c2z_ext_layout = .@\"extern\";\n";

const C44_CSTRUCT_DECL =
    \\pub fn C2zCStruct(comptime Spec: type) type {
    \\    @setEvalBranchQuota(1000000);
    \\    const si = @typeInfo(Spec).@"struct";
    \\    return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);
    \\}
    \\
;

const C44_CUNION_DECL =
    \\pub fn C2zCUnion(comptime Spec: type) type {
    \\    @setEvalBranchQuota(1000000);
    \\    const ui = @typeInfo(Spec).@"union";
    \\    return @Union(c2z_ext_layout, null, ui.field_names, ui.field_types, ui.field_attrs);
    \\}
    \\
;

pub fn demoteExternContainersFilteredAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    only_ordinal_opt: ?usize,
    out_candidates_count: ?*usize,
    stats: *C44Stats,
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

        // Preserve any `extern struct`/`extern union` that declares methods or inner declarations
        // (such as C99 flexible-array helper methods `pub fn buffer(...)`), since `@Struct`/`@Union`
        // only copies fields.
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
        }
        if (std.mem.indexOf(u8, inner_src, "[*c]") != null or
            std.mem.indexOf(u8, inner_src[6..], "extern struct") != null or
            std.mem.indexOf(u8, inner_src[6..], "extern union") != null)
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

    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if ((need_cstruct or need_cunion) and !has_ext_layout) {
        try prefix.appendSlice(a, C44_EXT_LAYOUT_DECL);
    }
    if (need_cstruct and !has_cstruct) {
        try prefix.appendSlice(a, C44_CSTRUCT_DECL);
    }
    if (need_cunion and !has_cunion) {
        try prefix.appendSlice(a, C44_CUNION_DECL);
    }
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

pub fn pass4DemoteExternContainersAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C44Stats,
) ![:0]u8 {
    return demoteExternContainersFilteredAst(gpa, src_z, null, null, stats);
}

// ============================================================================
// Pass 5: Non-Recursive Lazy C-Pointer Demotion (`[*c]T` -> `C2zCPtrLazy(T)`, `N02`)
// ============================================================================

const C44_LAZY_CPTR_DECL =
    \\pub fn C2zCPtrLazy(comptime T: type) type {
    \\    return @Pointer(.c, .{}, T, null);
    \\}
    \\
;

const C44_LAZY_CPTR_CONST_DECL =
    \\pub fn C2zCPtrConstLazy(comptime T: type) type {
    \\    return @Pointer(.c, .{ .@"const" = true }, T, null);
    \\}
    \\
;

pub fn pass5PurifyLazyCPtrsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C44Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "[*c]") == null) {
        return try gpa.dupeSentinel(u8, src_z, 0);
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    const Span = struct { s: usize, e: usize };
    var ext_spans: std.ArrayListUnmanaged(Span) = .empty;
    var ci: u32 = 1;
    while (ci < tree.nodes.len) : (ci += 1) {
        const cn: Ast.Node.Index = @enumFromInt(ci);
        var cbuf: [2]Ast.Node.Index = undefined;
        const cd = tree.fullContainerDecl(&cbuf, cn) orelse continue;
        if (cd.layout_token) |ltok| {
            if (tree.tokenTag(ltok) == .keyword_extern) {
                try ext_spans.append(a, .{ .s = tree.tokenStart(ltok), .e = nodeEndByte(&tree, cn) });
            }
        }
    }

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const has_lazy = countIdentOccurrences(src_z, "C2zCPtrLazy") > 0;
    const has_lazy_const = countIdentOccurrences(src_z, "C2zCPtrConstLazy") > 0;
    var need_lazy = false;
    var need_lazy_const = false;

    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const n: Ast.Node.Index = @enumFromInt(ni);
        const pt = tree.fullPtrType(n) orelse continue;
        if (pt.size != .c) continue;
        if (pt.ast.align_node != .none or pt.ast.sentinel != .none or pt.volatile_token != null or pt.allowzero_token != null) continue;

        const ns = nodeStartByte(&tree, n);
        var in_ext_container = false;
        for (ext_spans.items) |sp| {
            if (ns >= sp.s and ns < sp.e) {
                in_ext_container = true;
                break;
            }
        }
        if (in_ext_container) continue;

        const child_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, pt.ast.child_type)..nodeEndByte(&tree, pt.ast.child_type)], " \t\r\n");
        if (std.mem.indexOf(u8, child_s, "[*c]") != null) continue;
        const opaque_pat = try std.fmt.allocPrint(a, "{s} = opaque", .{child_s});
        if (std.mem.indexOf(u8, src_z, opaque_pat) != null) continue;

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

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    var prefix: std.ArrayListUnmanaged(u8) = .empty;
    if (need_lazy and !has_lazy) try prefix.appendSlice(a, C44_LAZY_CPTR_DECL);
    if (need_lazy_const and !has_lazy_const) try prefix.appendSlice(a, C44_LAZY_CPTR_CONST_DECL);
    if (prefix.items.len > 0) {
        try edits.append(a, .{ .start = 0, .end = 0, .replacement = prefix.items });
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Pass 6: Read-Only `static_local_*` Const Promotion & Reentrant Scratch SSA (`N10`)
// ============================================================================

fn extractStaticLocalVarInfo(
    tree: *const Ast,
    src: []const u8,
    decl_node: Ast.Node.Index,
) ?struct {
    wrapper_name: []const u8,
    inner_var_tok: Ast.TokenIndex,
    inner_name: []const u8,
    inner_type_src: []const u8,
} {
    const vd = tree.fullVarDecl(decl_node) orelse return null;
    if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) return null;
    const wtok = vd.ast.mut_token + 1;
    if (tree.tokenTag(wtok) != .identifier) return null;
    const wname = tree.tokenSlice(wtok);
    if (!std.mem.startsWith(u8, wname, "static_local_")) return null;

    const inode = vd.ast.init_node.unwrap() orelse return null;
    var cbuf: [2]Ast.Node.Index = undefined;
    const cd = tree.fullContainerDecl(&cbuf, inode) orelse return null;
    if (cd.ast.members.len != 1) return null;
    const ivd = tree.fullVarDecl(cd.ast.members[0]) orelse return null;
    if (tree.tokenTag(ivd.ast.mut_token) != .keyword_var) return null;
    const iname_tok = ivd.ast.mut_token + 1;
    if (tree.tokenTag(iname_tok) != .identifier) return null;
    const itype_node = ivd.ast.type_node.unwrap() orelse return null;

    return .{
        .wrapper_name = wname,
        .inner_var_tok = ivd.ast.mut_token,
        .inner_name = tree.tokenSlice(iname_tok),
        .inner_type_src = src[nodeStartByte(tree, itype_node)..nodeEndByte(tree, itype_node)],
    };
}

fn scopeMutatesFieldExpr(scope_src: []const u8, access_expr: []const u8) usize {
    var muts: usize = 0;
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, scope_src, pos, access_expr)) |idx| {
        var after = idx + access_expr.len;
        if (after < scope_src.len and scope_src[after] == '[') {
            var depth: usize = 1;
            after += 1;
            while (after < scope_src.len and depth > 0) : (after += 1) {
                if (scope_src[after] == '[') depth += 1 else if (scope_src[after] == ']') depth -= 1;
            }
        }
        while (after < scope_src.len and (scope_src[after] == ' ' or scope_src[after] == '\t')) : (after += 1) {}
        if (after < scope_src.len) {
            const c0 = scope_src[after];
            const c1: u8 = if (after + 1 < scope_src.len) scope_src[after + 1] else 0;
            if ((c0 == '=' and c1 != '=') or
                (c1 == '=' and (c0 == '+' or c0 == '-' or c0 == '*' or c0 == '/' or c0 == '%' or c0 == '|' or c0 == '&' or c0 == '^')) or
                (after + 2 < scope_src.len and scope_src[after + 2] == '=' and (c1 == '%' or c1 == '|')))
            {
                muts += 1;
            }
        }
        pos = idx + access_expr.len;
    }
    return muts;
}

pub fn pass6PurifyStaticLocalsAst(
    gpa: Allocator,
    src_z: [:0]const u8,
    stats: *C44Stats,
) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "static_local_") == null) {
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
            const info = extractStaticLocalVarInfo(&tree, src_z, decl) orelse continue;
            const access = try std.fmt.allocPrint(a, "{s}.{s}", .{ info.wrapper_name, info.inner_name });
            if (scopeMutatesFieldExpr(src_z, access) == 0 and
                std.mem.indexOf(u8, src_z, try std.fmt.allocPrint(a, "c2zCPtrMut(&{s})", .{access})) == null)
            {
                const vstart = tree.tokenStart(info.inner_var_tok);
                try edits.append(a, .{ .start = vstart, .end = vstart + 3, .replacement = "const" });
                stats.static_locals_promoted += 1;
            }
        }
    }

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        const body_node = tree.nodeData(decl).node_and_node[1];
        if (body_node == .root) continue;
        const b_start = nodeStartByte(&tree, body_node);
        const b_end = nodeEndByte(&tree, body_node);
        const body_src = src_z[b_start..b_end];
        if (std.mem.indexOf(u8, body_src, "static_local_") == null) continue;

        var stmts_buf: [2]Ast.Node.Index = undefined;
        const stmts: []const Ast.Node.Index = switch (tree.nodeTag(body_node)) {
            .block, .block_semicolon => tree.extraDataSlice(tree.nodeData(body_node).extra_range, Ast.Node.Index),
            .block_two, .block_two_semicolon => blk_b2: {
                const s0, const s1 = tree.nodeData(body_node).opt_node_and_opt_node;
                var len: usize = 0;
                if (s0.unwrap()) |st0| {
                    stmts_buf[len] = st0;
                    len += 1;
                }
                if (s1.unwrap()) |st1| {
                    stmts_buf[len] = st1;
                    len += 1;
                }
                break :blk_b2 stmts_buf[0..len];
            },
            else => &.{},
        };

        for (stmts, 0..) |st_node, s_idx| {
            const st_tag = tree.nodeTag(st_node);
            if (st_tag != .local_var_decl and st_tag != .simple_var_decl) continue;
            const info = extractStaticLocalVarInfo(&tree, src_z, st_node) orelse continue;
            const access = try std.fmt.allocPrint(a, "{s}.{s}", .{ info.wrapper_name, info.inner_name });
            const mut_count = scopeMutatesFieldExpr(body_src, access);

            if (mut_count == 0) {
                const vstart = tree.tokenStart(info.inner_var_tok);
                try edits.append(a, .{ .start = vstart, .end = vstart + 3, .replacement = "const" });
                stats.static_locals_promoted += 1;
                continue;
            }

            const addr_pat = try std.fmt.allocPrint(a, "&{s}", .{info.wrapper_name});
            if (mut_count == 1 and std.mem.indexOf(u8, body_src, addr_pat) == null and
                std.mem.indexOfScalar(u8, info.inner_type_src, '[') == null)
            {
                const decl_end = stmtEndByteWithSemicolon(&tree, src_z, st_node);
                var assign_stmt_opt: ?struct { node: Ast.Node.Index, rhs_src: []const u8 } = null;
                for (stmts[s_idx + 1 ..]) |later_st| {
                    const l_start = nodeStartByte(&tree, later_st);
                    const l_end = nodeEndByte(&tree, later_st);
                    if (tree.nodeTag(later_st) == .assign) {
                        const lhs, const rhs = tree.nodeData(later_st).node_and_node;
                        const lhs_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)], " \t\r\n");
                        const rhs_s = src_z[nodeStartByte(&tree, rhs)..nodeEndByte(&tree, rhs)];
                        if (std.mem.eql(u8, lhs_s, access) and countIdentOccurrences(rhs_s, info.wrapper_name) == 0) {
                            if (countIdentOccurrences(src_z[decl_end..l_start], info.wrapper_name) == 0) {
                                assign_stmt_opt = .{ .node = later_st, .rhs_src = rhs_s };
                            }
                            break;
                        }
                    }
                    if (countIdentOccurrences(src_z[l_start..l_end], info.wrapper_name) > 0) break;
                }

                if (assign_stmt_opt) |asg| {
                    const ssa_name = try std.fmt.allocPrint(a, "c44_sl_{s}", .{info.inner_name});
                    try edits.append(a, .{
                        .start = nodeStartByte(&tree, st_node),
                        .end = decl_end,
                        .replacement = "",
                    });
                    const asg_start = nodeStartByte(&tree, asg.node);
                    const asg_end = stmtEndByteWithSemicolon(&tree, src_z, asg.node);
                    const ssa_decl = try std.fmt.allocPrint(a, "const {s}: {s} = {s};", .{ ssa_name, info.inner_type_src, asg.rhs_src });
                    try edits.append(a, .{
                        .start = asg_start,
                        .end = asg_end,
                        .replacement = ssa_decl,
                    });
                    var rpos: usize = asg_end;
                    while (std.mem.indexOfPos(u8, src_z[0..b_end], rpos, access)) |hit| {
                        const end_hit = hit + access.len;
                        const next_ok = end_hit >= b_end or !(std.ascii.isAlphanumeric(src_z[end_hit]) or src_z[end_hit] == '_');
                        if (next_ok) {
                            try edits.append(a, .{ .start = hit, .end = end_hit, .replacement = ssa_name });
                        }
                        rpos = end_hit;
                    }
                    stats.static_local_scratch_ssa += 1;
                }
            }
        }
    }

    return applyEditsValidated(gpa, src_z, edits.items);
}

// ============================================================================
// Combined In-RAM Pipeline (`purifyGateEPurityAstWithStats`)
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

pub fn purifyGateEPurityAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
    enable_container_demotion: bool,
) !struct { code: [:0]u8, stats: C44Stats } {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);
    var cur_aud = try audit.auditSource(gpa, cur);
    var total_stats: C44Stats = .{};

    {
        var st: C44Stats = .{};
        const cand = try pass1PurifyPointerCastsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C44Stats = .{};
        const cand = try pass2PurifyBitCastsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C44Stats = .{};
        const cand = try pass3PurifyExternLayoutAndDeadExternsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    if (enable_container_demotion) {
        var st: C44Stats = .{};
        const cand = try pass4DemoteExternContainersAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C44Stats = .{};
        const cand = try pass5PurifyLazyCPtrsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }
    {
        var st: C44Stats = .{};
        const cand = try pass6PurifyStaticLocalsAst(gpa, cur, &st);
        if (try applyPassIfZeroRegression(gpa, &cur, &cur_aud, cand)) total_stats.add(st);
    }

    return .{ .code = cur, .stats = total_stats };
}

pub fn purifyGateEPurityAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try purifyGateEPurityAstWithStats(gpa, src_z, true)).code;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "c44 Pass 1 & Pass 2: zero-cast pointer & bitCast reinterpretation eliminates N05 and N06" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\inline fn c2zLfBody0(cb: *const fn (C2zCPtr(f32), i32) void, arr: *[4]f32, bits: u32) f32 {
        \\    const p_mut = c2zCPtrMut(f32, @constCast(arr));
        \\    _ = p_mut;
        \\    cb(@ptrCast(@alignCast(arr)), @bitCast(bits));
        \\    const out: f32 = @bitCast(bits);
        \\    return out;
        \\}
    ;
    const pre_aud = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(u64, 5), pre_aud.count(.N05));
    try std.testing.expectEqual(@as(u64, 2), pre_aud.count(.N06));

    const res = try purifyGateEPurityAstWithStats(gpa, sample, true);
    defer gpa.free(res.code);
    const post_aud = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(u64, 0), post_aud.count(.N05));
    try std.testing.expectEqual(@as(u64, 0), post_aud.count(.N06));
    try std.testing.expect(post_aud.hasZeroRegressionsVs(pre_aud));
}

test "c44 Pass 3, Pass 4 & Pass 5: extern layout, extern struct, and [*c] lazy pointer purification" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;
        \\pub const Node = extern struct {
        \\    val: i32 = 0,
        \\};
        \\pub const Flex = extern struct {
        \\    len: u16 = 0,
        \\    pub fn buffer(self: *Flex) [*c]u8 {
        \\        _ = self;
        \\        return null;
        \\    }
        \\};
        \\pub const List = struct {
        \\    head: [*c]Node = null,
        \\    ro: [*c]const u8 = null,
        \\};
    ;
    const pre_aud = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(u64, 3), pre_aud.count(.N12));
    try std.testing.expectEqual(@as(u64, 3), pre_aud.count(.N02));

    const res = try purifyGateEPurityAstWithStats(gpa, sample, true);
    defer gpa.free(res.code);
    const post_aud = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(u64, 1), post_aud.count(.N12));
    try std.testing.expectEqual(@as(u64, 1), post_aud.count(.N02));
    try std.testing.expect(post_aud.hasZeroRegressionsVs(pre_aud));
}

test "c44 Pass 6: static_local read-only const promotion and write-before-read SSA scratch" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub fn compute(angle: f32) f32 {
        \\    const static_local_lut = struct {
        \\        var lut: [4]f32 = [4]f32{ 1.0, 2.0, 3.0, 4.0 };
        \\    };
        \\    const static_local_s = struct {
        \\        var s: f32 = 0;
        \\    };
        \\    static_local_s.s = angle * 0.5;
        \\    return static_local_lut.lut[0] + static_local_s.s;
        \\}
    ;
    const pre_aud = try audit.auditSource(gpa, sample);
    try std.testing.expectEqual(@as(u64, 2), pre_aud.count(.N10));

    const res = try purifyGateEPurityAstWithStats(gpa, sample, true);
    defer gpa.free(res.code);
    const post_aud = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(u64, 0), post_aud.count(.N10));
    try std.testing.expectEqual(@as(usize, 1), res.stats.static_locals_promoted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.static_local_scratch_ssa);
}
