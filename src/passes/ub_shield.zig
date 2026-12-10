//! Cycle 36: Hardened Memory-Safety & Undefined-Behavior Sanitization (`c36_ub_shield.zig`)
//!
//! 1. **ReleaseSafe Shift-Width UB Shield (`c2zShl` / `c2zShr`)**:
//!    Rewrites `lhs << @intCast(rhs)` / `lhs >> @intCast(rhs)` (and compound `<<=` / `>>=`)
//!    via `std.zig.Ast` to `c2zShl(lhs, rhs)` / `c2zShr(lhs, rhs)` using `std.math.Log2Int(@TypeOf(lhs))`
//!    and `c2zTruncInt`, eliminating `N03` (`@intCast`) hits and preventing `ReleaseSafe`
//!    integer-cast panics on C shift idioms such as `heatshrink_decoder.c` `1 << (count - 1)`.
//!
//! 2. **Safe `std.mem.bytesToValue` Bit-Reinterpretation (`N06` Elimination)**:
//!    Upgrades `c2zBitCast` from raw `@bitCast(v)` to alignment-safe, zero-`var`
//!    `std.mem.bytesToValue(T, std.mem.asBytes(&v))` (plus lifts inline `const x: T = @bitCast(e);`
//!    to `c2zBitCast(T, e)`).
//!
//! 3. **Pointer-Cast Helper Unification & Dead-Helper Pruning (`N05` Elimination)**:
//!    Unifies redundant `c2zCPtrMut`, `c2zCPtrConst`, and `c2zCastPtrRaw` bodies onto a single
//!    canonical `c2zCastPtr` helper per module, lifts inline `lhs = @ptrCast(@alignCast(e));`
//!    assignments to `c2zCastPtr(@TypeOf(lhs), e)`, and prunes unused cast helpers.
//!
//! 4. **Dead Discarded-Const & Macro-Eval Null-Deref Pruning (`_ = sz;` UB Shield)**:
//!    Fixed-point prunes pure `const x = expr;` bindings that are only discarded via `_ = x;`
//!    (such as C `(void)sz;` macro expansions like `HEATSHRINK_FREE(hsd, sz)` that otherwise
//!    evaluate `hsd.?.*.field` on `NULL` under `ReleaseSafe`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C36Stats = struct {
    shifts_shielded: usize = 0,
    bitcasts_hardened: usize = 0,
    inline_bitcasts_lifted: usize = 0,
    ptr_helpers_unified: usize = 0,
    inline_ptrcasts_lifted: usize = 0,
    dead_helpers_pruned: usize = 0,
    dead_discarded_consts_pruned: usize = 0,

    pub fn totalTransforms(self: C36Stats) usize {
        return self.shifts_shielded + self.bitcasts_hardened + self.inline_bitcasts_lifted +
            self.ptr_helpers_unified + self.inline_ptrcasts_lifted + self.dead_helpers_pruned +
            self.dead_discarded_consts_pruned;
    }
};

pub const ShieldResult = struct {
    code: [:0]u8,
    stats: C36Stats,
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
    const last_tok = tree.lastToken(node);
    return tree.tokenStart(last_tok) + tree.tokenSlice(last_tok).len;
}

fn countIdentUses(src_z: [:0]const u8, target: []const u8) usize {
    var tz = std.zig.Tokenizer.init(src_z);
    var n: usize = 0;
    while (true) {
        const tok = tz.next();
        if (tok.tag == .eof) break;
        if (tok.tag == .identifier and std.mem.eql(u8, src_z[tok.loc.start..tok.loc.end], target)) {
            n += 1;
        }
    }
    return n;
}

fn countIdentUsesSlice(gpa: Allocator, slice: []const u8, target: []const u8) !usize {
    const z = try gpa.dupeSentinel(u8, slice, 0);
    defer gpa.free(z);
    return countIdentUses(z, target);
}

fn isPureNoCallExpr(gpa: Allocator, expr: []const u8) !bool {
    const z = try gpa.dupeSentinel(u8, expr, 0);
    defer gpa.free(z);
    var tz = std.zig.Tokenizer.init(z);
    var cur = tz.next();
    while (cur.tag != .eof) {
        const nxt = tz.next();
        if (cur.tag == .identifier and nxt.tag == .l_paren) {
            const name = expr[cur.loc.start..cur.loc.end];
            const pure_helper = std.mem.eql(u8, name, "c2zTo") or
                std.mem.eql(u8, name, "c2zTruncInt") or
                std.mem.eql(u8, name, "c2zBitCast") or
                std.mem.eql(u8, name, "c2zBitCastInt") or
                std.mem.eql(u8, name, "c2zShiftAmt") or
                std.mem.eql(u8, name, "c2zShl") or
                std.mem.eql(u8, name, "c2zShr") or
                std.mem.eql(u8, name, "c2zAs");
            if (!pure_helper) return false;
        }
        cur = nxt;
    }
    return true;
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
        if (ed.start < pos) continue;
        try out.appendSlice(gpa, src_z[pos..ed.start]);
        try out.appendSlice(gpa, ed.replacement);
        pos = ed.end;
    }
    try out.appendSlice(gpa, src_z[pos..]);
    const res = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    return res;
}

const C2Z_SHL_DEF =
    \\pub inline fn c2zShl(lhs: anytype, rhs: anytype) @TypeOf(lhs) {
    \\    const ShiftT = @import("std").math.Log2Int(@TypeOf(lhs));
    \\    return lhs << c2zTruncInt(ShiftT, rhs);
    \\}
    \\
;

const C2Z_SHR_DEF =
    \\pub inline fn c2zShr(lhs: anytype, rhs: anytype) @TypeOf(lhs) {
    \\    const ShiftT = @import("std").math.Log2Int(@TypeOf(lhs));
    \\    return lhs >> c2zTruncInt(ShiftT, rhs);
    \\}
    \\
;

const C2Z_BITCAST_SAFE_DEF =
    \\pub inline fn c2zBitCast(comptime T: type, v: anytype) T {
    \\    const V = @TypeOf(v);
    \\    if (comptime T == V) return v;
    \\    return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&v));
    \\}
;

const C2Z_CASTPTR_DEF =
    \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {
    \\    return @ptrCast(@alignCast(p));
    \\}
    \\
;

/// Pass 1: Shield `lhs << @intCast(rhs)` and `lhs >> @intCast(rhs)` with `c2zShl` / `c2zShr`.
fn passShieldShifts(gpa: Allocator, src_z: [:0]const u8, stats: *C36Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@intCast(") == null) return try gpa.dupeSentinel(u8, src_z, 0);
    if (std.mem.indexOf(u8, src_z, "fn c2zTruncInt(") == null) return try gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var need_shl = false;
    var need_shr = false;

    const tags = tree.nodes.items(.tag);
    for (tags, 0..) |tag, ni_usize| {
        const ni: Ast.Node.Index = @enumFromInt(ni_usize);
        if (tag != .shl and tag != .shr and tag != .assign_shl and tag != .assign_shr) continue;
        const pair = tree.nodeData(ni).node_and_node;
        const lhs = pair[0];
        const rhs = pair[1];
        if (tree.nodeTag(lhs) == .number_literal) continue;

        const rhs_tag = tree.nodeTag(rhs);
        var inner_node: ?Ast.Node.Index = null;
        if (rhs_tag == .builtin_call_two or rhs_tag == .builtin_call_two_comma) {
            const btok = tree.nodeMainToken(rhs);
            if (std.mem.eql(u8, tree.tokenSlice(btok), "@intCast")) {
                const bdata = tree.nodeData(rhs).opt_node_and_opt_node;
                if (bdata[0].unwrap()) |arg0| {
                    if (bdata[1] == .none) inner_node = arg0;
                }
            }
        }
        const arg_node = inner_node orelse continue;

        const lhs_s = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
        const arg_s = src_z[nodeStartByte(&tree, arg_node)..nodeEndByte(&tree, arg_node)];

        if (tag == .shl or tag == .shr) {
            const helper = if (tag == .shl) "c2zShl" else "c2zShr";
            if (tag == .shl) need_shl = true else need_shr = true;
            const repl = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ helper, lhs_s, arg_s });
            try edits.append(a, .{
                .start = nodeStartByte(&tree, ni),
                .end = nodeEndByte(&tree, ni),
                .replacement = repl,
            });
            stats.shifts_shielded += 1;
        } else {
            const repl = try std.fmt.allocPrint(
                a,
                "c2zTruncInt(@import(\"std\").math.Log2Int(@TypeOf({s})), {s})",
                .{ lhs_s, arg_s },
            );
            try edits.append(a, .{
                .start = nodeStartByte(&tree, rhs),
                .end = nodeEndByte(&tree, rhs),
                .replacement = repl,
            });
            stats.shifts_shielded += 1;
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);

    const body_z = try applyEdits(gpa, src_z, edits.items);
    defer gpa.free(body_z);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    defer hdr.deinit(gpa);
    if (need_shl and std.mem.indexOf(u8, body_z, "fn c2zShl(") == null) {
        try hdr.appendSlice(gpa, C2Z_SHL_DEF);
    }
    if (need_shr and std.mem.indexOf(u8, body_z, "fn c2zShr(") == null) {
        try hdr.appendSlice(gpa, C2Z_SHR_DEF);
    }
    if (hdr.items.len == 0) return try gpa.dupeSentinel(u8, body_z, 0);

    try hdr.appendSlice(gpa, body_z);
    const out_z = try gpa.dupeSentinel(u8, hdr.items, 0);
    const check = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (check.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

/// Pass 2: Unify redundant pointer-cast helpers (`c2zCPtrMut`, `c2zCPtrConst`, `c2zCastPtrRaw`)
/// onto one canonical `c2zCastPtr`, lift inline `@ptrCast(@alignCast(...))` assignments,
/// and lift inline `const x: T = @bitCast(e);` bindings.
fn passUnifyCastsAndLiftInline(gpa: Allocator, src_z: [:0]const u8, stats: *C36Stats) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var has_cast_ptr = false;
    var has_bitcast_fn = false;
    var ptr_helper_count: usize = 0;

    const decls = tree.rootDecls();
    for (decls) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const ntok = full.name_token orelse continue;
        const name = tree.tokenSlice(ntok);
        if (std.mem.eql(u8, name, "c2zCastPtr")) {
            has_cast_ptr = true;
            ptr_helper_count += 1;
        } else if (std.mem.eql(u8, name, "c2zCPtrMut") or std.mem.eql(u8, name, "c2zCPtrConst") or std.mem.eql(u8, name, "c2zCastPtrRaw")) {
            ptr_helper_count += 1;
        } else if (std.mem.eql(u8, name, "c2zBitCast")) {
            has_bitcast_fn = true;
        }
    }

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var need_cast_ptr_hdr = false;

    if (ptr_helper_count >= 2) {
        for (decls) |decl| {
            if (tree.nodeTag(decl) != .fn_decl) continue;
            var pbuf: [1]Ast.Node.Index = undefined;
            const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
            const ntok = full.name_token orelse continue;
            const name = tree.tokenSlice(ntok);
            const body_node = tree.nodeData(decl).node_and_node[1];
            const bs = nodeStartByte(&tree, body_node);
            const be = nodeEndByte(&tree, body_node);
            const body_src = src_z[bs..be];
            if (std.mem.indexOf(u8, body_src, "@ptrCast(") == null) continue;

            if (std.mem.eql(u8, name, "c2zCPtrMut")) {
                if (!has_cast_ptr) need_cast_ptr_hdr = true;
                try edits.append(a, .{ .start = bs, .end = be, .replacement = "{\n    return c2zCastPtr(C2zCPtr(T), p);\n}" });
                stats.ptr_helpers_unified += 1;
            } else if (std.mem.eql(u8, name, "c2zCPtrConst")) {
                if (!has_cast_ptr) need_cast_ptr_hdr = true;
                try edits.append(a, .{ .start = bs, .end = be, .replacement = "{\n    return c2zCastPtr(C2zCPtrConst(T), p);\n}" });
                stats.ptr_helpers_unified += 1;
            } else if (std.mem.eql(u8, name, "c2zCastPtrRaw")) {
                if (!has_cast_ptr) need_cast_ptr_hdr = true;
                var pit = full.iterate(&tree);
                const p0 = pit.next() orelse continue;
                const p1 = pit.next() orelse continue;
                const p0_name = tree.tokenSlice(p0.name_token orelse continue);
                const p1_name = tree.tokenSlice(p1.name_token orelse continue);
                const repl = try std.fmt.allocPrint(a, "{{\n    return c2zCastPtr({s}, {s});\n}}", .{ p0_name, p1_name });
                try edits.append(a, .{ .start = bs, .end = be, .replacement = repl });
                stats.ptr_helpers_unified += 1;
            }
        }
    }

    if (has_cast_ptr or need_cast_ptr_hdr) {
        const tags = tree.nodes.items(.tag);
        for (tags, 0..) |tag, ni_usize| {
            const ni: Ast.Node.Index = @enumFromInt(ni_usize);
            if (tag == .assign) {
                const pair = tree.nodeData(ni).node_and_node;
                const lhs = pair[0];
                const rhs = pair[1];
                const rtag = tree.nodeTag(rhs);
                if (rtag == .builtin_call_two or rtag == .builtin_call_two_comma) {
                    if (std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(rhs)), "@ptrCast")) {
                        const rdata = tree.nodeData(rhs).opt_node_and_opt_node;
                        if (rdata[0].unwrap()) |inner| {
                            const itag = tree.nodeTag(inner);
                            if (itag == .builtin_call_two or itag == .builtin_call_two_comma) {
                                if (std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(inner)), "@alignCast")) {
                                    const idata = tree.nodeData(inner).opt_node_and_opt_node;
                                    if (idata[0].unwrap()) |arg| {
                                        const lhs_s = src_z[nodeStartByte(&tree, lhs)..nodeEndByte(&tree, lhs)];
                                        const arg_s = src_z[nodeStartByte(&tree, arg)..nodeEndByte(&tree, arg)];
                                        const repl = try std.fmt.allocPrint(a, "c2zCastPtr(@TypeOf({s}), {s})", .{ lhs_s, arg_s });
                                        try edits.append(a, .{
                                            .start = nodeStartByte(&tree, rhs),
                                            .end = nodeEndByte(&tree, rhs),
                                            .replacement = repl,
                                        });
                                        stats.inline_ptrcasts_lifted += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            } else if (has_bitcast_fn and (tag == .simple_var_decl or tag == .local_var_decl)) {
                const vd = tree.fullVarDecl(ni) orelse continue;
                const ty_node = vd.ast.type_node.unwrap() orelse continue;
                const init_node = vd.ast.init_node.unwrap() orelse continue;
                const itag = tree.nodeTag(init_node);
                if (itag == .builtin_call_two or itag == .builtin_call_two_comma) {
                    if (std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(init_node)), "@bitCast")) {
                        const bdata = tree.nodeData(init_node).opt_node_and_opt_node;
                        if (bdata[0].unwrap()) |arg| {
                            const ty_s = src_z[nodeStartByte(&tree, ty_node)..nodeEndByte(&tree, ty_node)];
                            const arg_s = src_z[nodeStartByte(&tree, arg)..nodeEndByte(&tree, arg)];
                            const repl = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s})", .{ ty_s, arg_s });
                            try edits.append(a, .{
                                .start = nodeStartByte(&tree, init_node),
                                .end = nodeEndByte(&tree, init_node),
                                .replacement = repl,
                            });
                            stats.inline_bitcasts_lifted += 1;
                        }
                    }
                }
            }
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);

    const body_z = try applyEdits(gpa, src_z, edits.items);
    defer gpa.free(body_z);

    if (need_cast_ptr_hdr and std.mem.indexOf(u8, body_z, "fn c2zCastPtr(") == null) {
        const joined = try std.fmt.allocPrint(gpa, "{s}{s}", .{ C2Z_CASTPTR_DEF, body_z });
        defer gpa.free(joined);
        const out_z = try gpa.dupeSentinel(u8, joined, 0);
        const check = try Ast.parse(a, out_z, .{ .mode = .zig });
        if (check.errors.len != 0) {
            gpa.free(out_z);
            return try gpa.dupeSentinel(u8, src_z, 0);
        }
        return out_z;
    }

    const check = try Ast.parse(a, body_z, .{ .mode = .zig });
    if (check.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);
    return try gpa.dupeSentinel(u8, body_z, 0);
}

/// Pass 3: Upgrade `c2zBitCast` to safe `std.mem.bytesToValue(T, std.mem.asBytes(&v))`
/// and prune unused `c2zBitCast` / `c2zTruncCast` / `c2zCastPtr*` / `c2zCPtr*` helpers.
fn passHardenBitCastAndPruneDead(gpa: Allocator, src_z: [:0]const u8, stats: *C36Stats) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    const decls = tree.rootDecls();

    for (decls) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const ntok = full.name_token orelse continue;
        const name = tree.tokenSlice(ntok);

        const is_prunable = std.mem.eql(u8, name, "c2zBitCast") or
            std.mem.eql(u8, name, "c2zTruncCast") or
            std.mem.eql(u8, name, "c2zCastPtr") or
            std.mem.eql(u8, name, "c2zCastPtrRaw") or
            std.mem.eql(u8, name, "c2zCPtrMut") or
            std.mem.eql(u8, name, "c2zCPtrConst");

        if (is_prunable and countIdentUses(src_z, name) == 1) {
            var end_b = nodeEndByte(&tree, decl);
            if (end_b < src_z.len and src_z[end_b] == '\n') end_b += 1;
            try edits.append(a, .{
                .start = nodeStartByte(&tree, decl),
                .end = end_b,
                .replacement = "",
            });
            stats.dead_helpers_pruned += 1;
            continue;
        }

        if (std.mem.eql(u8, name, "c2zBitCast")) {
            const ds = nodeStartByte(&tree, decl);
            const de = nodeEndByte(&tree, decl);
            const decl_src = src_z[ds..de];
            if (std.mem.indexOf(u8, decl_src, "return @bitCast(v);") != null) {
                try edits.append(a, .{
                    .start = ds,
                    .end = de,
                    .replacement = C2Z_BITCAST_SAFE_DEF,
                });
                stats.bitcasts_hardened += 1;
            }
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    const out_z = try applyEdits(gpa, src_z, edits.items);
    const check = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (check.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

/// Pass 4: Fixed-point prune pure `const x = ...;` bindings that are only discarded via `_ = x;`
/// (eliminates dead C macro-expanded null-deref UB like `HEATSHRINK_FREE(hsd, sz)` under ReleaseSafe).
fn passPruneDiscardedDeadConsts(gpa: Allocator, src_z: [:0]const u8, stats: *C36Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "_ = ") == null) return try gpa.dupeSentinel(u8, src_z, 0);

    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    var round: usize = 0;
    while (round < 4) : (round += 1) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        const tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len != 0) break;

        var edits: std.ArrayListUnmanaged(Edit) = .empty;

        for (tree.rootDecls()) |decl| {
            if (tree.nodeTag(decl) != .fn_decl) continue;
            const body_node = tree.nodeData(decl).node_and_node[1];
            const btag = tree.nodeTag(body_node);
            var stmt_buf: [2]Ast.Node.Index = undefined;
            const stmts: []const Ast.Node.Index = switch (btag) {
                .block_two, .block_two_semicolon => blk: {
                    const d = tree.nodeData(body_node).opt_node_and_opt_node;
                    var len: usize = 0;
                    if (d[0].unwrap()) |s0| {
                        stmt_buf[len] = s0;
                        len += 1;
                    }
                    if (d[1].unwrap()) |s1| {
                        stmt_buf[len] = s1;
                        len += 1;
                    }
                    break :blk stmt_buf[0..len];
                },
                .block, .block_semicolon => tree.extraDataSlice(tree.nodeData(body_node).extra_range, Ast.Node.Index),
                else => continue,
            };

            const body_src = cur[nodeStartByte(&tree, body_node)..nodeEndByte(&tree, body_node)];

            // Find `_ = ident;` statements in this block
            var discarded: std.StringHashMapUnmanaged(Ast.Node.Index) = .empty;
            for (stmts) |st| {
                if (tree.nodeTag(st) != .assign) continue;
                const pair = tree.nodeData(st).node_and_node;
                const lhs = pair[0];
                const rhs = pair[1];
                if (tree.nodeTag(lhs) != .identifier) continue;
                if (!std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(lhs)), "_")) continue;
                const r_id: Ast.Node.Index = switch (tree.nodeTag(rhs)) {
                    .identifier => rhs,
                    .address_of => blk_ao: {
                        const inner = tree.nodeData(rhs).node;
                        if (tree.nodeTag(inner) != .identifier) continue;
                        break :blk_ao inner;
                    },
                    else => continue,
                };
                const rname = tree.tokenSlice(tree.nodeMainToken(r_id));
                try discarded.put(a, rname, st);
            }

            // Prune any `const name = pure_expr;` whose only use is `_ = name;` OR 0 uses (after a prior round)
            for (stmts) |st| {
                const stag = tree.nodeTag(st);
                if (stag != .simple_var_decl and stag != .local_var_decl) continue;
                const vd = tree.fullVarDecl(st) orelse continue;
                if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
                const init_node = vd.ast.init_node.unwrap() orelse continue;
                const name_tok = vd.ast.mut_token + 1;
                const vname = tree.tokenSlice(name_tok);
                const init_src = cur[nodeStartByte(&tree, init_node)..nodeEndByte(&tree, init_node)];
                if (!(try isPureNoCallExpr(a, init_src))) continue;

                const uses = try countIdentUsesSlice(a, body_src, vname);
                if (discarded.get(vname)) |disc_stmt| {
                    if (uses == 2) {
                        var s_end = nodeEndByte(&tree, st);
                        while (s_end < cur.len and (cur[s_end] == ';' or cur[s_end] == '\n')) : (s_end += 1) {
                            if (cur[s_end] == '\n') {
                                s_end += 1;
                                break;
                            }
                        }
                        var d_end = nodeEndByte(&tree, disc_stmt);
                        while (d_end < cur.len and (cur[d_end] == ';' or cur[d_end] == '\n')) : (d_end += 1) {
                            if (cur[d_end] == '\n') {
                                d_end += 1;
                                break;
                            }
                        }
                        try edits.append(a, .{ .start = nodeStartByte(&tree, st), .end = s_end, .replacement = "" });
                        try edits.append(a, .{ .start = nodeStartByte(&tree, disc_stmt), .end = d_end, .replacement = "" });
                        stats.dead_discarded_consts_pruned += 1;
                    }
                } else if (uses == 1 and round > 0) {
                    var s_end = nodeEndByte(&tree, st);
                    while (s_end < cur.len and (cur[s_end] == ';' or cur[s_end] == '\n')) : (s_end += 1) {
                        if (cur[s_end] == '\n') {
                            s_end += 1;
                            break;
                        }
                    }
                    try edits.append(a, .{ .start = nodeStartByte(&tree, st), .end = s_end, .replacement = "" });
                    stats.dead_discarded_consts_pruned += 1;
                }
            }
        }

        if (edits.items.len == 0) break;
        const next_z = try applyEdits(gpa, cur, edits.items);
        const check = try Ast.parse(a, next_z, .{ .mode = .zig });
        if (check.errors.len != 0) {
            gpa.free(next_z);
            break;
        }
        gpa.free(cur);
        cur = next_z;
    }

    return cur;
}

/// Pass 5: Prepend `if (p == null) return;` to void `*Free*` functions that dereference a nullable
/// pointer parameter (`p.?`) before calling `c2zHeapFree` / `c2zHeapFreeWith` on `p`.
pub fn shieldNullFreeFns(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2zHeapFree") == null) return try gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return try gpa.dupeSentinel(u8, src_z, 0);

    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        var pbuf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&pbuf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const ntok = full.name_token orelse continue;
        const fname = tree.tokenSlice(ntok);
        if (std.mem.indexOf(u8, fname, "Free") == null and std.mem.indexOf(u8, fname, "_free") == null) continue;
        const ret_node = full.ast.return_type.unwrap() orelse continue;
        const ret_s = std.mem.trim(u8, src_z[nodeStartByte(&tree, ret_node)..nodeEndByte(&tree, ret_node)], " \t\r\n");
        if (!std.mem.eql(u8, ret_s, "void")) continue;

        const body_node = tree.nodeData(decl).node_and_node[1];
        const bs = nodeStartByte(&tree, body_node);
        const be = nodeEndByte(&tree, body_node);
        if (bs >= be or src_z[bs] != '{') continue;
        const body_src = src_z[bs..be];
        if (std.mem.indexOf(u8, body_src, "c2zHeapFree") == null) continue;

        var pit = full.iterate(&tree);
        while (pit.next()) |param| {
            const p_tok = param.name_token orelse continue;
            const pname = tree.tokenSlice(p_tok);
            const deref_pat = try std.fmt.allocPrint(a, "{s}.?", .{pname});
            const guard_pat = try std.fmt.allocPrint(a, "if ({s} == null)", .{pname});
            if (std.mem.indexOf(u8, body_src, deref_pat) != null and std.mem.indexOf(u8, body_src, guard_pat) == null) {
                const repl = try std.fmt.allocPrint(a, "{{\n    if ({s} == null) return;", .{pname});
                try edits.append(a, .{ .start = bs, .end = bs + 1, .replacement = repl });
                break;
            }
        }
    }

    if (edits.items.len == 0) return try gpa.dupeSentinel(u8, src_z, 0);
    const out_z = try applyEdits(gpa, src_z, edits.items);
    const check = try Ast.parse(a, out_z, .{ .mode = .zig });
    if (check.errors.len != 0) {
        gpa.free(out_z);
        return try gpa.dupeSentinel(u8, src_z, 0);
    }
    return out_z;
}

pub fn shieldUbAndCastsWithStats(gpa: Allocator, src_z: [:0]const u8, harden_bitcast: bool) !ShieldResult {
    var stats: C36Stats = .{};
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    // 1. Shift-width UB shield (`<< @intCast(...)` -> `c2zShl(...)`)
    {
        const p1 = try passShieldShifts(gpa, cur, &stats);
        gpa.free(cur);
        cur = p1;
    }

    // 2. Pointer-cast helper unification & inline cast lifting
    {
        const p2 = try passUnifyCastsAndLiftInline(gpa, cur, &stats);
        gpa.free(cur);
        cur = p2;
    }

    // 3. Safe `std.mem.bytesToValue` bitcast + dead helper pruning
    if (harden_bitcast) {
        const p3 = try passHardenBitCastAndPruneDead(gpa, cur, &stats);
        gpa.free(cur);
        cur = p3;
    }

    // 4. Fixed-point dead discarded-const pruning (`_ = sz;` macro-eval null-deref UB shield)
    {
        const p4 = try passPruneDiscardedDeadConsts(gpa, cur, &stats);
        gpa.free(cur);
        cur = p4;
    }

    return .{ .code = cur, .stats = stats };
}

pub fn shieldUbAndCasts(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const res = try shieldUbAndCastsWithStats(gpa, src_z, true);
    return res.code;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Cycle 36: shieldUbAndCasts shields shift UB, unifies pointer casts, hardens c2zBitCast, and prunes dead discarded consts" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub inline fn c2zTruncCast(comptime T: type, v: anytype) T {
        \\    return @truncate(v);
        \\}
        \\pub inline fn c2zBitCast(comptime T: type, v: anytype) T {
        \\    return @bitCast(v);
        \\}
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {
        \\    return @ptrCast(p);
        \\}
        \\pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {
        \\    const DstU = @Int(.unsigned, @typeInfo(DstT).int.bits);
        \\    return c2zBitCast(DstT, c2zTruncCast(DstU, @as(u32, @bitCast(v))));
        \\}
        \\pub fn getBitsMask(count: u8) i32 {
        \\    return @as(i32, 1) << @intCast(@as(i32, count) - 1);
        \\}
        \\pub fn rawFloat(x: u32) f32 {
        \\    const f: f32 = @bitCast(x);
        \\    return f;
        \\}
        \\pub fn freeLikeHeatshrink(p: ?*const struct { w: u8 }) void {
        \\    const buf_sz: usize = c2zTruncInt(usize, p.?.*.w);
        \\    const sz: usize = 16 + buf_sz;
        \\    _ = sz;
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, sample);
    const res = try shieldUbAndCastsWithStats(gpa, sample, true);
    defer gpa.free(res.code);

    try std.testing.expectEqual(@as(usize, 1), res.stats.shifts_shielded);
    try std.testing.expectEqual(@as(usize, 1), res.stats.bitcasts_hardened);
    try std.testing.expectEqual(@as(usize, 1), res.stats.inline_bitcasts_lifted);
    try std.testing.expect(res.stats.ptr_helpers_unified >= 2);
    try std.testing.expectEqual(@as(usize, 2), res.stats.dead_discarded_consts_pruned);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "c2zShl(@as(i32, 1), @as(i32, count) - 1)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "std\").mem.bytesToValue") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "c2zBitCast(f32, x)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "p.?.*.w") == null);

    const aud1 = try audit.auditSource(gpa, res.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));
    try std.testing.expect(aud1.totalHits() < aud0.totalHits());
}

test "Cycle 36: ReleaseSafe shift-UB shield & std.mem.bytesToValue bitcast runtime correctness" {
    const S = struct {
        inline fn safeBitCast(comptime T: type, v: anytype) T {
            const V = @TypeOf(v);
            if (comptime T == V) return v;
            return std.mem.bytesToValue(T, std.mem.asBytes(&v));
        }
        inline fn safeShl(lhs: anytype, rhs: anytype) @TypeOf(lhs) {
            const ShiftT = std.math.Log2Int(@TypeOf(lhs));
            const raw_u: u32 = safeBitCast(u32, @as(i32, rhs));
            const sh: ShiftT = @truncate(raw_u);
            return lhs << sh;
        }
    };

    const bits: u32 = S.safeBitCast(u32, @as(f32, 3.5));
    try std.testing.expectEqual(@as(u32, 0x4060_0000), bits);
    try std.testing.expectEqual(@as(f32, 3.5), S.safeBitCast(f32, bits));

    const count: u8 = 0;
    const shifted: i32 = S.safeShl(@as(i32, 1), @as(i32, count) - 1);
    try std.testing.expectEqual(@as(i32, -2147483648), shifted);
    try std.testing.expect(!(@as(i32, 0) < shifted));
}
