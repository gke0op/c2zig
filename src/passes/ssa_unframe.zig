//! Cycle 34: Human-Grade Structured SSA Recovery (`c34_ssa_unframe.zig`)
//!
//! Pure-Zig 0.17 AST-verified post-pass that recovers clean, human-readable Zig from
//! Cycle 31/32 framed SSA/loop outputs while strictly preserving `0` function-local `var`s:
//!   1. Pass 1 (`pruneDeadBranchesAndUnreachableReturns`):
//!      - Removes dead `if (!(true)) return [expr];` guards from `do { ... } while` loops
//!      - Removes empty `if (false) {}` no-op branches
//!      - Removes unreachable `return undefined;` after non-breaking `while (true)` loops (`N14` reduction)
//!   2. Pass 2 (`unboxSingleFieldStepState`):
//!      - Unboxes redundant 1-field `const C2zStepStK = struct { s0: InnerT };` wrappers directly
//!        into `*InnerT`, eliminating `C2zStepStK` decls and `.s0` indirections.
//!   3. Pass 3 (`fuseSingleUseSsaStructChains`):
//!      - Fixed-point fusion of consecutive single-use `const c2z_vA: T = T{ ... };` ->
//!        `const c2z_vB: T = T{ ... };` SSA struct-copy chains into a single struct literal.
//!   4. Pass 4 (`scalarizeSingleUseSsaStruct`):
//!      - Eliminates single-use field-projected `const c2z_vK: T = T{ ... };` temporaries
//!        where every use is a direct `c2z_vK.field` or `(c2z_vK).field` projection.
//!   5. Pass 5 (`unframeSingleAssignFramesAndAliases`):
//!      - Eliminates trivial `const c2z_v0: T = c2z_in;` parameter aliases.
//!      - Unframes single-assignment, non-addressed `C2zFrameK` / `C2zLfK` stack frames into
//!        direct `const` bindings inside the caller, pruning dead `C2zFrameK` / `c2zWithStack`.
const std = @import("std");
const Ast = std.zig.Ast;
const Allocator = std.mem.Allocator;
const sota = @import("sota_engine.zig");
const c30 = @import("pointer_lift.zig");

pub const C34_REV: u32 = 34;

pub const C34Stats = struct {
    dead_guards_removed: usize = 0,
    dead_undef_returns_removed: usize = 0,
    step_wrappers_unboxed: usize = 0,
    ssa_chains_fused: usize = 0,
    ssa_structs_scalarized: usize = 0,
    frames_unframed: usize = 0,
    aliases_elided: usize = 0,
};

const FnBodySlice = struct {
    decl: Ast.Node.Index,
    fn_proto: Ast.Node.Index,
    body: Ast.Node.Index,
    bf: Ast.TokenIndex,
    bl: Ast.TokenIndex,
    nodes: []const Ast.Node.Index,
};

fn astNodeByteStart(tree: *const Ast, node: Ast.Node.Index) usize {
    return tree.tokenStart(tree.firstToken(node));
}

fn astNodeByteEnd(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn stmtEndWithSemicolon(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);
    const tags = tree.tokens.items(.tag);
    if (lt + 1 < ntoks and tags[lt + 1] == .semicolon) {
        return tree.tokenStart(lt + 1) + 1;
    }
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn unwrapParens(tree: *const Ast, node: Ast.Node.Index) Ast.Node.Index {
    var cur = node;
    var depth: usize = 0;
    while (depth < 16 and tree.nodeTag(cur) == .grouped_expression) : (depth += 1) {
        cur = tree.nodeData(cur).node_and_token[0];
    }
    return cur;
}

fn collectFnBodySlices(a: Allocator, tree: *const Ast) ![]FnBodySlice {
    var list: std.ArrayListUnmanaged(FnBodySlice) = .empty;
    var f_start_map: std.AutoHashMapUnmanaged(Ast.TokenIndex, usize) = .empty;
    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) != .fn_decl) continue;
        const pn, const bn = tree.nodeData(rd).node_and_node;
        const idx = list.items.len;
        const bf = tree.firstToken(bn);
        const bl = tree.lastToken(bn);
        try list.append(a, .{
            .decl = rd,
            .fn_proto = pn,
            .body = bn,
            .bf = bf,
            .bl = bl,
            .nodes = &.{},
        });
        try f_start_map.put(a, bf, idx);
    }
    if (list.items.len == 0) return list.items;

    const buckets = try a.alloc(std.ArrayListUnmanaged(Ast.Node.Index), list.items.len);
    for (buckets) |*b| b.* = .empty;

    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const nd: Ast.Node.Index = @enumFromInt(ni);
        const ft = tree.firstToken(nd);
        // Binary search over root fn_decls (sorted by token index)
        var lo: usize = 0;
        var hi: usize = list.items.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (list.items[mid].bl < ft) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if (lo < list.items.len and ft >= list.items[lo].bf and ft <= list.items[lo].bl) {
            try buckets[lo].append(a, nd);
        }
    }
    for (list.items, 0..) |*fe, i| {
        fe.nodes = buckets[i].items;
    }
    return list.items;
}

fn renderEdits(gpa: Allocator, a: Allocator, src: [:0]const u8, edits_in: []const sota.SpanEdit) !?[:0]u8 {
    if (edits_in.len == 0) return null;
    const eds = try a.dupe(sota.SpanEdit, edits_in);
    std.mem.sort(sota.SpanEdit, eds, {}, struct {
        fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end < rhs.end;
        }
    }.less);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var cur: usize = 0;
    for (eds) |ed| {
        if (ed.start < cur or ed.end > src.len or ed.start > ed.end) continue;
        try out.appendSlice(a, src[cur..ed.start]);
        try out.appendSlice(a, ed.replacement);
        cur = ed.end;
    }
    try out.appendSlice(a, src[cur..]);
    if (std.mem.eql(u8, out.items, src)) return null;
    return try gpa.dupeSentinel(u8, out.items, 0);
}

fn blockStatements(tree: *const Ast, blk_node: Ast.Node.Index, scratch: *[2]Ast.Node.Index) ?[]const Ast.Node.Index {
    return switch (tree.nodeTag(blk_node)) {
        .block_two, .block_two_semicolon => blk: {
            const d = tree.nodeData(blk_node).opt_node_and_opt_node;
            var n: usize = 0;
            if (d[0].unwrap()) |s0| {
                scratch[n] = s0;
                n += 1;
            }
            if (d[1].unwrap()) |s1| {
                scratch[n] = s1;
                n += 1;
            }
            break :blk scratch[0..n];
        },
        .block, .block_semicolon => tree.extraDataSlice(tree.nodeData(blk_node).extra_range, Ast.Node.Index),
        else => null,
    };
}

fn isPureNoSideEffectExpr(tree: *const Ast, node: Ast.Node.Index, depth: usize) bool {
    if (depth > 16) return false;
    const u = unwrapParens(tree, node);
    return switch (tree.nodeTag(u)) {
        .identifier, .number_literal, .char_literal, .string_literal, .enum_literal => true,
        .field_access => isPureNoSideEffectExpr(tree, tree.nodeData(u).node_and_token[0], depth + 1),
        .deref => isPureNoSideEffectExpr(tree, tree.nodeData(u).node, depth + 1),
        .negation, .negation_wrap, .bit_not, .bool_not => isPureNoSideEffectExpr(tree, tree.nodeData(u).node, depth + 1),
        .add, .add_wrap, .sub, .sub_wrap, .mul, .mul_wrap, .bit_and, .bit_or, .bit_xor, .shl, .shr, .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal, .bool_and, .bool_or => blk: {
            const l, const r = tree.nodeData(u).node_and_node;
            break :blk isPureNoSideEffectExpr(tree, l, depth + 1) and isPureNoSideEffectExpr(tree, r, depth + 1);
        },
        .call, .call_comma, .call_one, .call_one_comma => blk: {
            var cb: [1]Ast.Node.Index = undefined;
            const fc = tree.fullCall(&cb, u) orelse break :blk false;
            const fn_e = unwrapParens(tree, fc.ast.fn_expr);
            if (tree.nodeTag(fn_e) != .identifier) break :blk false;
            const fnm = tree.getNodeSource(fn_e);
            const is_pure_helper = std.mem.eql(u8, fnm, "c2zTruncInt") or
                std.mem.eql(u8, fnm, "c2zWrapAdd") or
                std.mem.eql(u8, fnm, "c2zWrapSub") or
                std.mem.eql(u8, fnm, "c2zWrapMul") or
                std.mem.eql(u8, fnm, "c2zTo") or
                std.mem.eql(u8, fnm, "c2zAs") or
                std.mem.eql(u8, fnm, "c2zBitCast") or
                std.mem.eql(u8, fnm, "c2zTruncCast") or
                std.mem.eql(u8, fnm, "c2zIntCast") or
                std.mem.eql(u8, fnm, "c2zShiftAmt") or
                std.mem.eql(u8, fnm, "c2zZeroes");
            if (!is_pure_helper) break :blk false;
            for (fc.ast.params) |pm| {
                if (!isPureNoSideEffectExpr(tree, pm, depth + 1)) break :blk false;
            }
            break :blk true;
        },
        .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => blk: {
            const bnm = tree.tokenSlice(tree.nodeMainToken(u));
            if (std.mem.eql(u8, bnm, "@sizeOf") or std.mem.eql(u8, bnm, "@alignOf") or std.mem.eql(u8, bnm, "@TypeOf")) break :blk true;
            if (std.mem.eql(u8, bnm, "@as") or std.mem.eql(u8, bnm, "@intCast") or std.mem.eql(u8, bnm, "@truncate") or std.mem.eql(u8, bnm, "@bitCast")) {
                var bb: [2]Ast.Node.Index = undefined;
                if (tree.builtinCallParams(&bb, u)) |bps| {
                    for (bps) |bp| {
                        if (!isPureNoSideEffectExpr(tree, bp, depth + 1)) break :blk false;
                    }
                    break :blk true;
                }
            }
            break :blk false;
        },
        else => false,
    };
}

fn isTrivialAtomExpr(tree: *const Ast, node: Ast.Node.Index) bool {
    const u = unwrapParens(tree, node);
    return switch (tree.nodeTag(u)) {
        .identifier, .number_literal, .char_literal, .enum_literal => true,
        .field_access => blk: {
            const lhs = unwrapParens(tree, tree.nodeData(u).node_and_token[0]);
            break :blk tree.nodeTag(lhs) == .identifier;
        },
        else => false,
    };
}

fn containsNonTargetedBreak(tree: *const Ast, while_node: Ast.Node.Index, loop_label_opt: ?[]const u8) bool {
    const wf = tree.firstToken(while_node);
    const wl = tree.lastToken(while_node);
    const tags = tree.tokens.items(.tag);
    var tk = wf;
    while (tk <= wl) : (tk += 1) {
        if (tags[tk] == .keyword_break) {
            if (tk + 2 <= wl and tags[tk + 1] == .colon and tags[tk + 2] == .identifier) {
                const lbl = tree.tokenSlice(tk + 2);
                if (loop_label_opt) |ll| {
                    if (std.mem.eql(u8, lbl, ll)) return true;
                }
            } else {
                // Unlabeled break: conservatively treat as possibly breaking this while(true)
                return true;
            }
        }
    }
    return false;
}

/// Pass 1: Prune dead `if (!(true)) return ...;`, empty `if (false) {}`, and unreachable `return undefined;`
/// immediately following a non-breaking `while (true)` loop.
fn pruneDeadBranchesAndUnreachableReturns(gpa: Allocator, src_z: [:0]const u8, stats: *C34Stats) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    const fns = try collectFnBodySlices(a, &tree);

    for (fns) |fe| {
        for (fe.nodes) |nd| {
            // 1a. `if (!(true)) return;` / `if (!(true)) return <expr>;` and `if (false) {}`
            if (tree.fullIf(nd)) |fif| {
                const cond_s = std.mem.trim(u8, tree.getNodeSource(fif.ast.cond_expr), " \t\r\n");
                if (fif.ast.else_expr == .none and (std.mem.eql(u8, cond_s, "!(true)") or std.mem.eql(u8, cond_s, "!true") or std.mem.eql(u8, cond_s, "false"))) {
                    const then_s = std.mem.trim(u8, tree.getNodeSource(fif.ast.then_expr), " \t\r\n");
                    const is_dead_ret = tree.nodeTag(fif.ast.then_expr) == .@"return";
                    const is_empty_blk = std.mem.eql(u8, then_s, "{}");
                    if (is_dead_ret or is_empty_blk) {
                        const st = astNodeByteStart(&tree, nd);
                        const en = stmtEndWithSemicolon(&tree, nd);
                        try eds.append(a, .{ .start = st, .end = en, .replacement = "" });
                        stats.dead_guards_removed += 1;
                    }
                }
            }

            // 1b. Dead `return undefined;` right after a non-breaking `while (true)` inside any block
            var scratch: [2]Ast.Node.Index = undefined;
            if (blockStatements(&tree, nd, &scratch)) |stmts| {
                var si: usize = 0;
                while (si + 1 < stmts.len) : (si += 1) {
                    const s_cur = stmts[si];
                    const s_nxt = stmts[si + 1];
                    if (tree.fullWhile(s_cur)) |fwh| {
                        const c_s = std.mem.trim(u8, tree.getNodeSource(fwh.ast.cond_expr), " \t\r\n");
                        if (!std.mem.eql(u8, c_s, "true")) continue;
                        const lbl_opt = if (fwh.label_token) |lt| tree.tokenSlice(lt) else null;
                        if (containsNonTargetedBreak(&tree, s_cur, lbl_opt)) continue;
                        if (tree.nodeTag(s_nxt) == .@"return") {
                            if (tree.nodeData(s_nxt).opt_node.unwrap()) |rv| {
                                if (std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(rv), " \t\r\n"), "undefined")) {
                                    const st = astNodeByteStart(&tree, s_nxt);
                                    const en = stmtEndWithSemicolon(&tree, s_nxt);
                                    try eds.append(a, .{ .start = st, .end = en, .replacement = "" });
                                    stats.dead_undef_returns_removed += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

/// Pass 2: Unbox single-field `const C2zStepStK = struct { s0: InnerT };` wrappers directly into `*InnerT`.
fn unboxSingleFieldStepState(gpa: Allocator, src_z: [:0]const u8, stats: *C34Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "C2zStepSt") == null) return gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

    const UnboxEntry = struct {
        st_name: []const u8,
        inner_ty: []const u8,
        decl_node: Ast.Node.Index,
    };
    var unboxes: std.StringHashMapUnmanaged(UnboxEntry) = .empty;

    for (tree.rootDecls()) |rd| {
        const vd = tree.fullVarDecl(rd) orelse continue;
        if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const")) continue;
        const ntk = vd.ast.mut_token + 1;
        if (tags[ntk] != .identifier) continue;
        const nm = tree.tokenSlice(ntk);
        if (!std.mem.startsWith(u8, nm, "C2zStepSt")) continue;
        const in_n = vd.ast.init_node.unwrap() orelse continue;
        var cdb: [2]Ast.Node.Index = undefined;
        const cd = tree.fullContainerDecl(&cdb, unwrapParens(&tree, in_n)) orelse continue;
        if (tags[cd.ast.main_token] != .keyword_struct) continue;
        if (cd.ast.members.len != 1) continue;
        const cf = tree.fullContainerField(cd.ast.members[0]) orelse continue;
        if (cf.ast.tuple_like) continue;
        if (!std.mem.eql(u8, tree.tokenSlice(cf.ast.main_token), "s0")) continue;
        const ty_n = cf.ast.type_expr.unwrap() orelse continue;
        const inner_ty = std.mem.trim(u8, tree.getNodeSource(ty_n), " \t\r\n");
        if (inner_ty.len == 0) continue;
        try unboxes.put(a, nm, .{ .st_name = nm, .inner_ty = inner_ty, .decl_node = rd });
    }
    if (unboxes.count() == 0) return gpa.dupeSentinel(u8, src_z, 0);

    // Map each `c2zStepLoop*` function whose first param is `c2zSt: *C2zStepStK`
    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var unboxed_names: std.StringHashMapUnmanaged(void) = .empty;

    const fns = try collectFnBodySlices(a, &tree);
    for (fns) |fe| {
        var fbp: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbp, fe.fn_proto) orelse continue;
        const fnt = fp.name_token orelse continue;
        const fnm = tree.tokenSlice(fnt);

        if (std.mem.startsWith(u8, fnm, "c2zStepLoop")) {
            var pit = fp.iterate(&tree);
            const p0 = pit.next() orelse continue;
            const p0_nt = p0.name_token orelse continue;
            if (!std.mem.eql(u8, tree.tokenSlice(p0_nt), "c2zSt")) continue;
            const p0_te = p0.type_expr orelse continue;
            const p0_ts = std.mem.trim(u8, tree.getNodeSource(p0_te), " \t\r\n");
            if (p0_ts.len < 2 or p0_ts[0] != '*') continue;
            const st_nm = std.mem.trim(u8, p0_ts[1..], " \t\r\n");
            const ue = unboxes.get(st_nm) orelse continue;

            // Rewrite param type `*C2zStepStK` -> `*InnerT`
            try eds.append(a, .{
                .start = astNodeByteStart(&tree, p0_te),
                .end = astNodeByteEnd(&tree, p0_te),
                .replacement = try std.fmt.allocPrint(a, "*{s}", .{ue.inner_ty}),
            });

            // Inside body: `c2zSt.s0` -> `c2zSt.*`, and `c2zSt.* = .{ .s0 = <expr> }` -> `c2zSt.* = <expr>`
            for (fe.nodes) |nd| {
                if (tree.nodeTag(nd) == .field_access) {
                    const lhs, const fld_tok = tree.nodeData(nd).node_and_token;
                    if (tree.nodeTag(lhs) == .identifier and std.mem.eql(u8, tree.getNodeSource(lhs), "c2zSt") and std.mem.eql(u8, tree.tokenSlice(fld_tok), "s0")) {
                        try eds.append(a, .{
                            .start = astNodeByteStart(&tree, nd),
                            .end = astNodeByteEnd(&tree, nd),
                            .replacement = "c2zSt.*",
                        });
                    }
                } else if (tree.nodeTag(nd) == .assign) {
                    const lhs, const rhs = tree.nodeData(nd).node_and_node;
                    if (std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(lhs), " \t\r\n"), "c2zSt.*")) {
                        var sb: [2]Ast.Node.Index = undefined;
                        if (tree.fullStructInit(&sb, unwrapParens(&tree, rhs))) |si| {
                            if (si.ast.fields.len == 1) {
                                const f_val = si.ast.fields[0];
                                const f_nm_tok = tree.firstToken(f_val) - 2;
                                if (tags[f_nm_tok] == .identifier and std.mem.eql(u8, tree.tokenSlice(f_nm_tok), "s0")) {
                                    try eds.append(a, .{
                                        .start = astNodeByteStart(&tree, rhs),
                                        .end = astNodeByteEnd(&tree, rhs),
                                        .replacement = std.mem.trim(u8, tree.getNodeSource(f_val), " \t\r\n"),
                                    });
                                }
                            }
                        }
                    }
                }
            }
            try unboxed_names.put(a, st_nm, {});
        } else if (std.mem.startsWith(u8, fnm, "c2zStep")) {
            // Rewrite `c2zWithStack(C2zStepStK, RetT, .{ .s0 = init }, ...)` -> `c2zWithStack(InnerT, RetT, init, ...)`
            for (fe.nodes) |nd| {
                switch (tree.nodeTag(nd)) {
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cb: [1]Ast.Node.Index = undefined;
                        const fc = tree.fullCall(&cb, nd) orelse continue;
                        const callee = unwrapParens(&tree, fc.ast.fn_expr);
                        if (tree.nodeTag(callee) != .identifier or !std.mem.eql(u8, tree.getNodeSource(callee), "c2zWithStack")) continue;
                        if (fc.ast.params.len != 5) continue;
                        const st_nm = std.mem.trim(u8, tree.getNodeSource(fc.ast.params[0]), " \t\r\n");
                        const ue = unboxes.get(st_nm) orelse continue;
                        var sb: [2]Ast.Node.Index = undefined;
                        const si = tree.fullStructInit(&sb, unwrapParens(&tree, fc.ast.params[2])) orelse continue;
                        if (si.ast.fields.len != 1) continue;
                        const f_val = si.ast.fields[0];
                        try eds.append(a, .{
                            .start = astNodeByteStart(&tree, fc.ast.params[0]),
                            .end = astNodeByteEnd(&tree, fc.ast.params[0]),
                            .replacement = ue.inner_ty,
                        });
                        try eds.append(a, .{
                            .start = astNodeByteStart(&tree, fc.ast.params[2]),
                            .end = astNodeByteEnd(&tree, fc.ast.params[2]),
                            .replacement = std.mem.trim(u8, tree.getNodeSource(f_val), " \t\r\n"),
                        });
                    },
                    else => {},
                }
            }
        }
    }

    if (unboxed_names.count() == 0) return gpa.dupeSentinel(u8, src_z, 0);

    // Delete now-unused `const C2zStepStK = struct { s0: InnerT };` declarations
    var it_u = unboxed_names.keyIterator();
    while (it_u.next()) |kp| {
        const ue = unboxes.get(kp.*).?;
        // Verify no other unexpected references exist outside the decl + our edits
        var ref_cnt: usize = 0;
        var tk: Ast.TokenIndex = 0;
        while (tk < ntoks) : (tk += 1) {
            if (tags[tk] == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), ue.st_name)) {
                ref_cnt += 1;
            }
        }
        // Expected: 1 decl + 1 param + 1 c2zWithStack arg = 3
        if (ref_cnt == 3) {
            const st = astNodeByteStart(&tree, ue.decl_node);
            var en = stmtEndWithSemicolon(&tree, ue.decl_node);
            if (en < src_z.len and src_z[en] == '\n') en += 1;
            try eds.append(a, .{ .start = st, .end = en, .replacement = "" });
            stats.step_wrappers_unboxed += 1;
        }
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

const FieldInit = struct {
    name: []const u8,
    val_node: Ast.Node.Index,
    val_src: []const u8,
};

fn parseSsaStructDecl(a: Allocator, tree: *const Ast, stmt: Ast.Node.Index) !?struct {
    var_name: []const u8,
    ty_name: []const u8,
    fields: []const FieldInit,
} {
    const vd = tree.fullVarDecl(stmt) orelse return null;
    if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const")) return null;
    const ntk = vd.ast.mut_token + 1;
    if (tree.tokens.items(.tag)[ntk] != .identifier) return null;
    const vnm = tree.tokenSlice(ntk);
    if (!std.mem.startsWith(u8, vnm, "c2z_v")) return null;
    const tn = vd.ast.type_node.unwrap() orelse return null;
    const tnm = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
    if (!std.mem.startsWith(u8, tnm, "C2zWs")) return null;
    const in_n = unwrapParens(tree, vd.ast.init_node.unwrap() orelse return null);
    var sb: [2]Ast.Node.Index = undefined;
    const si = tree.fullStructInit(&sb, in_n) orelse return null;
    if (si.ast.fields.len == 0) return null;

    var fields: std.ArrayListUnmanaged(FieldInit) = .empty;
    const tags = tree.tokens.items(.tag);
    for (si.ast.fields) |fn_val| {
        const ft = tree.firstToken(fn_val);
        if (ft < 2 or tags[ft - 1] != .equal or tags[ft - 2] != .identifier) return null;
        try fields.append(a, .{
            .name = tree.tokenSlice(ft - 2),
            .val_node = fn_val,
            .val_src = std.mem.trim(u8, tree.getNodeSource(fn_val), " \t\r\n"),
        });
    }
    return .{
        .var_name = vnm,
        .ty_name = tnm,
        .fields = fields.items,
    };
}

fn countIdentUsesInRange(tree: *const Ast, first_tok: Ast.TokenIndex, last_tok: Ast.TokenIndex, name: []const u8, exclude_start: usize, exclude_end: usize) usize {
    const tags = tree.tokens.items(.tag);
    var cnt: usize = 0;
    var tk = first_tok;
    while (tk <= last_tok) : (tk += 1) {
        if (tags[tk] != .identifier) continue;
        if (tk > 0 and tags[tk - 1] == .period) continue;
        const st = tree.tokenStart(tk);
        if (st >= exclude_start and st < exclude_end) continue;
        if (std.mem.eql(u8, tree.tokenSlice(tk), name)) cnt += 1;
    }
    return cnt;
}

/// Pass 3: Fuse consecutive single-use `const c2z_vA: C2zWsM = ...; const c2z_vB: C2zWsM = ...;` pairs.
fn fuseSingleUseSsaStructChainsOnce(gpa: Allocator, src_z: [:0]const u8, stats: *C34Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "C2zWs") == null) return gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    const fns = try collectFnBodySlices(a, &tree);

    for (fns) |fe| {
        for (fe.nodes) |nd| {
            var scratch: [2]Ast.Node.Index = undefined;
            const stmts = blockStatements(&tree, nd, &scratch) orelse continue;
            if (stmts.len < 2) continue;

            var si: usize = 0;
            while (si + 1 < stmts.len) : (si += 1) {
                const sA = stmts[si];
                const sB = stmts[si + 1];
                const pA = (try parseSsaStructDecl(a, &tree, sA)) orelse continue;
                const pB = (try parseSsaStructDecl(a, &tree, sB)) orelse continue;
                if (!std.mem.eql(u8, pA.ty_name, pB.ty_name)) continue;

                const a_start = astNodeByteStart(&tree, sA);
                const b_start = astNodeByteStart(&tree, sB);
                const b_end = stmtEndWithSemicolon(&tree, sB);

                // Verify `pA.var_name` is ONLY referenced inside `sB` (zero uses anywhere else in `fe`)
                const uses_outside = countIdentUsesInRange(&tree, fe.bf, fe.bl, pA.var_name, a_start, b_end);
                if (uses_outside != 0) continue;

                // Map field names of `pA` -> FieldInit
                var field_map: std.StringHashMapUnmanaged(FieldInit) = .empty;
                for (pA.fields) |fi| try field_map.put(a, fi.name, fi);

                // Scan tokens inside `sB` for every occurrence of `pA.var_name`:
                // Every use MUST be `pA.var_name.<field>` (never whole-struct or `&pA.var_name`)
                var field_use_counts: std.StringHashMapUnmanaged(usize) = .empty;
                var sub_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
                var all_proj_ok = true;
                var tk = tree.firstToken(sB);
                const sB_lt = tree.lastToken(sB);
                while (tk <= sB_lt) : (tk += 1) {
                    if (tags[tk] != .identifier) continue;
                    if (tk > 0 and tags[tk - 1] == .period) continue;
                    if (!std.mem.eql(u8, tree.tokenSlice(tk), pA.var_name)) continue;
                    if (tk > 0 and tags[tk - 1] == .ampersand) {
                        all_proj_ok = false;
                        break;
                    }
                    if (tk + 2 <= sB_lt and tags[tk + 1] == .period and tags[tk + 2] == .identifier) {
                        const fld_nm = tree.tokenSlice(tk + 2);
                        const fi = field_map.get(fld_nm) orelse {
                            all_proj_ok = false;
                            break;
                        };
                        const cnt = (field_use_counts.get(fld_nm) orelse 0) + 1;
                        try field_use_counts.put(a, fld_nm, cnt);
                        const tok_st = tree.tokenStart(tk);
                        const tok_en = tree.tokenStart(tk + 2) + fld_nm.len;
                        const rep_expr = if (isTrivialAtomExpr(&tree, fi.val_node))
                            fi.val_src
                        else
                            try std.fmt.allocPrint(a, "({s})", .{fi.val_src});
                        try sub_eds.append(a, .{
                            .start = tok_st - b_start,
                            .end = tok_en - b_start,
                            .replacement = rep_expr,
                        });
                    } else {
                        all_proj_ok = false;
                        break;
                    }
                }
                if (!all_proj_ok) continue;

                // Soundness check:
                // - Any field of `pA` used 0 times must be pure (no side effects lost)
                // - Any field of `pA` used > 1 time must be pure (no duplicated side effects)
                // - Any field of `pA` used 1 time must be pure (so reordering across sibling fields is 100% sound)
                var pure_ok = true;
                for (pA.fields) |fi| {
                    if (!isPureNoSideEffectExpr(&tree, fi.val_node, 0)) {
                        pure_ok = false;
                        break;
                    }
                }
                if (!pure_ok) continue;

                // Apply `sub_eds` onto `src_z[b_start..b_end]`
                const b_slice = src_z[b_start..b_end];
                var fused_b: std.ArrayListUnmanaged(u8) = .empty;
                var cur: usize = 0;
                for (sub_eds.items) |se| {
                    try fused_b.appendSlice(a, b_slice[cur..se.start]);
                    try fused_b.appendSlice(a, se.replacement);
                    cur = se.end;
                }
                try fused_b.appendSlice(a, b_slice[cur..]);

                // Replace `sA .. sB` with `fused_b`
                try eds.append(a, .{
                    .start = a_start,
                    .end = b_end,
                    .replacement = fused_b.items,
                });
                stats.ssa_chains_fused += 1;
                si += 1; // skip sB since it was just fused
            }
        }
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

/// Pass 4: Scalarize single-use field-projected `const c2z_vK: C2zWsM = C2zWsM{ ... };`
/// directly into the immediately following statement when `c2z_vK` is never used afterwards.
fn scalarizeSingleUseSsaStruct(gpa: Allocator, src_z: [:0]const u8, stats: *C34Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "C2zWs") == null) return gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    const fns = try collectFnBodySlices(a, &tree);

    for (fns) |fe| {
        for (fe.nodes) |nd| {
            var scratch: [2]Ast.Node.Index = undefined;
            const stmts = blockStatements(&tree, nd, &scratch) orelse continue;
            if (stmts.len < 2) continue;

            var si: usize = 0;
            while (si + 1 < stmts.len) : (si += 1) {
                const sA = stmts[si];
                const sB = stmts[si + 1];
                const pA = (try parseSsaStructDecl(a, &tree, sA)) orelse continue;

                const a_start = astNodeByteStart(&tree, sA);
                const b_start = astNodeByteStart(&tree, sB);
                const b_end = stmtEndWithSemicolon(&tree, sB);

                // Must ONLY be used inside `sB`
                if (countIdentUsesInRange(&tree, fe.bf, fe.bl, pA.var_name, a_start, b_end) != 0) continue;

                var field_map: std.StringHashMapUnmanaged(FieldInit) = .empty;
                var all_pure = true;
                for (pA.fields) |fi| {
                    if (!isPureNoSideEffectExpr(&tree, fi.val_node, 0)) {
                        all_pure = false;
                        break;
                    }
                    try field_map.put(a, fi.name, fi);
                }
                if (!all_pure) continue;

                // Scan `sB` for `c2z_vK.field` OR `(c2z_vK).field`
                var sub_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
                var all_proj_ok = true;
                var found_use = false;
                var tk = tree.firstToken(sB);
                const sB_lt = tree.lastToken(sB);
                while (tk <= sB_lt) : (tk += 1) {
                    if (tags[tk] != .identifier) continue;
                    if (tk > 0 and tags[tk - 1] == .period) continue;
                    if (!std.mem.eql(u8, tree.tokenSlice(tk), pA.var_name)) continue;
                    if (tk > 0 and tags[tk - 1] == .ampersand) {
                        all_proj_ok = false;
                        break;
                    }
                    // Case 1: `c2z_vK.field`
                    if (tk + 2 <= sB_lt and tags[tk + 1] == .period and tags[tk + 2] == .identifier) {
                        const fld_nm = tree.tokenSlice(tk + 2);
                        const fi = field_map.get(fld_nm) orelse {
                            all_proj_ok = false;
                            break;
                        };
                        found_use = true;
                        const tok_st = tree.tokenStart(tk);
                        const tok_en = tree.tokenStart(tk + 2) + fld_nm.len;
                        const rep_expr = if (isTrivialAtomExpr(&tree, fi.val_node))
                            fi.val_src
                        else
                            try std.fmt.allocPrint(a, "({s})", .{fi.val_src});
                        try sub_eds.append(a, .{
                            .start = tok_st - b_start,
                            .end = tok_en - b_start,
                            .replacement = rep_expr,
                        });
                    } else if (tk > tree.firstToken(sB) and tags[tk - 1] == .l_paren and tk + 3 <= sB_lt and tags[tk + 1] == .r_paren and tags[tk + 2] == .period and tags[tk + 3] == .identifier) {
                        // Case 2: `(c2z_vK).field`
                        const fld_nm = tree.tokenSlice(tk + 3);
                        const fi = field_map.get(fld_nm) orelse {
                            all_proj_ok = false;
                            break;
                        };
                        found_use = true;
                        const tok_st = tree.tokenStart(tk - 1);
                        const tok_en = tree.tokenStart(tk + 3) + fld_nm.len;
                        const rep_expr = if (isTrivialAtomExpr(&tree, fi.val_node))
                            fi.val_src
                        else
                            try std.fmt.allocPrint(a, "({s})", .{fi.val_src});
                        try sub_eds.append(a, .{
                            .start = tok_st - b_start,
                            .end = tok_en - b_start,
                            .replacement = rep_expr,
                        });
                    } else {
                        all_proj_ok = false;
                        break;
                    }
                }
                if (!all_proj_ok or !found_use) continue;

                const b_slice = src_z[b_start..b_end];
                var out_b: std.ArrayListUnmanaged(u8) = .empty;
                var cur: usize = 0;
                for (sub_eds.items) |se| {
                    try out_b.appendSlice(a, b_slice[cur..se.start]);
                    try out_b.appendSlice(a, se.replacement);
                    cur = se.end;
                }
                try out_b.appendSlice(a, b_slice[cur..]);

                try eds.append(a, .{
                    .start = a_start,
                    .end = b_end,
                    .replacement = out_b.items,
                });
                stats.ssa_structs_scalarized += 1;
                si += 1;
            }
        }
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

/// Pass 5a: Elide trivial `const c2z_v0: T = c2z_in;` parameter aliases inside `c2zAfter*` helpers.
fn elideTrivialParamAliases(gpa: Allocator, src_z: [:0]const u8, stats: *C34Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2z_in") == null) return gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    const fns = try collectFnBodySlices(a, &tree);

    for (fns) |fe| {
        var scratch: [2]Ast.Node.Index = undefined;
        const stmts = blockStatements(&tree, fe.body, &scratch) orelse continue;
        if (stmts.len < 2) continue;
        const s0 = stmts[0];
        const vd = tree.fullVarDecl(s0) orelse continue;
        if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const")) continue;
        const ntk = vd.ast.mut_token + 1;
        if (tags[ntk] != .identifier) continue;
        const vnm = tree.tokenSlice(ntk);
        if (!std.mem.eql(u8, vnm, "c2z_v0")) continue;
        const in_n = unwrapParens(&tree, vd.ast.init_node.unwrap() orelse continue);
        if (tree.nodeTag(in_n) != .identifier or !std.mem.eql(u8, tree.getNodeSource(in_n), "c2z_in")) continue;

        const d_start = astNodeByteStart(&tree, s0);
        const d_end = stmtEndWithSemicolon(&tree, s0);
        // Ensure `c2z_in` isn't shadowed in the rest of the body
        if (countIdentUsesInRange(&tree, tree.lastToken(s0) + 1, fe.bl, "c2z_in", 0, 0) != 0) continue;

        try eds.append(a, .{ .start = d_start, .end = d_end, .replacement = "" });
        var tk = tree.lastToken(s0) + 1;
        while (tk <= fe.bl) : (tk += 1) {
            if (tags[tk] == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), "c2z_v0")) {
                if (tk > 0 and tags[tk - 1] == .period) continue;
                const st = tree.tokenStart(tk);
                try eds.append(a, .{ .start = st, .end = st + "c2z_v0".len, .replacement = "c2z_in" });
            }
        }
        stats.aliases_elided += 1;
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

/// Pass 5b: Unframe straight-line single-assignment `C2zFrameK` / `C2zLfK` frames into direct `const`
/// bindings inside the body when NO field is address-taken and EVERY field is assigned exactly once
/// at top level of the body (preserving `0` function-local `var`s).
fn unframeSingleAssignStackFrames(gpa: Allocator, src_z: [:0]const u8, stats: *C34Stats) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "c2zWithStack(") == null) return gpa.dupeSentinel(u8, src_z, 0);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

    const FrameInfo = struct {
        name: []const u8,
        decl_node: Ast.Node.Index,
        field_names: []const []const u8,
        field_types: []const []const u8,
    };
    var frames: std.StringHashMapUnmanaged(FrameInfo) = .empty;
    for (tree.rootDecls()) |rd| {
        const vd = tree.fullVarDecl(rd) orelse continue;
        if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const")) continue;
        const ntk = vd.ast.mut_token + 1;
        if (tags[ntk] != .identifier) continue;
        const nm = tree.tokenSlice(ntk);
        if (!std.mem.startsWith(u8, nm, "C2zFrame") and !std.mem.startsWith(u8, nm, "C2zLf")) continue;
        const in_n = vd.ast.init_node.unwrap() orelse continue;
        var cdb: [2]Ast.Node.Index = undefined;
        const cd = tree.fullContainerDecl(&cdb, unwrapParens(&tree, in_n)) orelse continue;
        if (tags[cd.ast.main_token] != .keyword_struct) continue;
        if (cd.ast.members.len == 0 or cd.ast.members.len > 16) continue;
        var fnames: std.ArrayListUnmanaged([]const u8) = .empty;
        var ftypes: std.ArrayListUnmanaged([]const u8) = .empty;
        var f_ok = true;
        for (cd.ast.members) |m| {
            const cf = tree.fullContainerField(m) orelse {
                f_ok = false;
                break;
            };
            if (cf.ast.tuple_like) {
                f_ok = false;
                break;
            }
            const tn = cf.ast.type_expr.unwrap() orelse {
                f_ok = false;
                break;
            };
            try fnames.append(a, tree.tokenSlice(cf.ast.main_token));
            try ftypes.append(a, std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n"));
        }
        if (!f_ok) continue;
        try frames.put(a, nm, .{
            .name = nm,
            .decl_node = rd,
            .field_names = fnames.items,
            .field_types = ftypes.items,
        });
    }
    if (frames.count() == 0) return gpa.dupeSentinel(u8, src_z, 0);

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var unframed_bodies: std.StringHashMapUnmanaged(struct {
        frame_name: []const u8,
        body_decl: Ast.Node.Index,
        new_body_inner: []const u8,
    }) = .empty;

    const fns = try collectFnBodySlices(a, &tree);
    for (fns) |fe| {
        var fbp: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbp, fe.fn_proto) orelse continue;
        const fnt = fp.name_token orelse continue;
        const fnm = tree.tokenSlice(fnt);
        if (!std.mem.startsWith(u8, fnm, "c2zBody") and !std.mem.startsWith(u8, fnm, "c2zLfBody")) continue;

        var pit = fp.iterate(&tree);
        const p0 = pit.next() orelse continue;
        const p0_nt = p0.name_token orelse continue;
        const ws_var = tree.tokenSlice(p0_nt);
        const p0_te = p0.type_expr orelse continue;
        const p0_ts = std.mem.trim(u8, tree.getNodeSource(p0_te), " \t\r\n");
        if (p0_ts.len < 2 or p0_ts[0] != '*') continue;
        const fr_nm = std.mem.trim(u8, p0_ts[1..], " \t\r\n");
        const fi = frames.get(fr_nm) orelse continue;

        // Check every reference to `ws_var` in `fe`:
        // - Must NEVER be address-taken (`&ws_var` or `&ws_var.f`)
        // - Must NEVER be passed as a whole pointer (`foo(ws_var)`)
        // - Every write `ws_var.f = expr;` must be a top-level statement in `fe.body`, at most 1 write per field
        // - No nested sub-field mutation `ws_var.f.sub = ...` or `ws_var.f[i] = ...`
        var scratch: [2]Ast.Node.Index = undefined;
        const top_stmts = blockStatements(&tree, fe.body, &scratch) orelse continue;
        var top_assigns: std.StringHashMapUnmanaged(Ast.Node.Index) = .empty;
        var write_counts: std.StringHashMapUnmanaged(usize) = .empty;
        var top_stmt_set: std.AutoHashMapUnmanaged(Ast.Node.Index, void) = .empty;
        for (top_stmts) |ts| try top_stmt_set.put(a, ts, {});

        var can_unframe = true;
        for (fe.nodes) |nd| {
            switch (tree.nodeTag(nd)) {
                .address_of => {
                    const sub_s = tree.getNodeSource(tree.nodeData(nd).node);
                    if (std.mem.indexOf(u8, sub_s, ws_var) != null) {
                        can_unframe = false;
                        break;
                    }
                },
                .assign, .assign_add, .assign_add_wrap, .assign_sub, .assign_sub_wrap, .assign_mul, .assign_mul_wrap, .assign_div, .assign_mod, .assign_bit_and, .assign_bit_or, .assign_bit_xor, .assign_shl, .assign_shr => {
                    const lhs, _ = tree.nodeData(nd).node_and_node;
                    const lhs_s = std.mem.trim(u8, tree.getNodeSource(lhs), " \t\r\n");
                    if (std.mem.indexOf(u8, lhs_s, ws_var) != null) {
                        if (tree.nodeTag(nd) != .assign or !top_stmt_set.contains(nd) or tree.nodeTag(lhs) != .field_access) {
                            can_unframe = false;
                            break;
                        }
                        const fa_lhs, const fld_tok = tree.nodeData(lhs).node_and_token;
                        if (tree.nodeTag(fa_lhs) != .identifier or !std.mem.eql(u8, tree.getNodeSource(fa_lhs), ws_var)) {
                            can_unframe = false;
                            break;
                        }
                        const fld_nm = tree.tokenSlice(fld_tok);
                        const wc = (write_counts.get(fld_nm) orelse 0) + 1;
                        try write_counts.put(a, fld_nm, wc);
                        if (wc > 1) {
                            can_unframe = false;
                            break;
                        }
                        try top_assigns.put(a, fld_nm, nd);
                    }
                },
                else => {},
            }
        }
        if (!can_unframe) continue;

        // Every read of `ws_var.f` must occur strictly AFTER its single top-level assignment (or if never assigned, defaults to 0/zeroes)
        // and `ws_var` must ONLY appear as `ws_var.<known_field>`!
        var field_type_map: std.StringHashMapUnmanaged([]const u8) = .empty;
        for (fi.field_names, fi.field_types) |fn_i, ft_i| try field_type_map.put(a, fn_i, ft_i);

        var body_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
        const b_open = tree.tokenStart(fe.bf) + 1;
        const b_close = tree.tokenStart(fe.bl);

        var tk = fe.bf;
        while (tk <= fe.bl) : (tk += 1) {
            if (tags[tk] != .identifier) continue;
            if (tk > 0 and tags[tk - 1] == .period) continue;
            if (!std.mem.eql(u8, tree.tokenSlice(tk), ws_var)) continue;
            if (tk + 2 > fe.bl or tags[tk + 1] != .period or tags[tk + 2] != .identifier) {
                can_unframe = false;
                break;
            }
            const fld_nm = tree.tokenSlice(tk + 2);
            const fty = field_type_map.get(fld_nm) orelse {
                can_unframe = false;
                break;
            };
            const tok_st = tree.tokenStart(tk);
            const tok_en = tree.tokenStart(tk + 2) + fld_nm.len;
            const assign_nd = top_assigns.get(fld_nm) orelse {
                // Read without ever assigning -> initialized by c2zZeroes
                can_unframe = false;
                break;
            };
            const a_st = astNodeByteStart(&tree, assign_nd);
            const a_en = astNodeByteEnd(&tree, assign_nd);
            if (tok_st == a_st) {
                // This is the LHS of the single top-level assignment -> `const c2z_u_<fld>: <fty>`
                try body_eds.append(a, .{
                    .start = tok_st - b_open,
                    .end = tok_en - b_open,
                    .replacement = try std.fmt.allocPrint(a, "const c2z_u_{s}: {s}", .{ fld_nm, fty }),
                });
            } else if (tok_st >= a_en) {
                // Read strictly after assignment -> `c2z_u_<fld>`
                try body_eds.append(a, .{
                    .start = tok_st - b_open,
                    .end = tok_en - b_open,
                    .replacement = try std.fmt.allocPrint(a, "c2z_u_{s}", .{fld_nm}),
                });
            } else {
                // Read BEFORE assignment (or inside its own RHS) -> cannot unframe to const
                can_unframe = false;
                break;
            }
        }
        if (!can_unframe or body_eds.items.len == 0) continue;

        // Render unframed body
        std.mem.sort(sota.SpanEdit, body_eds.items, {}, struct {
            fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
                return lhs.start < rhs.start;
            }
        }.less);
        const body_inner = src_z[b_open..b_close];
        var new_body: std.ArrayListUnmanaged(u8) = .empty;
        var cur: usize = 0;
        for (body_eds.items) |be| {
            try new_body.appendSlice(a, body_inner[cur..be.start]);
            try new_body.appendSlice(a, be.replacement);
            cur = be.end;
        }
        try new_body.appendSlice(a, body_inner[cur..]);

        try unframed_bodies.put(a, fnm, .{
            .frame_name = fr_nm,
            .body_decl = fe.decl,
            .new_body_inner = new_body.items,
        });
    }

    if (unframed_bodies.count() == 0) return gpa.dupeSentinel(u8, src_z, 0);

    // Inline each unframed body directly into its single caller (`return c2zWithStack(Fr, Ret, ..., .{ args }, bodyFn);`)
    for (fns) |fe| {
        var scratch: [2]Ast.Node.Index = undefined;
        const stmts = blockStatements(&tree, fe.body, &scratch) orelse continue;
        if (stmts.len != 1 or tree.nodeTag(stmts[0]) != .@"return") continue;
        const rv = tree.nodeData(stmts[0]).opt_node.unwrap() orelse continue;
        const u_rv = unwrapParens(&tree, rv);
        switch (tree.nodeTag(u_rv)) {
            .call, .call_comma, .call_one, .call_one_comma => {
                var cb: [1]Ast.Node.Index = undefined;
                const fc = tree.fullCall(&cb, u_rv) orelse continue;
                const callee = unwrapParens(&tree, fc.ast.fn_expr);
                if (tree.nodeTag(callee) != .identifier or !std.mem.eql(u8, tree.getNodeSource(callee), "c2zWithStack")) continue;
                if (fc.ast.params.len != 5) continue;
                const bfn_nm = std.mem.trim(u8, tree.getNodeSource(fc.ast.params[4]), " \t\r\n");
                const ub = unframed_bodies.get(bfn_nm) orelse continue;

                // Verify `bfn_nm` is only referenced twice in the entire file (decl + this call)
                var bfn_refs: usize = 0;
                var fr_refs: usize = 0;
                var tk: Ast.TokenIndex = 0;
                while (tk < ntoks) : (tk += 1) {
                    if (tags[tk] != .identifier) continue;
                    const s = tree.tokenSlice(tk);
                    if (std.mem.eql(u8, s, bfn_nm)) bfn_refs += 1;
                    if (std.mem.eql(u8, s, ub.frame_name)) fr_refs += 1;
                }
                if (bfn_refs != 2) continue;

                // Replace caller's body with `ub.new_body_inner`
                try eds.append(a, .{
                    .start = tree.tokenStart(fe.bf) + 1,
                    .end = tree.tokenStart(fe.bl),
                    .replacement = ub.new_body_inner,
                });
                // Delete body helper decl
                {
                    const st = astNodeByteStart(&tree, ub.body_decl);
                    var en = astNodeByteEnd(&tree, ub.body_decl);
                    if (en < src_z.len and src_z[en] == '\n') en += 1;
                    try eds.append(a, .{ .start = st, .end = en, .replacement = "" });
                }
                // Delete frame struct decl if only referenced by decl + body param + c2zWithStack (3 or 4 if c2zZeroes(Fr))
                if (fr_refs <= 4) {
                    const fi = frames.get(ub.frame_name).?;
                    const st = astNodeByteStart(&tree, fi.decl_node);
                    var en = stmtEndWithSemicolon(&tree, fi.decl_node);
                    if (en < src_z.len and src_z[en] == '\n') en += 1;
                    try eds.append(a, .{ .start = st, .end = en, .replacement = "" });
                }
                stats.frames_unframed += 1;
            },
            else => {},
        }
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

/// Run a single Cycle 34 SSA recovery sub-pass (`0..5`) for fine-grained Sema-gated fallback.
pub fn recoverStructuredSsaSinglePass(gpa: Allocator, src_z: [:0]const u8, pass_idx: u8, stats_out: ?*C34Stats) ![:0]u8 {
    var st: C34Stats = .{};
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);
    switch (pass_idx) {
        0 => {
            const next = try pruneDeadBranchesAndUnreachableReturns(gpa, cur, &st);
            gpa.free(cur);
            cur = next;
        },
        1 => {
            const next = try unboxSingleFieldStepState(gpa, cur, &st);
            gpa.free(cur);
            cur = next;
        },
        2 => {
            var iter: usize = 0;
            while (iter < 8) : (iter += 1) {
                const before = st.ssa_chains_fused;
                const next = try fuseSingleUseSsaStructChainsOnce(gpa, cur, &st);
                gpa.free(cur);
                cur = next;
                if (st.ssa_chains_fused == before) break;
            }
        },
        3 => {
            const next = try scalarizeSingleUseSsaStruct(gpa, cur, &st);
            gpa.free(cur);
            cur = next;
        },
        4 => {
            const next = try elideTrivialParamAliases(gpa, cur, &st);
            gpa.free(cur);
            cur = next;
        },
        5 => {
            const next = try unframeSingleAssignStackFrames(gpa, cur, &st);
            gpa.free(cur);
            cur = next;
        },
        else => {},
    }
    if (stats_out) |p| p.* = st;
    return cur;
}

/// Top-level Cycle 34 Structured SSA Recovery pipeline.
pub fn recoverStructuredSsaEx(gpa: Allocator, src_z: [:0]const u8, stats_out: ?*C34Stats) ![:0]u8 {
    var st: C34Stats = .{};
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    // 1. Prune dead `if (!(true)) return`, `if (false) {}`, and unreachable `return undefined;`
    {
        const next = try pruneDeadBranchesAndUnreachableReturns(gpa, cur, &st);
        gpa.free(cur);
        cur = next;
    }

    // 2. Unbox single-field `C2zStepStK = struct { s0: InnerT }` wrappers
    {
        const next = try unboxSingleFieldStepState(gpa, cur, &st);
        gpa.free(cur);
        cur = next;
    }

    // 3. Fixed-point SSA struct-copy chain fusion (up to 8 passes)
    var iter: usize = 0;
    while (iter < 8) : (iter += 1) {
        const before = st.ssa_chains_fused;
        const next = try fuseSingleUseSsaStructChainsOnce(gpa, cur, &st);
        gpa.free(cur);
        cur = next;
        if (st.ssa_chains_fused == before) break;
    }

    // 4. Scalarize single-use field-projected `c2z_vK` temporaries
    {
        const next = try scalarizeSingleUseSsaStruct(gpa, cur, &st);
        gpa.free(cur);
        cur = next;
    }

    // 5a. Elide trivial `const c2z_v0: T = c2z_in;` parameter aliases
    {
        const next = try elideTrivialParamAliases(gpa, cur, &st);
        gpa.free(cur);
        cur = next;
    }

    // 5b. Unframe single-assignment straight-line `C2zFrameK` / `C2zLfK` frames into direct `const` bindings
    {
        const next = try unframeSingleAssignStackFrames(gpa, cur, &st);
        gpa.free(cur);
        cur = next;
    }

    if (stats_out) |p| p.* = st;
    return cur;
}

pub fn recoverStructuredSsa(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return recoverStructuredSsaEx(gpa, src_z, null);
}

test "C34 recoverStructuredSsa unboxes C2zStepSt, fuses SSA chains, prunes dead guards/undefined, and unframes single-assign frames" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {
        \\    var c2zF: FrameT = init_val;
        \\    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);
        \\}
        \\pub inline fn c2zZeroes(comptime T: type) T { return @import("std").mem.zeroes(T); }
        \\const C2zWs0 = struct { f0_d: usize, f1_s: usize };
        \\const C2zStepSt1 = struct { s0: C2zWs0 };
        \\inline fn c2zStepLoop1(c2zSt: *C2zStepSt1, limit: anytype) usize {
        \\    c2z_lp: while (true) {
        \\        const c2z_v0 = c2zSt.s0;
        \\        if (!(true)) return 0;
        \\        const c2z_v1: C2zWs0 = C2zWs0{ .f0_d = c2z_v0.f0_d + 8, .f1_s = c2z_v0.f1_s };
        \\        const c2z_v2: C2zWs0 = C2zWs0{ .f0_d = c2z_v1.f0_d, .f1_s = c2z_v1.f1_s + 8 };
        \\        if (!(c2z_v2.f0_d < limit)) return c2z_v2.f1_s;
        \\        { c2zSt.* = .{ .s0 = c2z_v2 }; continue :c2z_lp; }
        \\    }
        \\    return undefined;
        \\}
        \\inline fn c2zStep0(c2z_v0: C2zWs0, limit: anytype) usize {
        \\    return c2zWithStack(C2zStepSt1, usize, .{ .s0 = c2z_v0 }, .{ limit }, c2zStepLoop1);
        \\}
        \\const C2zFrame0 = struct { f0_x: i32, f1_y: i32 };
        \\pub fn addTwice(a: i32, b: i32) i32 {
        \\    return c2zWithStack(C2zFrame0, i32, c2zZeroes(C2zFrame0), .{ a, b }, c2zBody0);
        \\}
        \\fn c2zBody0(c2z_ws: *C2zFrame0, a: anytype, b: anytype) i32 {
        \\    c2z_ws.f0_x = a + b;
        \\    c2z_ws.f1_y = c2z_ws.f0_x * 2;
        \\    if (false) {}
        \\    return c2z_ws.f1_y;
        \\}
        \\
    ;
    var st: C34Stats = .{};
    const out = try recoverStructuredSsaEx(gpa, sample, &st);
    defer gpa.free(out);

    try std.testing.expectEqual(@as(usize, 2), st.dead_guards_removed);
    try std.testing.expectEqual(@as(usize, 1), st.dead_undef_returns_removed);
    try std.testing.expectEqual(@as(usize, 1), st.step_wrappers_unboxed);
    try std.testing.expectEqual(@as(usize, 1), st.ssa_chains_fused);
    try std.testing.expectEqual(@as(usize, 1), st.frames_unframed);

    try std.testing.expect(std.mem.indexOf(u8, out, "C2zStepSt1") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "if (!(true))") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "if (false) {}") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "return undefined;") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "const c2z_v1:") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "C2zFrame0") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "const c2z_u_f0_x: i32 = a + b;") != null);
    try std.testing.expectEqual(@as(usize, 0), try c30.countFnLocalVars(gpa, out));
}
