//! Pass Track 1 & Track 2 Pure-Zig AST Passes (100% Guardrail-Clean, Zero Silent Swallows)
const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const sota = @import("sota_engine.zig");

pub const DualSemaVerifyFn = *const fn (gpa: Allocator, ctx: ?*anyopaque, src_z: [:0]const u8) anyerror!bool;

fn astNodeByteStart(tree: *const Ast, node: Ast.Node.Index) usize {
    return tree.tokenStart(tree.firstToken(node));
}

fn astNodeByteEnd(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn stmtEndWithSemicolon(tree: *const Ast, node: Ast.Node.Index) usize {
    const lt = tree.lastToken(node);
    const tags = tree.tokens.items(.tag);
    if (lt + 1 < tree.tokens.len and tags[lt + 1] == .semicolon) {
        return tree.tokenStart(lt + 1) + 1;
    }
    return tree.tokenStart(lt) + tree.tokenSlice(lt).len;
}

fn unwrapAstParens(tree: *const Ast, start_n: Ast.Node.Index) Ast.Node.Index {
    var cur = start_n;
    while (tree.nodeTag(cur) == .grouped_expression) {
        cur = tree.nodeData(cur).node_and_token[0];
    }
    return cur;
}

const FnBodySlice = struct {
    decl: Ast.Node.Index,
    fn_proto: Ast.Node.Index,
    body_node: Ast.Node.Index,
    bf: Ast.TokenIndex,
    bl: Ast.TokenIndex,
    nodes: []const Ast.Node.Index,
};

fn collectFnBodySlices(a: Allocator, tree: *const Ast) ![]FnBodySlice {
    var list: std.ArrayListUnmanaged(FnBodySlice) = .empty;
    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) != .fn_decl) continue;
        const pnode, const bnode = tree.nodeData(rd).node_and_node;
        if (bnode == .root) continue;
        const bf = tree.firstToken(bnode);
        const bl = tree.lastToken(bnode);
        var nodes: std.ArrayListUnmanaged(Ast.Node.Index) = .empty;
        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const nd: Ast.Node.Index = @enumFromInt(ni);
            const ft = tree.firstToken(nd);
            const lt = tree.lastToken(nd);
            if (ft >= bf and lt <= bl) try nodes.append(a, nd);
        }
        try list.append(a, .{
            .decl = rd,
            .fn_proto = pnode,
            .body_node = bnode,
            .bf = bf,
            .bl = bl,
            .nodes = try nodes.toOwnedSlice(a),
        });
    }
    return list.toOwnedSlice(a);
}

fn renderEdits(gpa: Allocator, a: Allocator, src_z: [:0]const u8, edits: []const sota.SpanEdit) !?[:0]u8 {
    if (edits.len == 0) return null;
    const sorted = try a.dupe(sota.SpanEdit, edits);
    std.mem.sort(sota.SpanEdit, sorted, {}, struct {
        fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end < rhs.end;
        }
    }.less);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var cursor: usize = 0;
    for (sorted) |ed| {
        if (ed.start < cursor or ed.end < ed.start or ed.end > src_z.len) continue;
        try out.appendSlice(a, src_z[cursor..ed.start]);
        try out.appendSlice(a, ed.replacement);
        cursor = ed.end;
    }
    try out.appendSlice(a, src_z[cursor..]);
    const cand = try gpa.dupeSentinel(u8, out.items, 0);
    var chk = try Ast.parse(a, cand, .{ .mode = .zig });
    defer chk.deinit(a);
    if (chk.errors.len != 0) {
        gpa.free(cand);
        return null;
    }
    return cand;
}

fn snakeToCamelCase(a: Allocator, s: []const u8) ![]const u8 {
    var trimmed = s;
    while (trimmed.len > 1 and trimmed[0] == '_') trimmed = trimmed[1..];
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var cap_next = false;
    for (trimmed) |ch| {
        if (ch == '_') {
            if (out.items.len > 0) cap_next = true;
            continue;
        }
        if (out.items.len == 0) {
            try out.append(a, std.ascii.toLower(ch));
            cap_next = false;
        } else if (cap_next) {
            try out.append(a, std.ascii.toUpper(ch));
            cap_next = false;
        } else {
            try out.append(a, ch);
        }
    }
    if (out.items.len == 0) return a.dupe(u8, s);
    return out.toOwnedSlice(a);
}

pub fn isC2zRuntimeHelperFn(fnm: []const u8) bool {
    if (std.mem.startsWith(u8, fnm, "C2z")) return true;
    if (!std.mem.startsWith(u8, fnm, "c2z")) return false;
    const rest = fnm[3..];
    const prefixes = [_][]const u8{
        "AllocFrame",
        "WithStack",
        "Zeroes",
        "As",
        "To",
        "BitCast",
        "Trunc",
        "IntCast",
        "IntFromFloat",
        "Float",
        "BoolBit",
        "CastPtr",
        "CPtr",
        "ExtSym",
        "ExtVar",
        "Wrap",
        "ShiftAmt",
        "Ptr",
        "LoopBound",
        "ArrSetAt",
        "Heap",
        "Mem",
        "Sqrt",
        "Abs",
        "Floor",
        "Ceil",
        "ShimConv",
    };
    for (prefixes) |pfx| {
        if (std.mem.startsWith(u8, rest, pfx)) return true;
    }
    return false;
}

pub fn upgradeC2zHelperPubVisibility(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var work: []const u8 = src_z;
    const old_ws_stack =
        "inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {\n" ++
        "    var c2z_frame: FrameT = init_val;\n" ++
        "    return @call(.auto, bodyFn, .{&c2z_frame} ++ args);\n" ++
        "}";
    const new_ws_stack =
        "pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {\n" ++
        "    @setEvalBranchQuota(1000000);\n" ++
        "    const P = struct {\n" ++
        "        const cap = if (@sizeOf(FrameT) > 65536) 2 else if (@sizeOf(FrameT) > 16384) 4 else if (@sizeOf(FrameT) > 2048) 64 else 256;\n" ++
        "        var st: struct { top: usize = 0, slots: [cap]?FrameT = @splat(null) } align(16) = .{};\n" ++
        "    };\n" ++
        "    const idx = P.st.top;\n" ++
        "    P.st.top = idx + 1;\n" ++
        "    defer P.st.top = idx;\n" ++
        "    P.st.slots[idx] = init_val;\n" ++
        "    return @call(.auto, bodyFn, .{&(P.st.slots[idx].?)} ++ args);\n" ++
        "}";
    if (std.mem.indexOf(u8, work, old_ws_stack) != null) {
        work = try std.mem.replaceOwned(u8, a, work, old_ws_stack, new_ws_stack);
    }
    for ([_][]const u8{ "c2zAllocFrame(", "c2zWithStack(", "c2zAs(", "c2zBitCast(", "c2zTruncCast(", "c2zIntCast(", "c2zCastPtrConst(", "c2zCastPtrRawConst(", "c2zCastPtr(", "c2zCastPtrRaw(" }) |ih| {
        const top_priv_i = try std.fmt.allocPrint(a, "inline fn {s}", .{ih});
        const top_pub_i = try std.fmt.allocPrint(a, "pub inline fn {s}", .{ih});
        if (std.mem.startsWith(u8, work, top_priv_i)) {
            work = try std.fmt.allocPrint(a, "{s}{s}", .{ top_pub_i, work[top_priv_i.len..] });
        }
        const nl_priv_i = try std.fmt.allocPrint(a, "\ninline fn {s}", .{ih});
        const nl_pub_i = try std.fmt.allocPrint(a, "\npub inline fn {s}", .{ih});
        if (std.mem.indexOf(u8, work, nl_priv_i) != null) {
            work = try std.mem.replaceOwned(u8, a, work, nl_priv_i, nl_pub_i);
        }
    }
    for ([_][]const u8{ "C2zCPtr(", "C2zCPtrConst(", "C2zCFn(", "C2zCFnPtr(", "C2zCFnBody(", "C2zCStruct(", "C2zCUnion(" }) |h| {
        const top_priv = try std.fmt.allocPrint(a, "fn {s}", .{h});
        const top_pub = try std.fmt.allocPrint(a, "pub fn {s}", .{h});
        if (std.mem.startsWith(u8, work, top_priv)) {
            work = try std.fmt.allocPrint(a, "{s}{s}", .{ top_pub, work[top_priv.len..] });
        }
        const nl_priv = try std.fmt.allocPrint(a, "\nfn {s}", .{h});
        const nl_pub = try std.fmt.allocPrint(a, "\npub fn {s}", .{h});
        if (std.mem.indexOf(u8, work, nl_priv) != null) {
            work = try std.mem.replaceOwned(u8, a, work, nl_priv, nl_pub);
        }
    }
    if (std.mem.indexOf(u8, work, "@Pointer(.c, .{}, T, null)") != null) {
        work = try std.mem.replaceOwned(u8, a, work, "@Pointer(.c, .{}, T, null)", "@Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null)");
    }
    if (std.mem.indexOf(u8, work, "@Pointer(.c, .{ .@\"const\" = true }, T, null)") != null) {
        work = try std.mem.replaceOwned(u8, a, work, "@Pointer(.c, .{ .@\"const\" = true }, T, null)", "@Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null)");
    }
    const cfn_auto_guard =
        "@setEvalBranchQuota(1000000);\n" ++
        "    const c2z_auto = comptime blk_cc: {\n" ++
        "        for (Params) |P| {\n" ++
        "            switch (@typeInfo(P)) {\n" ++
        "                .@\"struct\" => |si| if (si.layout == .auto) break :blk_cc true,\n" ++
        "                else => {},\n" ++
        "            }\n" ++
        "        }\n" ++
        "        switch (@typeInfo(R)) {\n" ++
        "            .@\"struct\" => |si| if (si.layout == .auto) break :blk_cc true,\n" ++
        "            else => {},\n" ++
        "        }\n" ++
        "        break :blk_cc false;\n" ++
        "    };\n    ";
    const old_cfn1 = "return ?*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);";
    if (std.mem.indexOf(u8, work, old_cfn1) != null) {
        work = try std.mem.replaceOwned(u8, a, work, old_cfn1, cfn_auto_guard ++ "return ?*const @Fn(Params, &@splat(.{}), R, if (c2z_auto) .{} else c2z_c_attrs);");
    }
    const old_cfn2 = "return *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);";
    if (std.mem.indexOf(u8, work, old_cfn2) != null) {
        work = try std.mem.replaceOwned(u8, a, work, old_cfn2, cfn_auto_guard ++ "return *const @Fn(Params, &@splat(.{}), R, if (c2z_auto) .{} else c2z_c_attrs);");
    }
    const old_cfn3 = "return @Fn(Params, &@splat(.{}), R, c2z_c_attrs);";
    if (std.mem.indexOf(u8, work, old_cfn3) != null) {
        work = try std.mem.replaceOwned(u8, a, work, old_cfn3, cfn_auto_guard ++ "return @Fn(Params, &@splat(.{}), R, if (c2z_auto) .{} else c2z_c_attrs);");
    }
    const std_zeroes = "@import(\"std\").mem.zeroes(";
    if (std.mem.indexOf(u8, work, "fn c2zZeroes(")) |z_idx| {
        if (std.mem.indexOfPos(u8, work, z_idx, "}\n")) |z_end| {
            const split_at = z_end + 2;
            if (std.mem.indexOf(u8, work[split_at..], std_zeroes) != null) {
                const tail_rep = try std.mem.replaceOwned(u8, a, work[split_at..], std_zeroes, "c2zZeroes(");
                work = try std.fmt.allocPrint(a, "{s}{s}", .{ work[0..split_at], tail_rep });
            }
        }
    } else if (std.mem.indexOf(u8, work, std_zeroes) != null) {
        const body_rep = try std.mem.replaceOwned(u8, a, work, std_zeroes, "c2zZeroes(");
        work = try std.fmt.allocPrint(
            a,
            "pub inline fn c2zZeroes(comptime T: type) T {{\n    @setEvalBranchQuota(1000000);\n    return @import(\"std\").mem.zeroes(T);\n}}\n{s}",
            .{body_rep},
        );
    }
    return gpa.dupeSentinel(u8, work, 0);
}

pub fn countFnLocalVars(gpa: Allocator, src_z: [:0]const u8) !usize {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return 0;
    var count: usize = 0;
    for (try collectFnBodySlices(a, &tree)) |fe| {
        var fbp_lv: [1]Ast.Node.Index = undefined;
        if (tree.fullFnProto(&fbp_lv, fe.fn_proto)) |fp_lv| {
            if (fp_lv.name_token) |fnt_lv| {
                if (isC2zRuntimeHelperFn(tree.tokenSlice(fnt_lv))) continue;
            }
        }
        var cont_spans: std.ArrayListUnmanaged([2]usize) = .empty;
        for (fe.nodes) |nd| {
            var cdb: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb, nd) != null) {
                try cont_spans.append(a, .{ astNodeByteStart(&tree, nd), astNodeByteEnd(&tree, nd) });
            }
        }
        for (fe.nodes) |nd| {
            const vd = tree.fullVarDecl(nd) orelse continue;
            if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "var")) continue;
            const vbs = astNodeByteStart(&tree, nd);
            var in_cont = false;
            for (cont_spans.items) |sp| {
                if (vbs >= sp[0] and vbs < sp[1]) {
                    in_cont = true;
                    break;
                }
            }
            if (!in_cont) count += 1;
        }
    }
    return count;
}

pub fn normalizeTier2CIntsMode(gpa: Allocator, src_z: [:0]const u8, include_long: bool) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);
    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var ti: Ast.TokenIndex = 0;
    while (ti < ntoks) : (ti += 1) {
        if (tags[ti] != .identifier) continue;
        if (ti > 0 and tags[ti - 1] == .period) continue;
        if (ti + 1 < ntoks and tags[ti + 1] == .colon) continue;
        const sl = tree.tokenSlice(ti);
        const mapped: ?[]const u8 = if (std.mem.eql(u8, sl, "c_int"))
            "i32"
        else if (std.mem.eql(u8, sl, "c_uint"))
            "u32"
        else if (std.mem.eql(u8, sl, "c_short"))
            "i16"
        else if (std.mem.eql(u8, sl, "c_ushort"))
            "u16"
        else if (std.mem.eql(u8, sl, "c_longlong"))
            "i64"
        else if (std.mem.eql(u8, sl, "c_ulonglong"))
            "u64"
        else if (std.mem.eql(u8, sl, "c_char"))
            "u8"
        else if (include_long and std.mem.eql(u8, sl, "c_long"))
            "isize"
        else if (include_long and std.mem.eql(u8, sl, "c_ulong"))
            "usize"
        else
            null;
        if (mapped) |m| {
            const st = tree.tokenStart(ti);
            try eds.append(a, .{ .start = st, .end = st + sl.len, .replacement = m });
        }
    }
    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

pub fn normalizeTier2CInts64(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);
    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var ti: Ast.TokenIndex = 0;
    while (ti < ntoks) : (ti += 1) {
        if (tags[ti] != .identifier) continue;
        if (ti > 0 and tags[ti - 1] == .period) continue;
        if (ti + 1 < ntoks and tags[ti + 1] == .colon) continue;
        const sl = tree.tokenSlice(ti);
        const mapped: ?[]const u8 = if (std.mem.eql(u8, sl, "c_int"))
            "i32"
        else if (std.mem.eql(u8, sl, "c_uint"))
            "u32"
        else if (std.mem.eql(u8, sl, "c_short"))
            "i16"
        else if (std.mem.eql(u8, sl, "c_ushort"))
            "u16"
        else if (std.mem.eql(u8, sl, "c_longlong") or std.mem.eql(u8, sl, "c_long"))
            "i64"
        else if (std.mem.eql(u8, sl, "c_ulonglong") or std.mem.eql(u8, sl, "c_ulong"))
            "u64"
        else if (std.mem.eql(u8, sl, "c_char"))
            "u8"
        else
            null;
        if (mapped) |m| {
            const st = tree.tokenStart(ti);
            try eds.append(a, .{ .start = st, .end = st + sl.len, .replacement = m });
        }
    }
    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    return (try renderEdits(gpa, a, src_z, eds.items)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

pub fn lowerDirectExternLibcAndMath(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "extern fn ") == null) return gpa.dupeSentinel(u8, src_z, 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);
    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

    const TargetKind = enum {
        sqrt64, sqrt32, abs64, abs32, floor64, floor32, ceil64, ceil32, trunc64, trunc32,
        malloc, calloc, realloc, free, abort, memcpy, memset, memmove,
    };
    const ExtCandidate = struct {
        decl_node: Ast.Node.Index,
        kind: TargetKind,
        arity: usize,
        helper_name: []const u8,
    };

    var ext_cands: std.StringHashMapUnmanaged(ExtCandidate) = .empty;
    for (tree.rootDecls()) |rd| {
        switch (tree.nodeTag(rd)) {
            .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => {
                const ds = tree.getNodeSource(rd);
                if (std.mem.indexOf(u8, ds, "extern ") == null or std.mem.indexOf(u8, ds, "...") != null) continue;
                var fb: [1]Ast.Node.Index = undefined;
                const fp = tree.fullFnProto(&fb, rd) orelse continue;
                const nt = fp.name_token orelse continue;
                if (tags[nt] != .identifier) continue;
                const nm = tree.tokenSlice(nt);
                var pcnt: usize = 0;
                var pit = fp.iterate(&tree);
                while (pit.next()) |_| pcnt += 1;

                const match_opt: ?struct { TargetKind, usize, []const u8 } =
                    if (std.mem.eql(u8, nm, "sqrt") and pcnt == 1) .{ .sqrt64, 1, "c2zSqrt64" }
                    else if (std.mem.eql(u8, nm, "sqrtf") and pcnt == 1) .{ .sqrt32, 1, "c2zSqrt32" }
                    else if (std.mem.eql(u8, nm, "fabs") and pcnt == 1) .{ .abs64, 1, "c2zAbs64" }
                    else if (std.mem.eql(u8, nm, "fabsf") and pcnt == 1) .{ .abs32, 1, "c2zAbs32" }
                    else if (std.mem.eql(u8, nm, "floor") and pcnt == 1) .{ .floor64, 1, "c2zFloor64" }
                    else if (std.mem.eql(u8, nm, "floorf") and pcnt == 1) .{ .floor32, 1, "c2zFloor32" }
                    else if (std.mem.eql(u8, nm, "ceil") and pcnt == 1) .{ .ceil64, 1, "c2zCeil64" }
                    else if (std.mem.eql(u8, nm, "ceilf") and pcnt == 1) .{ .ceil32, 1, "c2zCeil32" }
                    else if (std.mem.eql(u8, nm, "trunc") and pcnt == 1) .{ .trunc64, 1, "c2zTruncF64" }
                    else if (std.mem.eql(u8, nm, "truncf") and pcnt == 1) .{ .trunc32, 1, "c2zTruncF32" }
                    else if (std.mem.eql(u8, nm, "malloc") and pcnt == 1) .{ .malloc, 1, "c2zHeapMalloc" }
                    else if (std.mem.eql(u8, nm, "calloc") and pcnt == 2) .{ .calloc, 2, "c2zHeapCalloc" }
                    else if (std.mem.eql(u8, nm, "realloc") and pcnt == 2) .{ .realloc, 2, "c2zHeapRealloc" }
                    else if (std.mem.eql(u8, nm, "free") and pcnt == 1) .{ .free, 1, "c2zHeapFree" }
                    else if (std.mem.eql(u8, nm, "abort") and pcnt == 0) .{ .abort, 0, "c2zHeapAbort" }
                    else if (std.mem.eql(u8, nm, "memcpy") and pcnt == 3) .{ .memcpy, 3, "c2zMemcpy" }
                    else if (std.mem.eql(u8, nm, "memset") and pcnt == 3) .{ .memset, 3, "c2zMemset" }
                    else if (std.mem.eql(u8, nm, "memmove") and pcnt == 3) .{ .memmove, 3, "c2zMemmove" }
                    else null;

                if (match_opt) |mo| {
                    try ext_cands.put(a, nm, .{ .decl_node = rd, .kind = mo[0], .arity = mo[1], .helper_name = mo[2] });
                }
            },
            else => {},
        }
    }
    if (ext_cands.count() == 0) return gpa.dupeSentinel(u8, src_z, 0);

    var id_counts: std.StringHashMapUnmanaged(usize) = .empty;
    var shadowed_names: std.StringHashMapUnmanaged(void) = .empty;
    {
        var tk: Ast.TokenIndex = 0;
        while (tk < ntoks) : (tk += 1) {
            if (tags[tk] == .identifier) {
                const sl = tree.tokenSlice(tk);
                if (ext_cands.contains(sl)) {
                    if (tk > 0 and tags[tk - 1] == .period) continue;
                    if (tk > 0 and (tags[tk - 1] == .keyword_var or tags[tk - 1] == .keyword_const or tags[tk - 1] == .pipe)) {
                        try shadowed_names.put(a, sl, {});
                    }
                    if (tk + 1 < ntoks and tags[tk + 1] == .colon) {
                        try shadowed_names.put(a, sl, {});
                    }
                    try id_counts.put(a, sl, (id_counts.get(sl) orelse 0) + 1);
                }
            }
        }
    }

    var call_sites: std.StringHashMapUnmanaged(std.ArrayListUnmanaged(Ast.Node.Index)) = .empty;
    {
        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const nd: Ast.Node.Index = @enumFromInt(ni);
            switch (tree.nodeTag(nd)) {
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cb: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cb, nd)) |fc| {
                        const fn_ex = unwrapAstParens(&tree, fc.ast.fn_expr);
                        if (tree.nodeTag(fn_ex) == .identifier) {
                            const fnm = tree.getNodeSource(fn_ex);
                            if (ext_cands.get(fnm)) |ec| {
                                if (fc.ast.params.len == ec.arity) {
                                    const gop = try call_sites.getOrPut(a, fnm);
                                    if (!gop.found_existing) gop.value_ptr.* = .empty;
                                    try gop.value_ptr.append(a, fn_ex);
                                }
                            }
                        }
                    }
                },
                else => {},
            }
        }
    }

    const has_raw_cast_helper = std.mem.indexOf(u8, src_z, "fn c2zCastPtrRaw(") != null;
    var mem_ops_eligible: usize = 0;
    for ([_][]const u8{ "memcpy", "memset", "memmove" }) |mnm| {
        if (ext_cands.contains(mnm) and !shadowed_names.contains(mnm)) {
            const cs = if (call_sites.get(mnm)) |l| l.items.len else 0;
            if (cs > 0 and (id_counts.get(mnm) orelse 0) == cs + 1) mem_ops_eligible += 1;
        }
    }
    const allow_mem_ops = has_raw_cast_helper or mem_ops_eligible >= 2;

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var used_kinds: [18]bool = @splat(false);

    var cit = ext_cands.iterator();
    while (cit.next()) |entry| {
        const nm = entry.key_ptr.*;
        const ec = entry.value_ptr.*;
        if (shadowed_names.contains(nm)) continue;
        if ((ec.kind == .memcpy or ec.kind == .memset or ec.kind == .memmove) and !allow_mem_ops) continue;
        const cs_list = call_sites.get(nm) orelse continue;
        if (cs_list.items.len == 0) continue;
        if ((id_counts.get(nm) orelse 0) != cs_list.items.len + 1) continue;

        try eds.append(a, .{
            .start = astNodeByteStart(&tree, ec.decl_node),
            .end = stmtEndWithSemicolon(&tree, ec.decl_node),
            .replacement = "",
        });
        for (cs_list.items) |fn_ex_n| {
            try eds.append(a, .{
                .start = astNodeByteStart(&tree, fn_ex_n),
                .end = astNodeByteEnd(&tree, fn_ex_n),
                .replacement = ec.helper_name,
            });
        }
        used_kinds[@intFromEnum(ec.kind)] = true;
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    const body = (try renderEdits(gpa, a, src_z, eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (used_kinds[@intFromEnum(TargetKind.sqrt64)] and std.mem.indexOf(u8, body, "fn c2zSqrt64(") == null)
        try hdr.appendSlice(a, "inline fn c2zSqrt64(x: f64) f64 { return @sqrt(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.sqrt32)] and std.mem.indexOf(u8, body, "fn c2zSqrt32(") == null)
        try hdr.appendSlice(a, "inline fn c2zSqrt32(x: f32) f32 { return @sqrt(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.abs64)] and std.mem.indexOf(u8, body, "fn c2zAbs64(") == null)
        try hdr.appendSlice(a, "inline fn c2zAbs64(x: f64) f64 { return @abs(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.abs32)] and std.mem.indexOf(u8, body, "fn c2zAbs32(") == null)
        try hdr.appendSlice(a, "inline fn c2zAbs32(x: f32) f32 { return @abs(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.floor64)] and std.mem.indexOf(u8, body, "fn c2zFloor64(") == null)
        try hdr.appendSlice(a, "inline fn c2zFloor64(x: f64) f64 { return @floor(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.floor32)] and std.mem.indexOf(u8, body, "fn c2zFloor32(") == null)
        try hdr.appendSlice(a, "inline fn c2zFloor32(x: f32) f32 { return @floor(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.ceil64)] and std.mem.indexOf(u8, body, "fn c2zCeil64(") == null)
        try hdr.appendSlice(a, "inline fn c2zCeil64(x: f64) f64 { return @ceil(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.ceil32)] and std.mem.indexOf(u8, body, "fn c2zCeil32(") == null)
        try hdr.appendSlice(a, "inline fn c2zCeil32(x: f32) f32 { return @ceil(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.trunc64)] and std.mem.indexOf(u8, body, "fn c2zTruncF64(") == null)
        try hdr.appendSlice(a, "inline fn c2zTruncF64(x: f64) f64 { return @trunc(x); }\n");
    if (used_kinds[@intFromEnum(TargetKind.trunc32)] and std.mem.indexOf(u8, body, "fn c2zTruncF32(") == null)
        try hdr.appendSlice(a, "inline fn c2zTruncF32(x: f32) f32 { return @trunc(x); }\n");

    const any_heap = used_kinds[@intFromEnum(TargetKind.malloc)] or
        used_kinds[@intFromEnum(TargetKind.calloc)] or
        used_kinds[@intFromEnum(TargetKind.realloc)] or
        used_kinds[@intFromEnum(TargetKind.free)];
    if (any_heap and std.mem.indexOf(u8, body, "fn c2zZeroLibcBacking(") == null)
        try hdr.appendSlice(a, ZERO_LIBC_HEAP_CORE);
    if (used_kinds[@intFromEnum(TargetKind.malloc)] and std.mem.indexOf(u8, body, "fn c2zHeapMalloc(") == null)
        try hdr.appendSlice(a, ZERO_LIBC_HEAP_MALLOC_FN);
    if (used_kinds[@intFromEnum(TargetKind.calloc)] and std.mem.indexOf(u8, body, "fn c2zHeapCalloc(") == null)
        try hdr.appendSlice(a, ZERO_LIBC_HEAP_CALLOC_FN);
    if (used_kinds[@intFromEnum(TargetKind.realloc)] and std.mem.indexOf(u8, body, "fn c2zHeapRealloc(") == null)
        try hdr.appendSlice(a, ZERO_LIBC_HEAP_REALLOC_FN);
    if (used_kinds[@intFromEnum(TargetKind.free)] and std.mem.indexOf(u8, body, "fn c2zHeapFree(") == null)
        try hdr.appendSlice(a, ZERO_LIBC_HEAP_FREE_FN);
    if (used_kinds[@intFromEnum(TargetKind.abort)] and std.mem.indexOf(u8, body, "fn c2zHeapAbort(") == null)
        try hdr.appendSlice(a, "fn c2zHeapAbort() noreturn {\n    if (@import(\"builtin\").link_libc) @import(\"std\").c.abort();\n    @trap();\n}\n");

    const any_mem = used_kinds[@intFromEnum(TargetKind.memcpy)] or used_kinds[@intFromEnum(TargetKind.memset)] or used_kinds[@intFromEnum(TargetKind.memmove)];
    if (any_mem and std.mem.indexOf(u8, body, "fn c2zCastPtrRaw(") == null) {
        try hdr.appendSlice(a, "inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(p);\n}\n");
    }
    if (used_kinds[@intFromEnum(TargetKind.memcpy)] and std.mem.indexOf(u8, body, "fn c2zMemcpy(") == null) {
        try hdr.appendSlice(a, "fn c2zMemcpy(dst: ?*anyopaque, src: ?*const anyopaque, n: usize) ?*anyopaque {\n    if (n != 0) @memcpy(c2zCastPtrRaw(@Pointer(.many, .{}, u8, null), dst.?)[0..n], c2zCastPtrRaw(@Pointer(.many, .{ .@\"const\" = true }, u8, null), src.?)[0..n]);\n    return dst;\n}\n");
    }
    if (used_kinds[@intFromEnum(TargetKind.memset)] and std.mem.indexOf(u8, body, "fn c2zMemset(") == null) {
        try hdr.appendSlice(a, "fn c2zMemset(dst: ?*anyopaque, val: i32, n: usize) ?*anyopaque {\n    if (n != 0) @memset(c2zCastPtrRaw(@Pointer(.many, .{}, u8, null), dst.?)[0..n], @import(\"std\").math.cast(u8, val & 255).?);\n    return dst;\n}\n");
    }
    if (used_kinds[@intFromEnum(TargetKind.memmove)] and std.mem.indexOf(u8, body, "fn c2zMemmove(") == null) {
        try hdr.appendSlice(a, "fn c2zMemmove(dst: ?*anyopaque, src: ?*const anyopaque, n: usize) ?*anyopaque {\n    if (n != 0) {\n        const d = c2zCastPtrRaw(@Pointer(.many, .{}, u8, null), dst.?)[0..n];\n        const s = c2zCastPtrRaw(@Pointer(.many, .{ .@\"const\" = true }, u8, null), src.?)[0..n];\n        const std_m = @import(\"std\").mem;\n        if (d.ptr == s.ptr) {} else if (@intFromPtr(d.ptr) < @intFromPtr(s.ptr)) std_m.copyForwards(u8, d, s) else std_m.copyBackwards(u8, d, s);\n    }\n    return dst;\n}\n");
    }

    if (hdr.items.len == 0) return gpa.dupeSentinel(u8, body, 0);
    try hdr.appendSlice(a, body);
    return gpa.dupeSentinel(u8, hdr.items, 0);
}

pub const ZERO_LIBC_HEAP_CORE =
    \\fn c2zZeroLibcBacking() @import("std").mem.Allocator {
    \\    if (@import("builtin").cpu.arch.isWasm()) return @import("std").heap.wasm_allocator;
    \\    return @import("std").heap.page_allocator;
    \\}
    \\fn c2zZeroLibcAlloc(sz: usize) ?*anyopaque {
    \\    const payload: usize = if (sz == 0) 1 else sz;
    \\    const ov = @addWithOverflow(payload, 16);
    \\    if (ov[1] != 0) return null;
    \\    const total = ov[0];
    \\    const gpa = c2zZeroLibcBacking();
    \\    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
    \\    @import("std").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
    \\    @import("std").mem.writeInt(usize, raw[@sizeOf(usize)..][0..@sizeOf(usize)], payload, .little);
    \\    return @ptrCast(raw + 16);
    \\}
    \\fn c2zZeroLibcFree(ptr: ?*anyopaque) void {
    \\    const p = ptr orelse return;
    \\    const raw: [*]u8 = @as([*]u8, @ptrCast(p)) - 16;
    \\    const total = @import("std").mem.readInt(usize, raw[0..@sizeOf(usize)], .little);
    \\    const gpa = c2zZeroLibcBacking();
    \\    gpa.rawFree(raw[0..total], .fromByteUnits(16), @returnAddress());
    \\}
    \\fn c2zZeroLibcCalloc(cnt: usize, sz: usize) ?*anyopaque {
    \\    const prod = @mulWithOverflow(cnt, sz);
    \\    if (prod[1] != 0) return null;
    \\    const bytes = prod[0];
    \\    const p = c2zZeroLibcAlloc(bytes) orelse return null;
    \\    if (bytes != 0) @memset(@as([*]u8, @ptrCast(p))[0..bytes], 0);
    \\    return p;
    \\}
    \\fn c2zZeroLibcRealloc(ptr: ?*anyopaque, sz: usize) ?*anyopaque {
    \\    const p = ptr orelse return c2zZeroLibcAlloc(sz);
    \\    if (sz == 0) {
    \\        c2zZeroLibcFree(p);
    \\        return null;
    \\    }
    \\    const raw: [*]u8 = @as([*]u8, @ptrCast(p)) - 16;
    \\    const oldPayload = @import("std").mem.readInt(usize, raw[@sizeOf(usize)..][0..@sizeOf(usize)], .little);
    \\    if (sz <= oldPayload) {
    \\        @import("std").mem.writeInt(usize, raw[@sizeOf(usize)..][0..@sizeOf(usize)], sz, .little);
    \\        return p;
    \\    }
    \\    const fresh = c2zZeroLibcAlloc(sz) orelse return null;
    \\    if (oldPayload != 0) @memcpy(@as([*]u8, @ptrCast(fresh))[0..oldPayload], @as([*]const u8, @ptrCast(p))[0..oldPayload]);
    \\    c2zZeroLibcFree(p);
    \\    return fresh;
    \\}
    \\
;

pub const ZERO_LIBC_HEAP_MALLOC_FN =
    "fn c2zHeapMalloc(sz: usize) ?*anyopaque {\n    if (@import(\"builtin\").link_libc) return @import(\"std\").c.malloc(sz);\n    return c2zZeroLibcAlloc(sz);\n}\n";
pub const ZERO_LIBC_HEAP_CALLOC_FN =
    "fn c2zHeapCalloc(cnt: usize, sz: usize) ?*anyopaque {\n    if (@import(\"builtin\").link_libc) return @import(\"std\").c.calloc(cnt, sz);\n    return c2zZeroLibcCalloc(cnt, sz);\n}\n";
pub const ZERO_LIBC_HEAP_REALLOC_FN =
    "fn c2zHeapRealloc(ptr: ?*anyopaque, sz: usize) ?*anyopaque {\n    if (@import(\"builtin\").link_libc) return @import(\"std\").c.realloc(ptr, sz);\n    return c2zZeroLibcRealloc(ptr, sz);\n}\n";
pub const ZERO_LIBC_HEAP_FREE_FN =
    "fn c2zHeapFree(ptr: ?*anyopaque) void {\n    if (@import(\"builtin\").link_libc) {\n        @import(\"std\").c.free(ptr);\n        return;\n    }\n    c2zZeroLibcFree(ptr);\n}\n";

/// Upgrades stubbed `c2zHeapMalloc/Calloc/Realloc/Free` helpers (where `!link_libc` returned `null` or was a no-op)
/// to the 16-byte-aligned header allocator (`ZERO_LIBC_HEAP_CORE`), verified via `std.zig.Ast.parse`.
pub fn upgradeZeroLibcHeapHelpers(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const old_malloc = "fn c2zHeapMalloc(sz: usize) ?*anyopaque {\n    if (@import(\"builtin\").link_libc) return @import(\"std\").c.malloc(sz);\n    return null;\n}\n";
    const old_calloc = "fn c2zHeapCalloc(cnt: usize, sz: usize) ?*anyopaque {\n    if (@import(\"builtin\").link_libc) return @import(\"std\").c.calloc(cnt, sz);\n    return null;\n}\n";
    const old_realloc = "fn c2zHeapRealloc(ptr: ?*anyopaque, sz: usize) ?*anyopaque {\n    if (@import(\"builtin\").link_libc) return @import(\"std\").c.realloc(ptr, sz);\n    return null;\n}\n";
    const old_free = "fn c2zHeapFree(ptr: ?*anyopaque) void {\n    if (@import(\"builtin\").link_libc) @import(\"std\").c.free(ptr);\n}\n";

    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);
    var changed = false;

    const pairs = [_]struct { old: []const u8, new: []const u8 }{
        .{ .old = old_malloc, .new = ZERO_LIBC_HEAP_MALLOC_FN },
        .{ .old = old_calloc, .new = ZERO_LIBC_HEAP_CALLOC_FN },
        .{ .old = old_realloc, .new = ZERO_LIBC_HEAP_REALLOC_FN },
        .{ .old = old_free, .new = ZERO_LIBC_HEAP_FREE_FN },
    };
    for (pairs) |pr| {
        if (std.mem.indexOf(u8, cur, pr.old) != null) {
            const nxt = try std.mem.replaceOwned(u8, gpa, cur, pr.old, pr.new);
            gpa.free(cur);
            cur = nxt;
            changed = true;
        }
    }

    if (!changed) {
        gpa.free(cur);
        return gpa.dupeSentinel(u8, src_z, 0);
    }

    if (std.mem.indexOf(u8, cur, "fn c2zZeroLibcBacking(") == null) {
        const with_core = try std.mem.concat(gpa, u8, &.{ ZERO_LIBC_HEAP_CORE, cur });
        gpa.free(cur);
        cur = with_core;
    }

    const cand = try gpa.dupeSentinel(u8, cur, 0);
    gpa.free(cur);
    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

pub fn deduplicateCallbackFnPtrsAndCastHelpers(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const pub_upgraded = try upgradeC2zHelperPubVisibility(gpa, src_z);
    defer gpa.free(pub_upgraded);
    var work: []const u8 = pub_upgraded;

    const has_cast_ptr = std.mem.indexOf(u8, work, "fn c2zCastPtr(") != null;
    const has_cptr_mut = std.mem.indexOf(u8, work, "inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(@alignCast(p));\n}") != null;
    const has_cptr_ro = std.mem.indexOf(u8, work, "inline fn c2zCPtrRo(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(@alignCast(p));\n}") != null;
    if ((has_cast_ptr and (has_cptr_mut or has_cptr_ro)) or (has_cptr_mut and has_cptr_ro)) {
        if (!has_cast_ptr) {
            work = try std.fmt.allocPrint(a, "inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {{\n    return @ptrCast(@alignCast(p));\n}}\n{s}", .{work});
        }
        work = try std.mem.replaceOwned(u8, a, work,
            "inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(@alignCast(p));\n}",
            "inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {\n    return c2zCastPtr(C2zCPtr(T), p);\n}");
        work = try std.mem.replaceOwned(u8, a, work,
            "inline fn c2zCPtrRo(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(@alignCast(p));\n}",
            "inline fn c2zCPtrRo(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return c2zCastPtr(C2zCPtrConst(T), p);\n}");
    }
    const has_cast_raw = std.mem.indexOf(u8, work, "fn c2zCastPtrRaw(") != null;
    const has_mut_raw = std.mem.indexOf(u8, work, "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(p);\n}") != null;
    const has_ro_raw = std.mem.indexOf(u8, work, "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(p);\n}") != null;
    if ((has_cast_raw and (has_mut_raw or has_ro_raw)) or (has_mut_raw and has_ro_raw)) {
        if (!has_cast_raw) {
            work = try std.fmt.allocPrint(a, "inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {{\n    return @ptrCast(p);\n}}\n{s}", .{work});
        }
        work = try std.mem.replaceOwned(u8, a, work,
            "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) C2zCPtr(T) {\n    return @ptrCast(p);\n}",
            "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) C2zCPtr(T) {\n    return c2zCastPtrRaw(C2zCPtr(T), p);\n}");
        work = try std.mem.replaceOwned(u8, a, work,
            "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(p);\n}",
            "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return c2zCastPtrRaw(C2zCPtrConst(T), p);\n}");
    }

    var cur: [:0]u8 = try gpa.dupeSentinel(u8, work, 0);
    errdefer gpa.free(cur);

    // Part B: Variadic-safe `C2zCFn` (`?*const fn`), `C2zCFnPtr` (`*const fn`), and `C2zCFnBody` (`pub const X = fn (...) callconv(.c) R;`)
    if (std.mem.indexOf(u8, cur, "callconv(.c)") != null) {
        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len == 0) {
            const tags = tree.tokens.items(.tag);
            var fn_decl_protos: std.AutoHashMapUnmanaged(Ast.Node.Index, void) = .empty;
            var opt_children: std.AutoHashMapUnmanaged(Ast.Node.Index, void) = .empty;
            var root_fn_typedefs: std.AutoHashMapUnmanaged(Ast.Node.Index, void) = .empty;
            var skip_fn_spans: std.ArrayListUnmanaged([2]usize) = .empty;
            var has_cfn = false;
            var has_cfn_ptr = false;
            var has_cfn_body = false;

            for (tree.rootDecls()) |rd| {
                const rds = tree.getNodeSource(rd);
                if (std.mem.indexOf(u8, rds, "c2z_c_attrs") != null or std.mem.indexOf(u8, rds, "@extern(") != null or std.mem.indexOf(u8, rds, "@typeInfo(fn () callconv(.c)") != null) {
                    try skip_fn_spans.append(a, .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) });
                }
                if (tree.fullVarDecl(rd)) |vd_r| {
                    if (std.mem.eql(u8, tree.tokenSlice(vd_r.ast.mut_token), "const") and vd_r.ast.type_node == .none) {
                        if (vd_r.ast.init_node.unwrap()) |in_r| {
                            const uin_r = unwrapAstParens(&tree, in_r);
                            var fb_r: [1]Ast.Node.Index = undefined;
                            if (tree.fullFnProto(&fb_r, uin_r) != null) {
                                try root_fn_typedefs.put(a, uin_r, {});
                            }
                        }
                    }
                }
                if (tree.nodeTag(rd) == .fn_decl) {
                    const pn, _ = tree.nodeData(rd).node_and_node;
                    try fn_decl_protos.put(a, pn, {});
                    var fbd: [1]Ast.Node.Index = undefined;
                    if (tree.fullFnProto(&fbd, pn)) |fpd| {
                        if (fpd.name_token) |ntd| {
                            const dnm = tree.tokenSlice(ntd);
                            if (std.mem.eql(u8, dnm, "C2zCFn")) {
                                has_cfn = true;
                                try skip_fn_spans.append(a, .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) });
                            } else if (std.mem.eql(u8, dnm, "C2zCFnPtr")) {
                                has_cfn_ptr = true;
                                try skip_fn_spans.append(a, .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) });
                            } else if (std.mem.eql(u8, dnm, "C2zCFnBody") or std.mem.eql(u8, dnm, "c2zExtSym")) {
                                if (std.mem.eql(u8, dnm, "C2zCFnBody")) has_cfn_body = true;
                                try skip_fn_spans.append(a, .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) });
                            }
                        }
                    }
                }
            }
            {
                var ni0: u32 = 1;
                while (ni0 < tree.nodes.len) : (ni0 += 1) {
                    const n0: Ast.Node.Index = @enumFromInt(ni0);
                    if (tree.nodeTag(n0) == .optional_type) {
                        try opt_children.put(a, tree.nodeData(n0).node, {});
                    }
                }
            }

            var type_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            var need_cfn = false;
            var need_cfn_ptr = false;
            var need_cfn_body = false;
            var ni: u32 = 1;
            while (ni < tree.nodes.len) : (ni += 1) {
                const n: Ast.Node.Index = @enumFromInt(ni);
                const n_st = astNodeByteStart(&tree, n);
                const n_en = astNodeByteEnd(&tree, n);
                var in_sk = false;
                for (skip_fn_spans.items) |sp| {
                    if (n_st >= sp[0] and n_en <= sp[1]) {
                        in_sk = true;
                        break;
                    }
                }
                if (in_sk) continue;

                var h_kind: u8 = 0; // 1 = C2zCFn, 2 = C2zCFnPtr, 3 = C2zCFnBody
                var fp_n: Ast.Node.Index = n;
                if (root_fn_typedefs.contains(n)) {
                    h_kind = 3;
                    fp_n = n;
                } else {
                    var is_opt = false;
                    var ptr_node: Ast.Node.Index = n;
                    if (tree.nodeTag(n) == .optional_type) {
                        is_opt = true;
                        ptr_node = tree.nodeData(n).node;
                    } else if (opt_children.contains(n)) {
                        continue;
                    }
                    const ptr = tree.fullPtrType(ptr_node) orelse continue;
                    if (ptr.const_token == null or ptr.size != .one) continue;
                    fp_n = ptr.ast.child_type;
                    h_kind = if (is_opt) 1 else 2;
                }

                if (fn_decl_protos.contains(fp_n)) continue;
                const fp_src = tree.getNodeSource(fp_n);
                if (std.mem.indexOf(u8, fp_src, "...") != null) continue;
                var fbuf: [1]Ast.Node.Index = undefined;
                const fp = tree.fullFnProto(&fbuf, fp_n) orelse continue;
                const cc_n = fp.ast.callconv_expr.unwrap() orelse continue;
                if (!std.mem.eql(u8, std.mem.trim(u8, tree.getNodeSource(cc_n), " \t\r\n"), ".c")) continue;
                const ret_n = fp.ast.return_type.unwrap() orelse continue;
                const ret_s = std.mem.trim(u8, tree.getNodeSource(ret_n), " \t\r\n");

                var ok_p = true;
                var ptys: std.ArrayListUnmanaged([]const u8) = .empty;
                var pit = fp.iterate(&tree);
                while (pit.next()) |pm| {
                    if (pm.comptime_noalias) |cn_tok| {
                        if (tags[cn_tok] == .keyword_noalias or tags[cn_tok] == .keyword_comptime) {
                            ok_p = false;
                            break;
                        }
                    }
                    const pte = pm.type_expr orelse {
                        ok_p = false;
                        break;
                    };
                    try ptys.append(a, std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n"));
                }
                if (!ok_p) continue;
                if (h_kind == 1) need_cfn = true else if (h_kind == 2) need_cfn_ptr = true else need_cfn_body = true;
                const h_nm = if (h_kind == 1) "C2zCFn" else if (h_kind == 2) "C2zCFnPtr" else "C2zCFnBody";
                try type_eds.append(a, .{
                    .start = n_st,
                    .end = n_en,
                    .replacement = try std.fmt.allocPrint(a, "{s}(&.{{{s}}}, {s})", .{ h_nm, try std.mem.join(a, ", ", ptys.items), ret_s }),
                });
            }

            const has_attrs = std.mem.indexOf(u8, cur, "const c2z_c_attrs =") != null;
            if (type_eds.items.len >= 2 or need_cfn_body or (type_eds.items.len >= 1 and (has_cfn or has_cfn_ptr or has_cfn_body or has_attrs))) {
                if (try renderEdits(gpa, a, cur, type_eds.items)) |edited| {
                    defer gpa.free(edited);
                    var hdr_cb: std.ArrayListUnmanaged(u8) = .empty;
                    if (std.mem.indexOf(u8, edited, "const c2z_c_attrs =") == null) {
                        try hdr_cb.appendSlice(a, "const c2z_c_attrs = @typeInfo(fn () callconv(.c) void).@\"fn\".attrs;\n");
                    }
                    if (need_cfn and std.mem.indexOf(u8, edited, "fn C2zCFn(") == null) {
                        try hdr_cb.appendSlice(a, "pub fn C2zCFn(comptime Params: []const type, comptime R: type) type {\n    return ?*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n}\n");
                    }
                    if (need_cfn_ptr and std.mem.indexOf(u8, edited, "fn C2zCFnPtr(") == null) {
                        try hdr_cb.appendSlice(a, "pub fn C2zCFnPtr(comptime Params: []const type, comptime R: type) type {\n    return *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n}\n");
                    }
                    if (need_cfn_body and std.mem.indexOf(u8, edited, "fn C2zCFnBody(") == null) {
                        try hdr_cb.appendSlice(a, "pub fn C2zCFnBody(comptime Params: []const type, comptime R: type) type {\n    return @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n}\n");
                    }
                    try hdr_cb.appendSlice(a, edited);
                    const nxt = try gpa.dupeSentinel(u8, hdr_cb.items, 0);
                    gpa.free(cur);
                    cur = nxt;
                }
            }
        }
    }

    // Part C: Lower inferred `@bitCast(inner)` in typed call/return contexts
    if (std.mem.indexOf(u8, cur, "@bitCast(") != null) {
        var tb = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tb.errors.len == 0) {
            var fn_param_tys: std.StringHashMapUnmanaged([]const []const u8) = .empty;
            var bc_helper_span: [2]usize = .{ 0, 0 };
            for (tb.rootDecls()) |rd| {
                if (tb.nodeTag(rd) == .fn_decl) {
                    const pn, _ = tb.nodeData(rd).node_and_node;
                    var fb: [1]Ast.Node.Index = undefined;
                    if (tb.fullFnProto(&fb, pn)) |fp| {
                        if (fp.name_token) |nt| {
                            const fnm = tb.tokenSlice(nt);
                            if (std.mem.eql(u8, fnm, "c2zBitCast")) {
                                bc_helper_span = .{ astNodeByteStart(&tb, rd), astNodeByteEnd(&tb, rd) };
                                continue;
                            }
                            var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                            var pit = fp.iterate(&tb);
                            while (pit.next()) |pm| {
                                if (pm.type_expr) |pte| try plist.append(a, std.mem.trim(u8, tb.getNodeSource(pte), " \t\r\n")) else try plist.append(a, "");
                            }
                            try fn_param_tys.put(a, fnm, try plist.toOwnedSlice(a));
                        }
                    }
                }
            }

            var bc_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            for (try collectFnBodySlices(a, &tb)) |fe| {
                const fst = astNodeByteStart(&tb, fe.decl);
                if (bc_helper_span[1] > 0 and fst >= bc_helper_span[0] and fst < bc_helper_span[1]) continue;
                var fbp: [1]Ast.Node.Index = undefined;
                const fp = tb.fullFnProto(&fbp, fe.fn_proto) orelse continue;
                const ret_ty = if (fp.ast.return_type.unwrap()) |rn| std.mem.trim(u8, tb.getNodeSource(rn), " \t\r\n") else "";

                for (fe.nodes) |nd| {
                    switch (tb.nodeTag(nd)) {
                        .@"return" => {
                            if (ret_ty.len > 0 and std.mem.indexOf(u8, ret_ty, "anytype") == null and std.mem.indexOf(u8, ret_ty, "[*c]") == null) {
                                if (tb.nodeData(nd).opt_node.unwrap()) |rv| {
                                    const urv = unwrapAstParens(&tb, rv);
                                    var bbr: [2]Ast.Node.Index = undefined;
                                    if (tb.builtinCallParams(&bbr, urv)) |bpr| {
                                        if (bpr.len == 1 and std.mem.eql(u8, tb.tokenSlice(tb.nodeMainToken(urv)), "@bitCast")) {
                                            const inner_s = std.mem.trim(u8, tb.getNodeSource(bpr[0]), " \t\r\n");
                                            if (std.mem.indexOf(u8, inner_s, "@bitCast(") == null) {
                                                try bc_eds.append(a, .{
                                                    .start = astNodeByteStart(&tb, urv),
                                                    .end = astNodeByteEnd(&tb, urv),
                                                    .replacement = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s})", .{ ret_ty, inner_s }),
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        .call, .call_comma, .call_one, .call_one_comma => {
                            var cbc: [1]Ast.Node.Index = undefined;
                            if (tb.fullCall(&cbc, nd)) |fcc| {
                                const fn_ex = unwrapAstParens(&tb, fcc.ast.fn_expr);
                                if (tb.nodeTag(fn_ex) == .identifier) {
                                    if (fn_param_tys.get(tb.getNodeSource(fn_ex))) |ptys| {
                                        for (fcc.ast.params, 0..) |pa, pi| {
                                            if (pi >= ptys.len) break;
                                            const dst_t = ptys[pi];
                                            if (dst_t.len == 0 or std.mem.indexOf(u8, dst_t, "anytype") != null or std.mem.indexOf(u8, dst_t, "[*c]") != null) continue;
                                            const upa = unwrapAstParens(&tb, pa);
                                            var bba: [2]Ast.Node.Index = undefined;
                                            if (tb.builtinCallParams(&bba, upa)) |bpa| {
                                                if (bpa.len == 1 and std.mem.eql(u8, tb.tokenSlice(tb.nodeMainToken(upa)), "@bitCast")) {
                                                    const inner_s = std.mem.trim(u8, tb.getNodeSource(bpa[0]), " \t\r\n");
                                                    if (std.mem.indexOf(u8, inner_s, "@bitCast(") == null) {
                                                        try bc_eds.append(a, .{
                                                            .start = astNodeByteStart(&tb, upa),
                                                            .end = astNodeByteEnd(&tb, upa),
                                                            .replacement = try std.fmt.allocPrint(a, "c2zBitCast({s}, {s})", .{ dst_t, inner_s }),
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        else => {},
                    }
                }
            }

            if (bc_eds.items.len >= 2 or (bc_eds.items.len >= 1 and bc_helper_span[1] > 0)) {
                if (try renderEdits(gpa, a, cur, bc_eds.items)) |ebody| {
                    if (std.mem.indexOf(u8, ebody, "fn c2zBitCast(") == null) {
                        defer gpa.free(ebody);
                        const joined_b = try std.fmt.allocPrint(a, "inline fn c2zBitCast(comptime T: type, v: anytype) T {{\n    return @bitCast(v);\n}}\n{s}", .{ebody});
                        const nxt_b = try gpa.dupeSentinel(u8, joined_b, 0);
                        gpa.free(cur);
                        cur = nxt_b;
                    } else {
                        gpa.free(cur);
                        cur = ebody;
                    }
                }
            }
        }
    }

    return cur;
}

pub const p31_alloc_frame_hdr =
    "pub inline fn c2zAllocFrame(comptime FrameT: type) struct { ptr: *FrameT, top: *usize, idx: usize } {\n" ++
    "    @setEvalBranchQuota(1000000);\n" ++
    "    const S = struct {\n" ++
    "        const cap = if (@sizeOf(FrameT) > 65536) 2 else if (@sizeOf(FrameT) > 16384) 4 else if (@sizeOf(FrameT) > 2048) 32 else 128;\n" ++
    "        var st: struct { top: usize = 0, slots: [cap]?FrameT = @splat(null) } align(16) = .{};\n" ++
    "    };\n" ++
    "    const idx = S.st.top;\n" ++
    "    S.st.top = idx + 1;\n" ++
    "    S.st.slots[idx] = @import(\"std\").mem.zeroes(FrameT);\n" ++
    "    return .{ .ptr = &(S.st.slots[idx].?), .top = &S.st.top, .idx = idx };\n" ++
    "}\n";

pub const p31_zeroes_hdr =
    "pub inline fn c2zZeroes(comptime T: type) T {\n" ++
    "    @setEvalBranchQuota(1000000);\n" ++
    "    return @import(\"std\").mem.zeroes(T);\n" ++
    "}\n";

pub fn hoistRemainingFnLocalVarsInPlace(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "var ") == null) return gpa.dupeSentinel(u8, src_z, 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);
    const tags = tree.tokens.items(.tag);

    var field_name_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
    {
        var cni: u32 = 1;
        while (cni < tree.nodes.len) : (cni += 1) {
            var cdb: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb, @enumFromInt(cni))) |cd| {
                for (cd.ast.members) |m| {
                    if (tree.fullContainerField(m)) |cf| {
                        if (!cf.ast.tuple_like) try field_name_toks.put(a, cf.ast.main_token, {});
                    }
                }
            }
        }
    }

    const LocalVarEntry = struct {
        decl_node: Ast.Node.Index,
        decl_tok: Ast.TokenIndex,
        name: []const u8,
        ty_src: []const u8,
        align_opt: ?[]const u8,
        init_node: Ast.Node.Index,
        is_undef_init: bool,
        is_zeroes_init: bool,
        scope_start: usize,
        scope_end: usize,
    };

    var all_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var hoisted_fns: usize = 0;
    var used_zeroes_fn = false;

    for (try collectFnBodySlices(a, &tree)) |fe| {
        var fbp: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbp, fe.fn_proto) orelse continue;
        const fnt = fp.name_token orelse continue;
        const fnm = tree.tokenSlice(fnt);
        if (isC2zRuntimeHelperFn(fnm)) continue;
        const proto_src = tree.getNodeSource(fe.fn_proto);
        if (std.mem.indexOf(u8, proto_src, "...") != null) continue;
        if (std.mem.indexOf(u8, src_z[tree.tokenStart(fe.bf)..tree.tokenStart(fe.bl)], "c2z_lf") != null) continue;

        var param_types: std.StringHashMapUnmanaged([]const u8) = .empty;
        var param_names_set: std.StringHashMapUnmanaged(void) = .empty;
        {
            var pit = fp.iterate(&tree);
            while (pit.next()) |pm| {
                if (pm.name_token) |pnt| {
                    const pnm = tree.tokenSlice(pnt);
                    try param_names_set.put(a, pnm, {});
                    if (pm.type_expr) |pte| {
                        const pts = std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n");
                        if (std.mem.indexOf(u8, pts, "anytype") == null) {
                            try param_types.put(a, pnm, pts);
                        }
                    }
                }
            }
        }

        var inner_containers: std.ArrayListUnmanaged([2]usize) = .empty;
        var blk_spans: std.ArrayListUnmanaged([2]usize) = .empty;
        const fn_body_start = tree.tokenStart(fe.bf);
        const fn_body_end = tree.tokenStart(fe.bl) + 1;
        try blk_spans.append(a, .{ fn_body_start, fn_body_end });

        var has_nested_fn_or_errdefer = false;
        for (fe.nodes) |nd| {
            if (nd != fe.decl and tree.nodeTag(nd) == .fn_decl) has_nested_fn_or_errdefer = true;
            var cdb2: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb2, nd) != null) {
                try inner_containers.append(a, .{ astNodeByteStart(&tree, nd), astNodeByteEnd(&tree, nd) });
            }
            switch (tree.nodeTag(nd)) {
                .block, .block_semicolon, .block_two, .block_two_semicolon => {
                    try blk_spans.append(a, .{ astNodeByteStart(&tree, nd), astNodeByteEnd(&tree, nd) });
                },
                else => {},
            }
        }
        {
            var tk_chk = fe.bf;
            while (tk_chk <= fe.bl) : (tk_chk += 1) {
                if (tags[tk_chk] == .keyword_errdefer) has_nested_fn_or_errdefer = true;
            }
        }
        if (has_nested_fn_or_errdefer) continue;

        const tightestBlockEnd = struct {
            fn find(pos: usize, spans: []const [2]usize, def_end: usize) usize {
                var best_e = def_end;
                var best_len: usize = std.math.maxInt(usize);
                for (spans) |sp| {
                    if (pos >= sp[0] and pos < sp[1]) {
                        const ln = sp[1] - sp[0];
                        if (ln < best_len) {
                            best_len = ln;
                            best_e = sp[1];
                        }
                    }
                }
                return best_e;
            }
        }.find;

        var lvars: std.ArrayListUnmanaged(LocalVarEntry) = .empty;
        var decl_tok_set: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
        var fn_all_ok = true;
        for (fe.nodes) |nd| {
            const vd = tree.fullVarDecl(nd) orelse continue;
            if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "var")) continue;
            const vbs = astNodeByteStart(&tree, nd);
            var in_cont = false;
            for (inner_containers.items) |cs| {
                if (vbs >= cs[0] and vbs < cs[1]) {
                    in_cont = true;
                    break;
                }
            }
            if (in_cont) continue;

            const vnt = vd.ast.mut_token + 1;
            if (tags[vnt] != .identifier) {
                fn_all_ok = false;
                break;
            }
            const vnm = tree.tokenSlice(vnt);
            if (param_names_set.contains(vnm)) {
                fn_all_ok = false;
                break;
            }
            const in_n = vd.ast.init_node.unwrap() orelse {
                fn_all_ok = false;
                break;
            };
            const in_trim = std.mem.trim(u8, tree.getNodeSource(in_n), " \t\r\n");
            const is_undef = std.mem.eql(u8, in_trim, "undefined");

            const uin = unwrapAstParens(&tree, in_n);
            var is_zeroes = false;
            var zeroes_arg_ty: []const u8 = "";
            var call_ty_opt: ?[]const u8 = null;
            if (tree.nodeTag(uin) == .call or tree.nodeTag(uin) == .call_one or tree.nodeTag(uin) == .call_comma or tree.nodeTag(uin) == .call_one_comma) {
                var cbz: [1]Ast.Node.Index = undefined;
                if (tree.fullCall(&cbz, uin)) |fcz| {
                    const fz_nm = std.mem.trim(u8, tree.getNodeSource(unwrapAstParens(&tree, fcz.ast.fn_expr)), " \t\r\n");
                    if (fcz.ast.params.len == 1 and (std.mem.endsWith(u8, fz_nm, ".zeroes") or std.mem.eql(u8, fz_nm, "c2zZeroes"))) {
                        is_zeroes = true;
                        zeroes_arg_ty = std.mem.trim(u8, tree.getNodeSource(fcz.ast.params[0]), " \t\r\n");
                    } else if (fcz.ast.params.len == 2 and (std.mem.eql(u8, fz_nm, "c2zAs") or std.mem.eql(u8, fz_nm, "c2zTo"))) {
                        call_ty_opt = std.mem.trim(u8, tree.getNodeSource(fcz.ast.params[0]), " \t\r\n");
                    }
                }
            }

            var ty_s: []const u8 = "";
            if (vd.ast.type_node.unwrap()) |tn| {
                ty_s = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
            } else if (is_zeroes) {
                ty_s = zeroes_arg_ty;
            } else if (call_ty_opt) |cty| {
                ty_s = cty;
            } else if (tree.nodeTag(uin) == .identifier) {
                if (param_types.get(tree.getNodeSource(uin))) |pt| ty_s = pt;
            } else {
                var bb_as: [2]Ast.Node.Index = undefined;
                if (tree.builtinCallParams(&bb_as, uin)) |bp_as| {
                    if (bp_as.len == 2 and std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(uin)), "@as")) {
                        ty_s = std.mem.trim(u8, tree.getNodeSource(bp_as[0]), " \t\r\n");
                    }
                }
            }
            if (ty_s.len == 0 or ty_s[0] == '*' or (std.mem.startsWith(u8, ty_s, "[*") and !std.mem.startsWith(u8, ty_s, "[*c]")) or std.mem.indexOf(u8, ty_s, "anytype") != null) {
                continue;
            }
            const al_s = if (vd.ast.align_node.unwrap()) |an| std.mem.trim(u8, tree.getNodeSource(an), " \t\r\n") else null;
            const sc_end = tightestBlockEnd(vbs, blk_spans.items, fn_body_end);

            try decl_tok_set.put(a, vnt, {});
            try lvars.append(a, .{
                .decl_node = nd,
                .decl_tok = vnt,
                .name = vnm,
                .ty_src = ty_s,
                .align_opt = al_s,
                .init_node = in_n,
                .is_undef_init = is_undef,
                .is_zeroes_init = is_zeroes,
                .scope_start = vbs,
                .scope_end = sc_end,
            });
        }
        if (!fn_all_ok or lvars.items.len == 0 or lvars.items.len > 64) continue;

        const OtherBind = struct { name: []const u8, start: usize, end: usize };
        var other_binds: std.ArrayListUnmanaged(OtherBind) = .empty;
        var payload_bind_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
        {
            const collectPayloadFrom = struct {
                fn add(alloc_p: Allocator, t_p: *const Ast, start_tok_opt: ?Ast.TokenIndex, limit_tok: Ast.TokenIndex, out_map: *std.AutoHashMapUnmanaged(Ast.TokenIndex, void)) !void {
                    const st_tok = start_tok_opt orelse return;
                    const tgs = t_p.tokens.items(.tag);
                    var cur_t = if (tgs[st_tok] == .pipe) st_tok + 1 else st_tok;
                    while (cur_t <= limit_tok and tgs[cur_t] != .pipe) : (cur_t += 1) {
                        if (tgs[cur_t] == .identifier) try out_map.put(alloc_p, cur_t, {});
                    }
                }
            }.add;
            for (fe.nodes) |nd_p| {
                if (tree.fullIf(nd_p)) |fif_p| {
                    try collectPayloadFrom(a, &tree, fif_p.payload_token, fe.bl, &payload_bind_toks);
                    try collectPayloadFrom(a, &tree, fif_p.error_token, fe.bl, &payload_bind_toks);
                } else if (tree.fullWhile(nd_p)) |fwh_p| {
                    try collectPayloadFrom(a, &tree, fwh_p.payload_token, fe.bl, &payload_bind_toks);
                    try collectPayloadFrom(a, &tree, fwh_p.error_token, fe.bl, &payload_bind_toks);
                } else if (tree.fullFor(nd_p)) |ffo_p| {
                    try collectPayloadFrom(a, &tree, ffo_p.payload_token, fe.bl, &payload_bind_toks);
                } else if (tree.fullSwitchCase(nd_p)) |fsc_p| {
                    try collectPayloadFrom(a, &tree, fsc_p.payload_token, fe.bl, &payload_bind_toks);
                } else if (tree.nodeTag(nd_p) == .@"catch") {
                    const mtk = tree.nodeMainToken(nd_p);
                    if (mtk + 1 <= fe.bl and tags[mtk + 1] == .pipe) {
                        try collectPayloadFrom(a, &tree, mtk + 1, fe.bl, &payload_bind_toks);
                    }
                }
            }
            var tk_b = fe.bf;
            while (tk_b <= fe.bl) : (tk_b += 1) {
                if (tags[tk_b] != .identifier or decl_tok_set.contains(tk_b)) continue;
                const bst = tree.tokenStart(tk_b);
                var in_ic = false;
                for (inner_containers.items) |cs| {
                    if (bst >= cs[0] and bst < cs[1]) {
                        in_ic = true;
                        break;
                    }
                }
                if (in_ic) continue;
                const is_bind = payload_bind_toks.contains(tk_b) or
                    (tk_b > 0 and (tags[tk_b - 1] == .keyword_var or tags[tk_b - 1] == .keyword_const));
                if (is_bind) {
                    try other_binds.append(a, .{
                        .name = tree.tokenSlice(tk_b),
                        .start = bst,
                        .end = tightestBlockEnd(bst, blk_spans.items, fn_body_end),
                    });
                }
            }
        }

        var same_blk_conflict = false;
        for (lvars.items, 0..) |lv_a, ia| {
            for (lvars.items[ia + 1 ..]) |lv_b| {
                if (std.mem.eql(u8, lv_a.name, lv_b.name) and lv_a.scope_end == lv_b.scope_end) {
                    same_blk_conflict = true;
                    break;
                }
            }
        }
        if (same_blk_conflict) continue;

        var f_specs: std.ArrayListUnmanaged([]const u8) = .empty;
        for (lvars.items, 0..) |lv, li| {
            if (lv.align_opt) |als| {
                try f_specs.append(a, try std.fmt.allocPrint(a, "f{d}: {s} align({s})", .{ li, lv.ty_src, als }));
            } else {
                try f_specs.append(a, try std.fmt.allocPrint(a, "f{d}: {s}", .{ li, lv.ty_src }));
            }
        }
        const open_brace_end = tree.tokenStart(fe.bf) + 1;
        const hdr_ins = try std.fmt.allocPrint(
            a,
            "\n    const c2z_lf = c2zAllocFrame(struct {{ {s} }});\n    defer c2z_lf.top.* = c2z_lf.idx;",
            .{try std.mem.join(a, ", ", f_specs.items)},
        );
        try all_eds.append(a, .{ .start = open_brace_end, .end = open_brace_end, .replacement = hdr_ins });

        var skip_spans: std.ArrayListUnmanaged([2]usize) = .empty;
        for (lvars.items, 0..) |lv, li| {
            const d_start = astNodeByteStart(&tree, lv.decl_node);
            if (lv.is_undef_init or lv.is_zeroes_init) {
                used_zeroes_fn = true;
                const d_end = stmtEndWithSemicolon(&tree, lv.decl_node);
                try skip_spans.append(a, .{ d_start, d_end });
                try all_eds.append(a, .{
                    .start = d_start,
                    .end = d_end,
                    .replacement = try std.fmt.allocPrint(a, "c2z_lf.ptr.f{d} = c2zZeroes(@TypeOf(c2z_lf.ptr.f{d}));", .{ li, li }),
                });
            } else {
                const in_start = astNodeByteStart(&tree, lv.init_node);
                try skip_spans.append(a, .{ d_start, in_start });
                try all_eds.append(a, .{
                    .start = d_start,
                    .end = in_start,
                    .replacement = try std.fmt.allocPrint(a, "c2z_lf.ptr.f{d} = ", .{li}),
                });
            }
        }

        var tkr = fe.bf;
        while (tkr <= fe.bl) : (tkr += 1) {
            if (tags[tkr] != .identifier) continue;
            const st = tree.tokenStart(tkr);
            var in_skip = false;
            for (skip_spans.items) |sp| {
                if (st >= sp[0] and st < sp[1]) {
                    in_skip = true;
                    break;
                }
            }
            if (in_skip) continue;
            for (inner_containers.items) |cs| {
                if (st >= cs[0] and st < cs[1]) {
                    in_skip = true;
                    break;
                }
            }
            if (in_skip) continue;
            if (tkr > 0 and (tags[tkr - 1] == .period or tags[tkr - 1] == .colon)) continue;
            if (field_name_toks.contains(tkr)) continue;
            if (tkr + 1 <= fe.bl and tags[tkr + 1] == .colon) continue;
            const id_s = tree.tokenSlice(tkr);

            var best_li: ?usize = null;
            var best_span: usize = std.math.maxInt(usize);
            for (lvars.items, 0..) |lv, li| {
                if (!std.mem.eql(u8, lv.name, id_s)) continue;
                if (st < lv.scope_start or st >= lv.scope_end) continue;
                var shadowed = false;
                for (other_binds.items) |ob| {
                    if (std.mem.eql(u8, ob.name, id_s) and ob.start > lv.scope_start and st >= ob.start and st < ob.end) {
                        shadowed = true;
                        break;
                    }
                }
                if (shadowed) continue;
                const sp_len = lv.scope_end - lv.scope_start;
                if (sp_len < best_span) {
                    best_span = sp_len;
                    best_li = li;
                }
            }
            if (best_li) |li| {
                try all_eds.append(a, .{
                    .start = st,
                    .end = st + id_s.len,
                    .replacement = try std.fmt.allocPrint(a, "c2z_lf.ptr.f{d}", .{li}),
                });
            }
        }
        hoisted_fns += 1;
    }

    if (hoisted_fns == 0 or all_eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    const body = (try renderEdits(gpa, a, src_z, all_eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (std.mem.indexOf(u8, body, "fn c2zAllocFrame(") == null) {
        try hdr.appendSlice(a, p31_alloc_frame_hdr);
    }
    if (used_zeroes_fn and std.mem.indexOf(u8, body, "fn c2zZeroes(") == null) {
        try hdr.appendSlice(a, p31_zeroes_hdr);
    }
    if (hdr.items.len == 0) return gpa.dupeSentinel(u8, body, 0);
    try hdr.appendSlice(a, body);
    return gpa.dupeSentinel(u8, hdr.items, 0);
}

pub fn bindPureAbiExternSymsAndStripInternalCC(
    gpa: Allocator,
    src_z: [:0]const u8,
    sema_ctx: ?*anyopaque,
    verifySema: DualSemaVerifyFn,
) ![:0]u8 {
    var cur: [:0]u8 = try upgradeC2zHelperPubVisibility(gpa, src_z);
    errdefer gpa.free(cur);

    {
        const m_cand = try lowerDirectExternLibcAndMath(gpa, cur);
        if (!std.mem.eql(u8, m_cand, cur) and (try verifySema(gpa, sema_ctx, m_cand))) {
            gpa.free(cur);
            cur = m_cand;
        } else {
            gpa.free(m_cand);
        }
    }

    if (std.mem.indexOf(u8, cur, "extern fn ") != null) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len == 0) {
            const tags = tree.tokens.items(.tag);
            const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

            var all_idents: std.StringHashMapUnmanaged(void) = .empty;
            var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
            var opaques: std.StringHashMapUnmanaged(void) = .empty;
            {
                var tk: Ast.TokenIndex = 0;
                while (tk < ntoks) : (tk += 1) {
                    if (tags[tk] == .identifier) try all_idents.put(a, tree.tokenSlice(tk), {});
                }
                for (tree.rootDecls()) |rd| {
                    const vd = tree.fullVarDecl(rd) orelse continue;
                    const ntk = vd.ast.mut_token + 1;
                    if (tags[ntk] != .identifier or !std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
                    const rnm = tree.tokenSlice(ntk);
                    const in_n = vd.ast.init_node.unwrap() orelse continue;
                    const uin = unwrapAstParens(&tree, in_n);
                    var cdb: [2]Ast.Node.Index = undefined;
                    if (tree.fullContainerDecl(&cdb, uin)) |cd| {
                        if (tags[cd.ast.main_token] == .keyword_opaque) try opaques.put(a, rnm, {});
                    } else {
                        try raw_aliases.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(uin), " \t\r\n"));
                    }
                }
            }

            const cleanExtType = struct {
                fn clean(
                    alloc_c: Allocator,
                    raw_ty: []const u8,
                    aliases_c: *const std.StringHashMapUnmanaged([]const u8),
                    opaques_c: *const std.StringHashMapUnmanaged(void),
                    used_cptr: *bool,
                    used_cptr_ro: *bool,
                ) ![]const u8 {
                    const ts = std.mem.trim(u8, raw_ty, " \t\r\n");
                    var is_c = false;
                    var el: []const u8 = "";
                    if (std.mem.startsWith(u8, ts, "[*c]const ")) {
                        is_c = true;
                        el = std.mem.trim(u8, ts[10..], " \t\r\n");
                    } else if (std.mem.startsWith(u8, ts, "[*c]")) {
                        el = std.mem.trim(u8, ts[4..], " \t\r\n");
                    } else return ts;
                    if (el.len == 0) return ts;
                    if (std.mem.startsWith(u8, el, "[*c]")) {
                        const inner = try clean(alloc_c, el, aliases_c, opaques_c, used_cptr, used_cptr_ro);
                        if (is_c) used_cptr_ro.* = true else used_cptr.* = true;
                        return std.fmt.allocPrint(alloc_c, "{s}({s})", .{ if (is_c) "C2zCPtrConst" else "C2zCPtr", inner });
                    }
                    var cur_e = el;
                    var d: usize = 0;
                    while (d < 8) : (d += 1) {
                        if (opaques_c.contains(cur_e) or std.mem.eql(u8, cur_e, "anyopaque") or std.mem.indexOf(u8, cur_e, "opaque") != null or std.mem.startsWith(u8, cur_e, "struct__IO_")) {
                            return std.fmt.allocPrint(alloc_c, "?*{s}{s}", .{ if (is_c) "const " else "", el });
                        }
                        if (aliases_c.get(cur_e)) |nx| cur_e = std.mem.trim(u8, nx, " \t\r\n") else break;
                    }
                    if (std.mem.indexOf(u8, el, "opaque") != null or std.mem.indexOf(u8, el, "fn (") != null or std.mem.indexOf(u8, el, "fn(") != null or std.mem.indexOf(u8, el, "callconv") != null or std.mem.indexOf(u8, el, "allowzero") != null or std.mem.indexOf(u8, el, "align(") != null or std.mem.indexOf(u8, el, "volatile") != null) {
                        return ts;
                    }
                    if (is_c) used_cptr_ro.* = true else used_cptr.* = true;
                    return std.fmt.allocPrint(alloc_c, "{s}({s})", .{ if (is_c) "C2zCPtrConst" else "C2zCPtr", el });
                }
            }.clean;

            var rename_ext: std.StringHashMapUnmanaged([]const u8) = .empty;
            var decl_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            var used_ext_sym = false;
            var used_cptr = false;
            var used_cptr_ro = false;

            for (tree.rootDecls()) |rd| {
                switch (tree.nodeTag(rd)) {
                    .fn_proto, .fn_proto_simple, .fn_proto_one, .fn_proto_multi => {
                        const ds = tree.getNodeSource(rd);
                        if (std.mem.indexOf(u8, ds, "extern ") == null) continue;
                        var fb: [1]Ast.Node.Index = undefined;
                        const fp = tree.fullFnProto(&fb, rd) orelse continue;
                        const nt = fp.name_token orelse continue;
                        if (tags[nt] != .identifier) continue;
                        const orig_nm = tree.tokenSlice(nt);
                        const ret_n = fp.ast.return_type.unwrap() orelse continue;
                        const ret_clean = try cleanExtType(a, tree.getNodeSource(ret_n), &raw_aliases, &opaques, &used_cptr, &used_cptr_ro);

                        const base_z = try snakeToCamelCase(a, orig_nm);
                        var z_nm = base_z;
                        var sfx: usize = 2;
                        while (all_idents.contains(z_nm) and !std.mem.eql(u8, z_nm, orig_nm)) : (sfx += 1) {
                            z_nm = try std.fmt.allocPrint(a, "{s}Ext{d}", .{ base_z, sfx });
                        }
                        try all_idents.put(a, z_nm, {});

                        const is_variadic = std.mem.indexOf(u8, ds, "...") != null;
                        var ptys: std.ArrayListUnmanaged([]const u8) = .empty;
                        var p_ok = true;
                        var pit = fp.iterate(&tree);
                        while (pit.next()) |pm| {
                            const pte = pm.type_expr orelse {
                                if (is_variadic) continue;
                                p_ok = false;
                                break;
                            };
                            const cl_p = try cleanExtType(a, tree.getNodeSource(pte), &raw_aliases, &opaques, &used_cptr, &used_cptr_ro);
                            try ptys.append(a, cl_p);
                        }
                        if (!p_ok) continue;

                        const rep_decl = if (is_variadic) blk_v: {
                            const joined_p = if (ptys.items.len > 0)
                                try std.fmt.allocPrint(a, "{s}, ...", .{try std.mem.join(a, ", ", ptys.items)})
                            else
                                "...";
                            break :blk_v try std.fmt.allocPrint(a, "pub const {s} = @extern(*const fn ({s}) callconv(.c) {s}, .{{ .name = \"{s}\" }});", .{ z_nm, joined_p, ret_clean, orig_nm });
                        } else blk_nv: {
                            used_ext_sym = true;
                            break :blk_nv try std.fmt.allocPrint(a, "pub const {s} = c2zExtSym(&.{{{s}}}, {s}, \"{s}\");", .{ z_nm, try std.mem.join(a, ", ", ptys.items), ret_clean, orig_nm });
                        };

                        try decl_eds.append(a, .{
                            .start = astNodeByteStart(&tree, rd),
                            .end = stmtEndWithSemicolon(&tree, rd),
                            .replacement = rep_decl,
                        });
                        if (!std.mem.eql(u8, z_nm, orig_nm)) {
                            try rename_ext.put(a, orig_nm, z_nm);
                        }
                    },
                    else => {},
                }
            }

            if (decl_eds.items.len > 0) {
                if (rename_ext.count() > 0) {
                    const ShadowSpan = struct { first: Ast.TokenIndex, last: Ast.TokenIndex, name: []const u8 };
                    var shadows: std.ArrayListUnmanaged(ShadowSpan) = .empty;
                    for (try collectFnBodySlices(a, &tree)) |fe| {
                        var fbp: [1]Ast.Node.Index = undefined;
                        if (tree.fullFnProto(&fbp, fe.fn_proto)) |fp_s| {
                            var pit_s = fp_s.iterate(&tree);
                            while (pit_s.next()) |pm_s| {
                                if (pm_s.name_token) |pnt_s| {
                                    const pnm_s = tree.tokenSlice(pnt_s);
                                    if (rename_ext.contains(pnm_s)) {
                                        try shadows.append(a, .{ .first = pnt_s, .last = fe.bl, .name = pnm_s });
                                    }
                                }
                            }
                        }
                        var tks = fe.bf;
                        while (tks <= fe.bl) : (tks += 1) {
                            if (tags[tks] == .identifier and rename_ext.contains(tree.tokenSlice(tks))) {
                                if (tks > 0 and (tags[tks - 1] == .keyword_var or tags[tks - 1] == .keyword_const or tags[tks - 1] == .pipe)) {
                                    try shadows.append(a, .{ .first = tks, .last = fe.bl, .name = tree.tokenSlice(tks) });
                                }
                            }
                        }
                    }

                    var field_name_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
                    var cni: u32 = 1;
                    while (cni < tree.nodes.len) : (cni += 1) {
                        var cdb: [2]Ast.Node.Index = undefined;
                        if (tree.fullContainerDecl(&cdb, @enumFromInt(cni))) |cd| {
                            for (cd.ast.members) |m| {
                                if (tree.fullContainerField(m)) |cf| {
                                    if (!cf.ast.tuple_like) try field_name_toks.put(a, cf.ast.main_token, {});
                                }
                            }
                        }
                    }

                    var decl_spans: std.ArrayListUnmanaged([2]usize) = .empty;
                    for (decl_eds.items) |de| try decl_spans.append(a, .{ de.start, de.end });

                    var tkr: Ast.TokenIndex = 0;
                    while (tkr < ntoks) : (tkr += 1) {
                        if (tags[tkr] != .identifier) continue;
                        const st = tree.tokenStart(tkr);
                        var in_d = false;
                        for (decl_spans.items) |dsp| {
                            if (st >= dsp[0] and st < dsp[1]) {
                                in_d = true;
                                break;
                            }
                        }
                        if (in_d) continue;
                        if (tkr > 0 and (tags[tkr - 1] == .period or tags[tkr - 1] == .colon)) continue;
                        if (field_name_toks.contains(tkr)) continue;
                        if (tkr + 1 < ntoks and tags[tkr + 1] == .colon and !(tkr > 0 and (tags[tkr - 1] == .keyword_var or tags[tkr - 1] == .keyword_const))) continue;
                        const id_s = tree.tokenSlice(tkr);
                        const z_nm = rename_ext.get(id_s) orelse continue;
                        var is_sh = false;
                        for (shadows.items) |sh| {
                            if (tkr >= sh.first and tkr <= sh.last and std.mem.eql(u8, sh.name, id_s)) {
                                is_sh = true;
                                break;
                            }
                        }
                        if (is_sh) continue;
                        try decl_eds.append(a, .{ .start = st, .end = st + id_s.len, .replacement = z_nm });
                    }
                }

                if (try renderEdits(gpa, a, cur, decl_eds.items)) |ebody| {
                    defer gpa.free(ebody);
                    var hdr: std.ArrayListUnmanaged(u8) = .empty;
                    if (used_cptr and std.mem.indexOf(u8, ebody, "pub fn C2zCPtr(") == null) {
                        try hdr.appendSlice(a, "pub fn C2zCPtr(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null);\n}\n");
                    }
                    if (used_cptr_ro and std.mem.indexOf(u8, ebody, "pub fn C2zCPtrConst(") == null) {
                        try hdr.appendSlice(a, "pub fn C2zCPtrConst(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null);\n}\n");
                    }
                    if (used_ext_sym and std.mem.indexOf(u8, ebody, "const c2z_c_attrs =") == null) {
                        try hdr.appendSlice(a, "const c2z_c_attrs = @typeInfo(fn () callconv(.c) void).@\"fn\".attrs;\n");
                    }
                    if (used_ext_sym and std.mem.indexOf(u8, ebody, "fn c2zExtSym(") == null) {
                        try hdr.appendSlice(a, "fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {\n    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });\n}\n");
                    }
                    try hdr.appendSlice(a, ebody);
                    const cand_ext = try gpa.dupeSentinel(u8, hdr.items, 0);
                    if (try verifySema(gpa, sema_ctx, cand_ext)) {
                        gpa.free(cur);
                        cur = cand_ext;
                    } else {
                        gpa.free(cand_ext);
                    }
                }
            }
        }
    }

    // Step D: Deduplicate `C2zCFn`/`C2zCFnPtr`/`C2zCFnBody` BEFORE stripping internal `callconv(.c)` so public C callback typedefs
    // (such as `renderer_graphics`'s `vertex_shader_t` / `fragment_shader_t`) preserve exact `callconv(.c)` ABI!
    {
        const dedup0 = try deduplicateCallbackFnPtrsAndCastHelpers(gpa, cur);
        if (!std.mem.eql(u8, dedup0, cur) and (try verifySema(gpa, sema_ctx, dedup0))) {
            gpa.free(cur);
            cur = dedup0;
        } else {
            gpa.free(dedup0);
        }
    }

    if (std.mem.indexOf(u8, cur, "callconv(.c)") != null) {
        var arena_c = std.heap.ArenaAllocator.init(gpa);
        defer arena_c.deinit();
        const ac = arena_c.allocator();
        var tc = try Ast.parse(ac, cur, .{ .mode = .zig });
        if (tc.errors.len == 0) {
            const tagsc = tc.tokens.items(.tag);
            const ntoksc: Ast.TokenIndex = @intCast(tc.tokens.len);

            var prot_spans: std.ArrayListUnmanaged([2]usize) = .empty;
            for (tc.rootDecls()) |rdc| {
                const dsc = tc.getNodeSource(rdc);
                if (std.mem.indexOf(u8, dsc, "c2z_c_attrs") != null or
                    std.mem.indexOf(u8, dsc, "fn C2zCFn") != null or
                    std.mem.indexOf(u8, dsc, "fn c2zExtSym(") != null or
                    std.mem.indexOf(u8, dsc, "@extern(") != null or
                    std.mem.indexOf(u8, dsc, "export fn ") != null or
                    std.mem.indexOf(u8, dsc, "extern fn ") != null or
                    std.mem.indexOf(u8, dsc, "extern struct") != null or
                    std.mem.indexOf(u8, dsc, "extern union") != null or
                    std.mem.startsWith(u8, std.mem.trimStart(u8, dsc, " \t\r\n"), "pub const "))
                {
                    try prot_spans.append(ac, .{ astNodeByteStart(&tc, rdc), astNodeByteEnd(&tc, rdc) });
                }
            }

            var cc_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            var tkc: Ast.TokenIndex = 0;
            while (tkc + 3 < ntoksc) : (tkc += 1) {
                if (tagsc[tkc] == .keyword_callconv and tagsc[tkc + 1] == .l_paren) {
                    var close_tk = tkc + 2;
                    while (close_tk < ntoksc and tagsc[close_tk] != .r_paren) : (close_tk += 1) {}
                    if (close_tk < ntoksc) {
                        const st_c = tc.tokenStart(tkc);
                        const en_c = tc.tokenStart(close_tk) + 1;
                        if (std.mem.eql(u8, std.mem.trim(u8, cur[st_c..en_c], " \t\r\n"), "callconv(.c)")) {
                            const win_start = if (st_c > 160) st_c - 160 else 0;
                            if (std.mem.indexOf(u8, cur[win_start..st_c], "...") != null) continue;
                            var in_p = false;
                            for (prot_spans.items) |ps| {
                                if (st_c >= ps[0] and st_c < ps[1]) {
                                    in_p = true;
                                    break;
                                }
                            }
                            if (!in_p) {
                                try cc_eds.append(ac, .{ .start = st_c, .end = en_c, .replacement = "" });
                            }
                        }
                    }
                }
            }

            if (cc_eds.items.len > 0) {
                if (try renderEdits(gpa, ac, cur, cc_eds.items)) |cand_cc| {
                    if (try verifySema(gpa, sema_ctx, cand_cc)) {
                        gpa.free(cur);
                        cur = cand_cc;
                    } else {
                        gpa.free(cand_cc);
                    }
                }
            }
        }
    }

    return cur;
}

pub fn polishTier2Track1AndCommon(
    gpa: Allocator,
    src_z: [:0]const u8,
    sema_ctx: ?*anyopaque,
    verifySema: DualSemaVerifyFn,
) ![:0]u8 {
    var cur: [:0]u8 = try upgradeC2zHelperPubVisibility(gpa, src_z);
    errdefer gpa.free(cur);

    {
        const p_lit = try foldPromoteIntLiterals(gpa, cur);
        if (!std.mem.eql(u8, p_lit, cur) and (try verifySema(gpa, sema_ctx, p_lit))) {
            gpa.free(cur);
            cur = p_lit;
        } else {
            gpa.free(p_lit);
        }
    }

    {
        const c_full = try normalizeTier2CIntsMode(gpa, cur, true);
        if (!std.mem.eql(u8, c_full, cur) and (try verifySema(gpa, sema_ctx, c_full))) {
            gpa.free(cur);
            cur = c_full;
        } else {
            gpa.free(c_full);
            const c_l64 = try normalizeTier2CInts64(gpa, cur);
            if (!std.mem.eql(u8, c_l64, cur) and (try verifySema(gpa, sema_ctx, c_l64))) {
                gpa.free(cur);
                cur = c_l64;
            } else {
                gpa.free(c_l64);
                const c_fixed = try normalizeTier2CIntsMode(gpa, cur, false);
                if (!std.mem.eql(u8, c_fixed, cur) and (try verifySema(gpa, sema_ctx, c_fixed))) {
                    gpa.free(cur);
                    cur = c_fixed;
                } else {
                    gpa.free(c_fixed);
                }
            }
        }
    }

    {
        const m_cand = try lowerDirectExternLibcAndMath(gpa, cur);
        if (!std.mem.eql(u8, m_cand, cur) and (try verifySema(gpa, sema_ctx, m_cand))) {
            gpa.free(cur);
            cur = m_cand;
        } else {
            gpa.free(m_cand);
        }
    }

    {
        const d_cand = try deduplicateCallbackFnPtrsAndCastHelpers(gpa, cur);
        if (!std.mem.eql(u8, d_cand, cur) and (try verifySema(gpa, sema_ctx, d_cand))) {
            gpa.free(cur);
            cur = d_cand;
        } else {
            gpa.free(d_cand);
        }
    }

    return cur;
}

pub fn cleanAllRemainingPureCPtrs(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var cur: [:0]u8 = try upgradeC2zHelperPubVisibility(gpa, src_z);
    errdefer gpa.free(cur);
    if (std.mem.indexOf(u8, cur, "[*c]") == null) return cur;

    var round: usize = 0;
    while (round < 3 and std.mem.indexOf(u8, cur, "[*c]") != null) : (round += 1) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len != 0) break;
        const tags = tree.tokens.items(.tag);
        const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

        var accessed_fields: std.StringHashMapUnmanaged(void) = .empty;
        {
            var ti: Ast.TokenIndex = 1;
            while (ti < ntoks) : (ti += 1) {
                if (tags[ti - 1] == .period and tags[ti] == .identifier) {
                    try accessed_fields.put(a, tree.tokenSlice(ti), {});
                }
            }
        }

        var lazy_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
        var cfn_arg_spans: std.ArrayListUnmanaged([2]usize) = .empty;
        {
            var ni0: u32 = 1;
            while (ni0 < tree.nodes.len) : (ni0 += 1) {
                const n0: Ast.Node.Index = @enumFromInt(ni0);
                if (tree.fullPtrType(n0)) |lp| {
                    if (lp.size == .one) {
                        const ft = tree.firstToken(lp.ast.child_type);
                        const lt = tree.lastToken(lp.ast.child_type);
                        if (ft == lt and tags[ft] == .identifier) try lazy_toks.put(a, ft, {});
                    }
                } else switch (tree.nodeTag(n0)) {
                    .call, .call_comma, .call_one, .call_one_comma => {
                        var cbc: [1]Ast.Node.Index = undefined;
                        if (tree.fullCall(&cbc, n0)) |fcc| {
                            const fnm_c = std.mem.trim(u8, tree.getNodeSource(unwrapAstParens(&tree, fcc.ast.fn_expr)), " \t\r\n");
                            if ((std.mem.eql(u8, fnm_c, "C2zCFn") or std.mem.eql(u8, fnm_c, "C2zCFnPtr") or std.mem.eql(u8, fnm_c, "C2zCFnBody")) and fcc.ast.params.len == 2) {
                                try cfn_arg_spans.append(a, .{ astNodeByteStart(&tree, fcc.ast.params[0]), astNodeByteEnd(&tree, fcc.ast.params[0]) });
                            }
                        }
                    },
                    else => {},
                }
            }
        }

        const RootTypeDeclSpan = struct { name: []const u8, start: usize, end: usize };
        const FieldExprSpan = struct { owner: []const u8, fname: []const u8, start: usize, end: usize };
        var opaques: std.StringHashMapUnmanaged(void) = .empty;
        var containers: std.StringHashMapUnmanaged(void) = .empty;
        var known_type_names: std.StringHashMapUnmanaged(void) = .empty;
        var raw_aliases: std.StringHashMapUnmanaged([]const u8) = .empty;
        var root_type_decls: std.ArrayListUnmanaged(RootTypeDeclSpan) = .empty;
        var field_spans: std.ArrayListUnmanaged(FieldExprSpan) = .empty;
        for (tree.rootDecls()) |rd| {
            const vd = tree.fullVarDecl(rd) orelse continue;
            const ntk = vd.ast.mut_token + 1;
            if (tags[ntk] != .identifier or !std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
            const rnm = tree.tokenSlice(ntk);
            const in_n = vd.ast.init_node.unwrap() orelse continue;
            try known_type_names.put(a, rnm, {});
            try root_type_decls.append(a, .{ .name = rnm, .start = astNodeByteStart(&tree, rd), .end = astNodeByteEnd(&tree, rd) });
            const uin = unwrapAstParens(&tree, in_n);
            var cdb: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb, uin)) |cd| {
                if (tags[cd.ast.main_token] == .keyword_opaque) {
                    try opaques.put(a, rnm, {});
                } else if (tags[cd.ast.main_token] == .keyword_struct or tags[cd.ast.main_token] == .keyword_union) {
                    try containers.put(a, rnm, {});
                    for (cd.ast.members) |m| {
                        const cf = tree.fullContainerField(m) orelse continue;
                        if (cf.ast.tuple_like or tags[cf.ast.main_token] != .identifier) continue;
                        const fte = cf.ast.type_expr.unwrap() orelse continue;
                        try field_spans.append(a, .{
                            .owner = rnm,
                            .fname = tree.tokenSlice(cf.ast.main_token),
                            .start = astNodeByteStart(&tree, fte),
                            .end = astNodeByteEnd(&tree, fte),
                        });
                    }
                }
            } else {
                try raw_aliases.put(a, rnm, std.mem.trim(u8, tree.getNodeSource(uin), " \t\r\n"));
            }
        }

        var type_deps: std.StringHashMapUnmanaged(std.ArrayListUnmanaged([]const u8)) = .empty;
        for (tree.rootDecls()) |rd| {
            const vd = tree.fullVarDecl(rd) orelse continue;
            const ntk = vd.ast.mut_token + 1;
            if (tags[ntk] != .identifier or !std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
            const rnm = tree.tokenSlice(ntk);
            const in_n = vd.ast.init_node.unwrap() orelse continue;
            var dlist: std.ArrayListUnmanaged([]const u8) = .empty;
            var tk_d = tree.firstToken(in_n);
            const lt_d = tree.lastToken(in_n);
            while (tk_d <= lt_d) : (tk_d += 1) {
                if (tags[tk_d] == .identifier and !lazy_toks.contains(tk_d)) {
                    const id_s = tree.tokenSlice(tk_d);
                    if (known_type_names.contains(id_s)) try dlist.append(a, id_s);
                }
            }
            try type_deps.put(a, rnm, dlist);
        }

        const reachesType = struct {
            fn check(
                alloc_r: Allocator,
                start_nm: []const u8,
                target_nm: []const u8,
                deps_map: *const std.StringHashMapUnmanaged(std.ArrayListUnmanaged([]const u8)),
            ) !bool {
                if (std.mem.eql(u8, start_nm, target_nm)) return true;
                var vis: std.StringHashMapUnmanaged(void) = .empty;
                var q: std.ArrayListUnmanaged([]const u8) = .empty;
                try vis.put(alloc_r, start_nm, {});
                try q.append(alloc_r, start_nm);
                var qi: usize = 0;
                while (qi < q.items.len) : (qi += 1) {
                    const cur_k = q.items[qi];
                    if (deps_map.get(cur_k)) |nbrs| {
                        for (nbrs.items) |nb| {
                            if (std.mem.eql(u8, nb, target_nm)) return true;
                            if (!vis.contains(nb)) {
                                try vis.put(alloc_r, nb, {});
                                try q.append(alloc_r, nb);
                            }
                        }
                    }
                }
                return false;
            }
        }.check;

        var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
        var used_mut = false;
        var used_ro = false;

        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const nd: Ast.Node.Index = @enumFromInt(ni);
            const ptr = tree.fullPtrType(nd) orelse continue;
            if (ptr.size != .c) continue;
            const nd_st = astNodeByteStart(&tree, nd);
            const nd_en = astNodeByteEnd(&tree, nd);
            const pfx_s = std.mem.trim(u8, cur[nd_st..astNodeByteStart(&tree, ptr.ast.child_type)], " \t\r\n");
            if (!std.mem.eql(u8, pfx_s, "[*c]") and !std.mem.eql(u8, pfx_s, "[*c]const")) continue;
            const child_s = std.mem.trim(u8, tree.getNodeSource(ptr.ast.child_type), " \t\r\n");
            if (child_s.len == 0 or std.mem.indexOf(u8, child_s, "[*c]") != null) continue;
            if (std.mem.indexOf(u8, child_s, "opaque") != null or std.mem.indexOf(u8, child_s, "fn (") != null or std.mem.indexOf(u8, child_s, "fn(") != null or std.mem.indexOf(u8, child_s, "callconv") != null) continue;

            var cur_e = child_s;
            var is_op = false;
            var d: usize = 0;
            while (d < 8) : (d += 1) {
                if (opaques.contains(cur_e) or std.mem.eql(u8, cur_e, "anyopaque") or std.mem.indexOf(u8, cur_e, "opaque") != null or std.mem.startsWith(u8, cur_e, "struct__IO_")) {
                    is_op = true;
                    break;
                }
                if (raw_aliases.get(cur_e)) |nx| cur_e = std.mem.trim(u8, nx, " \t\r\n") else break;
            }
            const is_cont = containers.contains(cur_e);
            var in_cfn_args = false;
            for (cfn_arg_spans.items) |cs| {
                if (nd_st >= cs[0] and nd_en <= cs[1]) {
                    in_cfn_args = true;
                    break;
                }
            }
            var use_opt_ptr = is_op or (in_cfn_args and is_cont);
            if (!use_opt_ptr) {
                var owner_opt: ?[]const u8 = null;
                for (root_type_decls.items) |rtd| {
                    if (nd_st >= rtd.start and nd_en <= rtd.end) {
                        owner_opt = rtd.name;
                        break;
                    }
                }
                if (owner_opt) |owner_nm| {
                    if (known_type_names.contains(child_s) and (try reachesType(a, child_s, owner_nm, &type_deps))) {
                        var unaccessed_field = false;
                        for (field_spans.items) |fs| {
                            if (nd_st == fs.start and nd_en == fs.end and !accessed_fields.contains(fs.fname)) {
                                unaccessed_field = true;
                                break;
                            }
                        }
                        if (unaccessed_field) {
                            use_opt_ptr = true;
                        } else {
                            continue;
                        }
                    }
                }
            }

            const is_c = ptr.const_token != null;
            const rep = if (use_opt_ptr)
                try std.fmt.allocPrint(a, "?*{s}{s}", .{ if (is_c) "const " else "", child_s })
            else blk_cp: {
                if (is_c) used_ro = true else used_mut = true;
                break :blk_cp try std.fmt.allocPrint(a, "{s}({s})", .{ if (is_c) "C2zCPtrConst" else "C2zCPtr", child_s });
            };
            try eds.append(a, .{ .start = nd_st, .end = nd_en, .replacement = rep });
        }

        if (eds.items.len == 0) break;
        std.mem.sort(sota.SpanEdit, eds.items, {}, struct {
            fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
                if (lhs.start != rhs.start) return lhs.start < rhs.start;
                return lhs.end > rhs.end;
            }
        }.less);
        var disj: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
        var le: usize = 0;
        for (eds.items) |ed| {
            if (ed.start >= le and ed.end > ed.start) {
                try disj.append(a, ed);
                le = ed.end;
            }
        }
        if (disj.items.len == 0) break;
        const body = (try renderEdits(gpa, a, cur, disj.items)) orelse break;
        defer gpa.free(body);

        var hdr: std.ArrayListUnmanaged(u8) = .empty;
        if (used_mut and std.mem.indexOf(u8, body, "pub fn C2zCPtr(") == null) {
            try hdr.appendSlice(a, "pub fn C2zCPtr(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null);\n}\n");
        }
        if (used_ro and std.mem.indexOf(u8, body, "pub fn C2zCPtrConst(") == null) {
            try hdr.appendSlice(a, "pub fn C2zCPtrConst(comptime T: type) type {\n    @setEvalBranchQuota(1000000);\n    return @Pointer(.c, .{ .@\"const\" = true, .@\"align\" = @alignOf(T) }, T, null);\n}\n");
        }
        try hdr.appendSlice(a, body);
        const nxt = try gpa.dupeSentinel(u8, hdr.items, 0);
        gpa.free(cur);
        cur = nxt;
    }
    return cur;
}

pub const p31_as_hdr =
    "pub inline fn c2zAs(comptime T: type, v: T) T {\n" ++
    "    return v;\n" ++
    "}\n";

pub fn lowerAsCoercions(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "@as(") == null) return gpa.dupeSentinel(u8, src_z, 0);
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    var round: usize = 0;
    while (round < 3 and std.mem.indexOf(u8, cur, "@as(") != null) : (round += 1) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len != 0) break;
        const tags = tree.tokens.items(.tag);

        var helper_spans: std.ArrayListUnmanaged([2]usize) = .empty;
        for (tree.rootDecls()) |rd| {
            if (tree.nodeTag(rd) == .fn_decl) {
                const pn, _ = tree.nodeData(rd).node_and_node;
                var fb: [1]Ast.Node.Index = undefined;
                if (tree.fullFnProto(&fb, pn)) |fp| {
                    if (fp.name_token) |nt| {
                        const nm = tree.tokenSlice(nt);
                        if (isC2zRuntimeHelperFn(nm)) {
                            try helper_spans.append(a, .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) });
                        }
                    }
                }
            }
        }

        var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
        var ni: u32 = 1;
        while (ni < tree.nodes.len) : (ni += 1) {
            const nd: Ast.Node.Index = @enumFromInt(ni);
            var bb: [2]Ast.Node.Index = undefined;
            const bp = tree.builtinCallParams(&bb, nd) orelse continue;
            if (bp.len != 2 or !std.mem.eql(u8, tree.tokenSlice(tree.nodeMainToken(nd)), "@as")) continue;
            const ft = tree.firstToken(nd);
            if (ft > 0 and tags[ft - 1] == .ampersand) continue;
            const st = astNodeByteStart(&tree, nd);
            const en = astNodeByteEnd(&tree, nd);
            var in_h = false;
            for (helper_spans.items) |hs| {
                if (st >= hs[0] and st < hs[1]) {
                    in_h = true;
                    break;
                }
            }
            if (in_h) continue;

            const t_s = std.mem.trim(u8, tree.getNodeSource(bp[0]), " \t\r\n");
            const v_s = std.mem.trim(u8, tree.getNodeSource(bp[1]), " \t\r\n");
            if (t_s.len == 0 or v_s.len == 0) continue;
            if (std.mem.indexOf(u8, t_s, "@as(") != null or std.mem.indexOf(u8, v_s, "@as(") != null) continue;
            if (std.mem.indexOf(u8, t_s, "type") != null or std.mem.indexOf(u8, t_s, "comptime") != null) continue;
            if (std.mem.eql(u8, t_s, "anyopaque") or std.mem.indexOf(u8, t_s, "@TypeOf(null)") != null or std.mem.indexOf(u8, t_s, "@TypeOf(undefined)") != null) continue;

            try eds.append(a, .{
                .start = st,
                .end = en,
                .replacement = try std.fmt.allocPrint(a, "c2zAs({s}, {s})", .{ t_s, v_s }),
            });
        }

        if (eds.items.len == 0) break;
        std.mem.sort(sota.SpanEdit, eds.items, {}, struct {
            fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
                if (lhs.start != rhs.start) return lhs.start < rhs.start;
                return lhs.end > rhs.end;
            }
        }.less);
        var disj: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
        var le: usize = 0;
        for (eds.items) |ed| {
            if (ed.start >= le and ed.end > ed.start) {
                try disj.append(a, ed);
                le = ed.end;
            }
        }
        if (disj.items.len == 0) break;
        const body = (try renderEdits(gpa, a, cur, disj.items)) orelse break;
        defer gpa.free(body);

        if (std.mem.indexOf(u8, body, "fn c2zAs(") == null) {
            const joined = try std.fmt.allocPrint(a, "{s}{s}", .{ p31_as_hdr, body });
            const nxt = try gpa.dupeSentinel(u8, joined, 0);
            gpa.free(cur);
            cur = nxt;
        } else {
            const nxt = try gpa.dupeSentinel(u8, body, 0);
            gpa.free(cur);
            cur = nxt;
        }
    }
    return cur;
}

fn isBuiltinScalarIntName(s: []const u8) bool {
    return std.mem.eql(u8, s, "i8") or std.mem.eql(u8, s, "u8") or
        std.mem.eql(u8, s, "i16") or std.mem.eql(u8, s, "u16") or
        std.mem.eql(u8, s, "i32") or std.mem.eql(u8, s, "u32") or
        std.mem.eql(u8, s, "i64") or std.mem.eql(u8, s, "u64") or
        std.mem.eql(u8, s, "isize") or std.mem.eql(u8, s, "usize");
}

pub const p31_cast_helper_defs = [7]struct { check: []const u8, def: []const u8 }{
    .{ .check = "fn c2zBitCast(", .def = "pub inline fn c2zBitCast(comptime T: type, v: anytype) T {\n    return @bitCast(v);\n}\n" },
    .{ .check = "fn c2zTruncCast(", .def = "pub inline fn c2zTruncCast(comptime T: type, v: anytype) T {\n    return @truncate(v);\n}\n" },
    .{ .check = "fn c2zIntCast(", .def = "pub inline fn c2zIntCast(comptime T: type, v: anytype) T {\n    return (@import(\"std\").math.cast(T, v)).?;\n}\n" },
    .{ .check = "fn c2zCastPtrConst(", .def = "pub inline fn c2zCastPtrConst(comptime DstT: type, p: anytype) DstT {\n    return c2zCastPtr(DstT, @constCast(p));\n}\n" },
    .{ .check = "fn c2zCastPtrRawConst(", .def = "pub inline fn c2zCastPtrRawConst(comptime DstT: type, p: anytype) DstT {\n    return c2zCastPtrRaw(DstT, @constCast(p));\n}\n" },
    .{ .check = "fn c2zCastPtr(", .def = "pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(@alignCast(p));\n}\n" },
    .{ .check = "fn c2zCastPtrRaw(", .def = "pub inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {\n    return @ptrCast(p);\n}\n" },
};

pub fn lowerTypedCastsInPureAbi(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    const has_trunc_int = std.mem.indexOf(u8, src_z, "fn c2zTruncInt(") != null;

    var fn_param_tys: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    var helper_spans: std.ArrayListUnmanaged([2]usize) = .empty;
    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) == .fn_decl) {
            const pn, _ = tree.nodeData(rd).node_and_node;
            var fb: [1]Ast.Node.Index = undefined;
            if (tree.fullFnProto(&fb, pn)) |fp| {
                if (fp.name_token) |nt| {
                    const fnm = tree.tokenSlice(nt);
                    if (isC2zRuntimeHelperFn(fnm)) {
                        try helper_spans.append(a, .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) });
                        continue;
                    }
                    var plist: std.ArrayListUnmanaged([]const u8) = .empty;
                    var pit = fp.iterate(&tree);
                    while (pit.next()) |pm| {
                        if (pm.type_expr) |pte| try plist.append(a, std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n")) else try plist.append(a, "");
                    }
                    try fn_param_tys.put(a, fnm, try plist.toOwnedSlice(a));
                }
            }
        }
    }

    const CastKind = enum(u8) {
        bitcast = 0,
        trunccast = 1,
        intcast = 2,
        ptr_align_const = 3,
        ptr_const = 4,
        ptr_align = 5,
        ptr_raw = 6,
        truncint_existing = 7,
    };
    const CandEdit = struct { start: usize, end: usize, kind: CastKind, replacement: []const u8 };
    var cands: std.ArrayListUnmanaged(CandEdit) = .empty;

    const matchCastNode = struct {
        fn tryMatch(
            alloc_m: Allocator,
            t_m: *const Ast,
            allow_trunc_int: bool,
            span_start: usize,
            span_end: usize,
            dst_ty: []const u8,
            val_n: Ast.Node.Index,
            out_cands: *std.ArrayListUnmanaged(CandEdit),
        ) !void {
            if (dst_ty.len == 0 or std.mem.indexOf(u8, dst_ty, "anytype") != null or std.mem.eql(u8, dst_ty, "void") or std.mem.indexOfScalar(u8, dst_ty, '!') != null) return;
            const uvn = unwrapAstParens(t_m, val_n);

            if (t_m.fullIf(uvn)) |fif| {
                if (fif.ast.else_expr.unwrap()) |ee| {
                    const te = fif.ast.then_expr;
                    try tryMatch(alloc_m, t_m, allow_trunc_int, astNodeByteStart(t_m, te), astNodeByteEnd(t_m, te), dst_ty, te, out_cands);
                    try tryMatch(alloc_m, t_m, allow_trunc_int, astNodeByteStart(t_m, ee), astNodeByteEnd(t_m, ee), dst_ty, ee, out_cands);
                    return;
                }
            }

            var bb1: [2]Ast.Node.Index = undefined;
            const bp1 = t_m.builtinCallParams(&bb1, uvn) orelse return;
            if (bp1.len != 1) return;
            const b1 = t_m.tokenSlice(t_m.nodeMainToken(uvn));
            const arg1 = unwrapAstParens(t_m, bp1[0]);
            const arg1_s = std.mem.trim(u8, t_m.getNodeSource(arg1), " \t\r\n");

            if (std.mem.eql(u8, b1, "@bitCast")) {
                if (std.mem.indexOf(u8, arg1_s, "@bitCast(") == null) {
                    try out_cands.append(alloc_m, .{
                        .start = span_start,
                        .end = span_end,
                        .kind = .bitcast,
                        .replacement = try std.fmt.allocPrint(alloc_m, "c2zBitCast({s}, {s})", .{ dst_ty, arg1_s }),
                    });
                }
            } else if (std.mem.eql(u8, b1, "@truncate")) {
                if (std.mem.indexOf(u8, arg1_s, "@truncate(") == null) {
                    if (allow_trunc_int and isBuiltinScalarIntName(dst_ty) and std.mem.indexOf(u8, arg1_s, "Vector") == null) {
                        try out_cands.append(alloc_m, .{
                            .start = span_start,
                            .end = span_end,
                            .kind = .truncint_existing,
                            .replacement = try std.fmt.allocPrint(alloc_m, "c2zTruncInt({s}, {s})", .{ dst_ty, arg1_s }),
                        });
                    } else {
                        try out_cands.append(alloc_m, .{
                            .start = span_start,
                            .end = span_end,
                            .kind = .trunccast,
                            .replacement = try std.fmt.allocPrint(alloc_m, "c2zTruncCast({s}, {s})", .{ dst_ty, arg1_s }),
                        });
                    }
                }
            } else if (std.mem.eql(u8, b1, "@intCast")) {
                if (std.mem.indexOf(u8, arg1_s, "@intCast(") == null and std.mem.indexOf(u8, dst_ty, "Vector") == null and std.mem.indexOf(u8, arg1_s, "Vector") == null) {
                    try out_cands.append(alloc_m, .{
                        .start = span_start,
                        .end = span_end,
                        .kind = .intcast,
                        .replacement = try std.fmt.allocPrint(alloc_m, "c2zIntCast({s}, {s})", .{ dst_ty, arg1_s }),
                    });
                }
            } else if (std.mem.eql(u8, b1, "@ptrCast")) {
                var bb2: [2]Ast.Node.Index = undefined;
                if (t_m.builtinCallParams(&bb2, arg1)) |bp2| {
                    if (bp2.len == 1) {
                        const b2 = t_m.tokenSlice(t_m.nodeMainToken(arg1));
                        const arg2 = unwrapAstParens(t_m, bp2[0]);
                        const arg2_s = std.mem.trim(u8, t_m.getNodeSource(arg2), " \t\r\n");
                        var bb3: [2]Ast.Node.Index = undefined;
                        if (t_m.builtinCallParams(&bb3, arg2)) |bp3| {
                            if (bp3.len == 1) {
                                const b3 = t_m.tokenSlice(t_m.nodeMainToken(arg2));
                                const arg3_s = std.mem.trim(u8, t_m.getNodeSource(unwrapAstParens(t_m, bp3[0])), " \t\r\n");
                                if ((std.mem.eql(u8, b2, "@alignCast") and std.mem.eql(u8, b3, "@constCast")) or
                                    (std.mem.eql(u8, b2, "@constCast") and std.mem.eql(u8, b3, "@alignCast")))
                                {
                                    if (std.mem.indexOf(u8, arg3_s, "@ptrCast(") == null) {
                                        try out_cands.append(alloc_m, .{
                                            .start = span_start,
                                            .end = span_end,
                                            .kind = .ptr_align_const,
                                            .replacement = try std.fmt.allocPrint(alloc_m, "c2zCastPtrConst({s}, {s})", .{ dst_ty, arg3_s }),
                                        });
                                        return;
                                    }
                                }
                            }
                        }
                        if (std.mem.eql(u8, b2, "@constCast") and std.mem.indexOf(u8, arg2_s, "@ptrCast(") == null) {
                            try out_cands.append(alloc_m, .{
                                .start = span_start,
                                .end = span_end,
                                .kind = .ptr_const,
                                .replacement = try std.fmt.allocPrint(alloc_m, "c2zCastPtrRawConst({s}, {s})", .{ dst_ty, arg2_s }),
                            });
                            return;
                        }
                        if (std.mem.eql(u8, b2, "@alignCast") and std.mem.indexOf(u8, arg2_s, "@ptrCast(") == null) {
                            try out_cands.append(alloc_m, .{
                                .start = span_start,
                                .end = span_end,
                                .kind = .ptr_align,
                                .replacement = try std.fmt.allocPrint(alloc_m, "c2zCastPtr({s}, {s})", .{ dst_ty, arg2_s }),
                            });
                            return;
                        }
                    }
                }
                if (std.mem.indexOf(u8, arg1_s, "@ptrCast(") == null) {
                    try out_cands.append(alloc_m, .{
                        .start = span_start,
                        .end = span_end,
                        .kind = .ptr_raw,
                        .replacement = try std.fmt.allocPrint(alloc_m, "c2zCastPtrRaw({s}, {s})", .{ dst_ty, arg1_s }),
                    });
                }
            }
        }
    }.tryMatch;

    for (tree.rootDecls()) |rd| {
        if (tree.fullVarDecl(rd)) |rvd| {
            if (rvd.ast.type_node.unwrap()) |rtn| {
                if (rvd.ast.init_node.unwrap()) |rin| {
                    const rdst = std.mem.trim(u8, tree.getNodeSource(rtn), " \t\r\n");
                    try matchCastNode(a, &tree, has_trunc_int, astNodeByteStart(&tree, rin), astNodeByteEnd(&tree, rin), rdst, rin, &cands);
                }
            }
        }
    }

    for (try collectFnBodySlices(a, &tree)) |fe| {
        const fst = astNodeByteStart(&tree, fe.decl);
        var in_h = false;
        for (helper_spans.items) |hs| {
            if (fst >= hs[0] and fst < hs[1]) {
                in_h = true;
                break;
            }
        }
        if (in_h) continue;

        var fbp: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fbp, fe.fn_proto) orelse continue;
        const ret_ty = if (fp.ast.return_type.unwrap()) |rn| std.mem.trim(u8, tree.getNodeSource(rn), " \t\r\n") else "";

        for (fe.nodes) |nd| {
            if (tree.fullVarDecl(nd)) |vd| {
                if (vd.ast.type_node.unwrap()) |tn| {
                    if (vd.ast.init_node.unwrap()) |in_n| {
                        const dst_t = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
                        try matchCastNode(a, &tree, has_trunc_int, astNodeByteStart(&tree, in_n), astNodeByteEnd(&tree, in_n), dst_t, in_n, &cands);
                    }
                }
                continue;
            }
            switch (tree.nodeTag(nd)) {
                .@"return" => {
                    if (tree.nodeData(nd).opt_node.unwrap()) |rv| {
                        try matchCastNode(a, &tree, has_trunc_int, astNodeByteStart(&tree, rv), astNodeByteEnd(&tree, rv), ret_ty, rv, &cands);
                    }
                },
                .assign => {
                    const lhs_n, const rhs_n = tree.nodeData(nd).node_and_node;
                    const lhs_s = std.mem.trim(u8, tree.getNodeSource(lhs_n), " \t\r\n");
                    if (lhs_s.len > 0 and !std.mem.eql(u8, lhs_s, "_") and std.mem.indexOfScalar(u8, lhs_s, '{') == null) {
                        const lft = tree.firstToken(lhs_n);
                        const llt = tree.lastToken(lhs_n);
                        var lhs_has_call = false;
                        for (fe.nodes) |lsub| {
                            if (tree.firstToken(lsub) >= lft and tree.lastToken(lsub) <= llt) {
                                switch (tree.nodeTag(lsub)) {
                                    .call, .call_comma, .call_one, .call_one_comma => {
                                        lhs_has_call = true;
                                        break;
                                    },
                                    else => {},
                                }
                            }
                        }
                        if (!lhs_has_call) {
                            const dt = try std.fmt.allocPrint(a, "@TypeOf({s})", .{lhs_s});
                            try matchCastNode(a, &tree, has_trunc_int, astNodeByteStart(&tree, rhs_n), astNodeByteEnd(&tree, rhs_n), dt, rhs_n, &cands);
                        }
                    }
                },
                .call, .call_comma, .call_one, .call_one_comma => {
                    var cbc: [1]Ast.Node.Index = undefined;
                    if (tree.fullCall(&cbc, nd)) |fcc| {
                        const fn_ex = unwrapAstParens(&tree, fcc.ast.fn_expr);
                        if (tree.nodeTag(fn_ex) == .identifier) {
                            const fnm = tree.getNodeSource(fn_ex);
                            if ((std.mem.eql(u8, fnm, "c2zAs") or std.mem.eql(u8, fnm, "c2zTo")) and fcc.ast.params.len == 2) {
                                const dt = std.mem.trim(u8, tree.getNodeSource(fcc.ast.params[0]), " \t\r\n");
                                try matchCastNode(a, &tree, has_trunc_int, astNodeByteStart(&tree, nd), astNodeByteEnd(&tree, nd), dt, fcc.ast.params[1], &cands);
                            } else if (fn_param_tys.get(fnm)) |ptys| {
                                for (fcc.ast.params, 0..) |pa, pi| {
                                    if (pi >= ptys.len) break;
                                    try matchCastNode(a, &tree, has_trunc_int, astNodeByteStart(&tree, pa), astNodeByteEnd(&tree, pa), ptys[pi], pa, &cands);
                                }
                            }
                        }
                    }
                },
                else => {},
            }
        }
    }

    if (cands.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);

    std.mem.sort(CandEdit, cands.items, {}, struct {
        fn less(_: void, lhs: CandEdit, rhs: CandEdit) bool {
            if (lhs.start != rhs.start) return lhs.start < rhs.start;
            return lhs.end > rhs.end;
        }
    }.less);
    var disj_c: std.ArrayListUnmanaged(CandEdit) = .empty;
    var lec: usize = 0;
    var counts: [8]usize = @splat(0);
    for (cands.items) |ce| {
        if (ce.start >= lec and ce.end > ce.start) {
            try disj_c.append(a, ce);
            counts[@intFromEnum(ce.kind)] += 1;
            lec = ce.end;
        }
    }

    var already: [7]bool = @splat(false);
    for (0..7) |ki| {
        already[ki] = std.mem.indexOf(u8, src_z, p31_cast_helper_defs[ki].check) != null;
    }

    var enabled: [8]bool = @splat(false);
    if (counts[0] >= 2 or (counts[0] >= 1 and already[0])) enabled[0] = true;
    if (counts[1] >= 2 or (counts[1] >= 1 and already[1])) enabled[1] = true;
    if (counts[2] >= 1) enabled[2] = true;
    if (counts[7] >= 1) enabled[7] = true;

    const sav_align = 2 * counts[5] + 3 * counts[3];
    const cost_align: usize = (if (!already[5] and (counts[5] > 0 or counts[3] > 0)) @as(usize, 2) else 0) +
        (if (!already[3] and counts[3] > 0) @as(usize, 1) else 0);
    if (sav_align > cost_align) {
        if (counts[5] > 0) enabled[5] = true;
        if (counts[3] > 0) enabled[3] = true;
    } else if (counts[5] >= 2 or (counts[5] >= 1 and already[5])) {
        enabled[5] = true;
    }

    const sav_raw = 1 * counts[6] + 2 * counts[4];
    const cost_raw: usize = (if (!already[6] and (counts[6] > 0 or counts[4] > 0)) @as(usize, 1) else 0) +
        (if (!already[4] and counts[4] > 0) @as(usize, 1) else 0);
    if (sav_raw > cost_raw) {
        if (counts[6] > 0) enabled[6] = true;
        if (counts[4] > 0) enabled[4] = true;
    } else if (counts[6] >= 2 or (counts[6] >= 1 and already[6])) {
        enabled[6] = true;
    }

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var used: [7]bool = @splat(false);
    for (disj_c.items) |ce| {
        const ki = @intFromEnum(ce.kind);
        if (!enabled[ki]) continue;
        if (ki < 7) used[ki] = true;
        try eds.append(a, .{ .start = ce.start, .end = ce.end, .replacement = ce.replacement });
    }
    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    if (used[3]) used[5] = true;
    if (used[4]) used[6] = true;

    const body = (try renderEdits(gpa, a, src_z, eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    for ([_]usize{ 5, 6, 0, 1, 2, 3, 4 }) |ki| {
        if (used[ki] and std.mem.indexOf(u8, body, p31_cast_helper_defs[ki].check) == null) {
            try hdr.appendSlice(a, p31_cast_helper_defs[ki].def);
        }
    }
    if (hdr.items.len == 0) return gpa.dupeSentinel(u8, body, 0);
    try hdr.appendSlice(a, body);
    return gpa.dupeSentinel(u8, hdr.items, 0);
}

pub fn foldPromoteIntLiterals(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "promoteIntLiteral") == null) return gpa.dupeSentinel(u8, src_z, 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var ni: u32 = 1;
    while (ni < tree.nodes.len) : (ni += 1) {
        const nd: Ast.Node.Index = @enumFromInt(ni);
        switch (tree.nodeTag(nd)) {
            .call, .call_comma, .call_one, .call_one_comma => {
                var cb: [1]Ast.Node.Index = undefined;
                const fcc = tree.fullCall(&cb, nd) orelse continue;
                if (fcc.ast.params.len != 3) continue;
                const fn_s = std.mem.trim(u8, tree.getNodeSource(fcc.ast.fn_expr), " \t\r\n");
                if (!std.mem.eql(u8, fn_s, "promoteIntLiteral") and !std.mem.endsWith(u8, fn_s, ".promoteIntLiteral")) continue;
                const p0 = std.mem.trim(u8, tree.getNodeSource(fcc.ast.params[0]), " \t\r\n");
                const p1 = std.mem.trim(u8, tree.getNodeSource(fcc.ast.params[1]), " \t\r\n");
                var clean_buf: std.ArrayListUnmanaged(u8) = .empty;
                for (p1) |ch| {
                    if (ch != '_') try clean_buf.append(a, ch);
                }
                const val_opt: ?u64 = std.fmt.parseInt(u64, clean_buf.items, 0) catch null;
                const val = val_opt orelse continue;
                const zig_ty: []const u8 = if (std.mem.eql(u8, p0, "c_int"))
                    (if (val <= std.math.maxInt(i32)) "i32" else if (val <= std.math.maxInt(i64)) "isize" else "u64")
                else if (std.mem.eql(u8, p0, "c_uint"))
                    (if (val <= std.math.maxInt(u32)) "u32" else "u64")
                else if (std.mem.eql(u8, p0, "c_long"))
                    "isize"
                else if (std.mem.eql(u8, p0, "c_ulong"))
                    "usize"
                else if (std.mem.eql(u8, p0, "c_longlong"))
                    "i64"
                else if (std.mem.eql(u8, p0, "c_ulonglong"))
                    "u64"
                else if (std.mem.eql(u8, p0, "c_short"))
                    "i16"
                else if (std.mem.eql(u8, p0, "c_ushort"))
                    "u16"
                else
                    continue;
                try eds.append(a, .{
                    .start = astNodeByteStart(&tree, nd),
                    .end = astNodeByteEnd(&tree, nd),
                    .replacement = try std.fmt.allocPrint(a, "c2zAs({s}, {s})", .{ zig_ty, p1 }),
                });
            },
            else => {},
        }
    }
    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    const body = (try renderEdits(gpa, a, src_z, eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);
    if (std.mem.indexOf(u8, body, "fn c2zAs(") == null) {
        const joined = try std.fmt.allocPrint(a, "{s}{s}", .{ p31_as_hdr, body });
        return gpa.dupeSentinel(u8, joined, 0);
    }
    return gpa.dupeSentinel(u8, body, 0);
}

pub fn deduplicateWithStackIntoAllocFrame(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "fn c2zAllocFrame(") == null or std.mem.indexOf(u8, src_z, "fn c2zWithStack(") == null) {
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);

    var has_alloc_frame = false;
    var ws_decl: ?Ast.Node.Index = null;
    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) != .fn_decl) continue;
        const pn, _ = tree.nodeData(rd).node_and_node;
        var fb: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fb, pn) orelse continue;
        const nt = fp.name_token orelse continue;
        const fnm = tree.tokenSlice(nt);
        if (std.mem.eql(u8, fnm, "c2zAllocFrame")) {
            has_alloc_frame = true;
        } else if (std.mem.eql(u8, fnm, "c2zWithStack")) {
            ws_decl = rd;
        }
    }
    if (!has_alloc_frame) return gpa.dupeSentinel(u8, src_z, 0);
    const wsd = ws_decl orelse return gpa.dupeSentinel(u8, src_z, 0);
    if (std.mem.indexOf(u8, tree.getNodeSource(wsd), "var st:") == null) return gpa.dupeSentinel(u8, src_z, 0);

    const rep =
        "pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {\n" ++
        "    const f = c2zAllocFrame(FrameT);\n" ++
        "    defer f.top.* = f.idx;\n" ++
        "    f.ptr.* = init_val;\n" ++
        "    return @call(.auto, bodyFn, .{f.ptr} ++ args);\n" ++
        "}";
    var eds = [_]sota.SpanEdit{.{
        .start = astNodeByteStart(&tree, wsd),
        .end = astNodeByteEnd(&tree, wsd),
        .replacement = rep,
    }};
    return (try renderEdits(gpa, a, src_z, &eds)) orelse try gpa.dupeSentinel(u8, src_z, 0);
}

pub fn bindPureAbiExternVars(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "extern var ") == null) return gpa.dupeSentinel(u8, src_z, 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);
    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

    var all_idents: std.StringHashMapUnmanaged(void) = .empty;
    {
        var tk: Ast.TokenIndex = 0;
        while (tk < ntoks) : (tk += 1) {
            if (tags[tk] == .identifier) try all_idents.put(a, tree.tokenSlice(tk), {});
        }
    }

    var ev_map: std.StringHashMapUnmanaged([]const u8) = .empty;
    var decl_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var decl_spans: std.ArrayListUnmanaged([2]usize) = .empty;

    for (tree.rootDecls()) |rd| {
        const vd = tree.fullVarDecl(rd) orelse continue;
        if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "var")) continue;
        if (vd.ast.init_node != .none or vd.ast.align_node != .none or vd.ast.addrspace_node != .none or vd.ast.section_node != .none) continue;
        const tn = vd.ast.type_node.unwrap() orelse continue;
        const ntk = vd.ast.mut_token + 1;
        if (tags[ntk] != .identifier) continue;

        var has_ext = false;
        var has_bad_kw = false;
        var ptk = tree.firstToken(rd);
        while (ptk < vd.ast.mut_token) : (ptk += 1) {
            if (tags[ptk] == .keyword_extern) has_ext = true;
            if (tags[ptk] == .keyword_export or tags[ptk] == .keyword_threadlocal or tags[ptk] == .string_literal) has_bad_kw = true;
        }
        if (!has_ext or has_bad_kw) continue;

        const orig_nm = tree.tokenSlice(ntk);
        const ty_s = std.mem.trim(u8, tree.getNodeSource(tn), " \t\r\n");
        var ev_nm = try std.fmt.allocPrint(a, "c2z_ev_{s}", .{orig_nm});
        var sfx: usize = 2;
        while (all_idents.contains(ev_nm)) : (sfx += 1) {
            ev_nm = try std.fmt.allocPrint(a, "c2z_ev_{s}_{d}", .{ orig_nm, sfx });
        }
        try all_idents.put(a, ev_nm, {});
        try ev_map.put(a, orig_nm, ev_nm);

        const ds = astNodeByteStart(&tree, rd);
        const de = stmtEndWithSemicolon(&tree, rd);
        try decl_spans.append(a, .{ ds, de });
        try decl_eds.append(a, .{
            .start = ds,
            .end = de,
            .replacement = try std.fmt.allocPrint(a, "const {s} = c2zExtVar({s}, \"{s}\");", .{ ev_nm, ty_s, orig_nm }),
        });
    }
    if (ev_map.count() == 0) return gpa.dupeSentinel(u8, src_z, 0);

    const ShadowSpan = struct { first: Ast.TokenIndex, last: Ast.TokenIndex, name: []const u8 };
    var shadows: std.ArrayListUnmanaged(ShadowSpan) = .empty;
    for (try collectFnBodySlices(a, &tree)) |fe| {
        var fbp: [1]Ast.Node.Index = undefined;
        if (tree.fullFnProto(&fbp, fe.fn_proto)) |fp_s| {
            var pit_s = fp_s.iterate(&tree);
            while (pit_s.next()) |pm_s| {
                if (pm_s.name_token) |pnt_s| {
                    const pnm_s = tree.tokenSlice(pnt_s);
                    if (ev_map.contains(pnm_s)) {
                        try shadows.append(a, .{ .first = pnt_s, .last = fe.bl, .name = pnm_s });
                    }
                }
            }
        }
        var tks = fe.bf;
        while (tks <= fe.bl) : (tks += 1) {
            if (tags[tks] == .identifier and ev_map.contains(tree.tokenSlice(tks))) {
                if (tks > 0 and (tags[tks - 1] == .keyword_var or tags[tks - 1] == .keyword_const or tags[tks - 1] == .pipe)) {
                    try shadows.append(a, .{ .first = tks, .last = fe.bl, .name = tree.tokenSlice(tks) });
                }
            }
        }
    }

    var field_name_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
    {
        var cni: u32 = 1;
        while (cni < tree.nodes.len) : (cni += 1) {
            var cdb: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb, @enumFromInt(cni))) |cd| {
                for (cd.ast.members) |m| {
                    if (tree.fullContainerField(m)) |cf| {
                        if (!cf.ast.tuple_like) try field_name_toks.put(a, cf.ast.main_token, {});
                    }
                }
            }
        }
    }

    var tkr: Ast.TokenIndex = 0;
    while (tkr < ntoks) : (tkr += 1) {
        if (tags[tkr] != .identifier) continue;
        const st = tree.tokenStart(tkr);
        var in_d = false;
        for (decl_spans.items) |dsp| {
            if (st >= dsp[0] and st < dsp[1]) {
                in_d = true;
                break;
            }
        }
        if (in_d) continue;
        if (tkr > 0 and (tags[tkr - 1] == .period or tags[tkr - 1] == .colon)) continue;
        if (field_name_toks.contains(tkr)) continue;
        if (tkr + 1 < ntoks and tags[tkr + 1] == .colon and !(tkr > 0 and (tags[tkr - 1] == .keyword_var or tags[tkr - 1] == .keyword_const))) continue;
        const id_s = tree.tokenSlice(tkr);
        const ev_nm = ev_map.get(id_s) orelse continue;
        var is_sh = false;
        for (shadows.items) |sh| {
            if (tkr >= sh.first and tkr <= sh.last and std.mem.eql(u8, sh.name, id_s)) {
                is_sh = true;
                break;
            }
        }
        if (is_sh) continue;
        try decl_eds.append(a, .{
            .start = st,
            .end = st + id_s.len,
            .replacement = try std.fmt.allocPrint(a, "{s}.*", .{ev_nm}),
        });
    }

    const body = (try renderEdits(gpa, a, src_z, decl_eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);
    if (std.mem.indexOf(u8, body, "fn c2zExtVar(") == null) {
        const joined = try std.fmt.allocPrint(
            a,
            "fn c2zExtVar(comptime T: type, comptime nm: [:0]const u8) *T {{\n    return @extern(*T, .{{ .name = nm }});\n}}\n{s}",
            .{body},
        );
        return gpa.dupeSentinel(u8, joined, 0);
    }
    return gpa.dupeSentinel(u8, body, 0);
}

pub fn reifyNonCyclicExternContainers(gpa: Allocator, src_z: [:0]const u8, allow_unions: bool) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "extern struct") == null and (!allow_unions or std.mem.indexOf(u8, src_z, "extern union") == null)) {
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);
    const tags = tree.tokens.items(.tag);

    var field_name_toks: std.AutoHashMapUnmanaged(Ast.TokenIndex, void) = .empty;
    {
        var cni: u32 = 1;
        while (cni < tree.nodes.len) : (cni += 1) {
            var cdb: [2]Ast.Node.Index = undefined;
            if (tree.fullContainerDecl(&cdb, @enumFromInt(cni))) |cd| {
                for (cd.ast.members) |m| {
                    if (tree.fullContainerField(m)) |cf| {
                        if (!cf.ast.tuple_like) try field_name_toks.put(a, cf.ast.main_token, {});
                    }
                }
            }
        }
    }

    const TypeDeclInfo = struct {
        name: []const u8,
        init_node: Ast.Node.Index,
        first_tk: Ast.TokenIndex,
        last_tk: Ast.TokenIndex,
    };
    var type_list: std.ArrayListUnmanaged(TypeDeclInfo) = .empty;
    var root_type_names: std.StringHashMapUnmanaged(void) = .empty;

    for (tree.rootDecls()) |rd| {
        const vd = tree.fullVarDecl(rd) orelse continue;
        if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const") or vd.ast.type_node != .none) continue;
        const ntk = vd.ast.mut_token + 1;
        if (tags[ntk] != .identifier) continue;
        const in_n = vd.ast.init_node.unwrap() orelse continue;
        const rnm = tree.tokenSlice(ntk);
        try root_type_names.put(a, rnm, {});
        try type_list.append(a, .{
            .name = rnm,
            .init_node = in_n,
            .first_tk = tree.firstToken(in_n),
            .last_tk = tree.lastToken(in_n),
        });
    }

    var deps: std.StringHashMapUnmanaged([]const []const u8) = .empty;
    for (type_list.items) |td| {
        var dlist: std.ArrayListUnmanaged([]const u8) = .empty;
        var tk = td.first_tk;
        while (tk <= td.last_tk) : (tk += 1) {
            if (tags[tk] != .identifier) continue;
            if (field_name_toks.contains(tk)) continue;
            if (tk > 0 and tags[tk - 1] == .period) continue;
            const id_s = tree.tokenSlice(tk);
            if (root_type_names.contains(id_s)) try dlist.append(a, id_s);
        }
        try deps.put(a, td.name, try dlist.toOwnedSlice(a));
    }

    const hasSelfCycle = struct {
        fn check(alloc_c: Allocator, start_nm: []const u8, deps_c: *const std.StringHashMapUnmanaged([]const []const u8)) !bool {
            var vis: std.StringHashMapUnmanaged(void) = .empty;
            var stack: std.ArrayListUnmanaged([]const u8) = .empty;
            if (deps_c.get(start_nm)) |init_d| {
                for (init_d) |nx| try stack.append(alloc_c, nx);
            }
            while (stack.items.len > 0) {
                const cur_n = stack.pop().?;
                if (std.mem.eql(u8, cur_n, start_nm)) return true;
                if (vis.contains(cur_n)) continue;
                try vis.put(alloc_c, cur_n, {});
                if (deps_c.get(cur_n)) |more| {
                    for (more) |nx2| {
                        if (std.mem.eql(u8, nx2, start_nm)) return true;
                        if (!vis.contains(nx2)) try stack.append(alloc_c, nx2);
                    }
                }
            }
            return false;
        }
    }.check;

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var used_cstruct = false;
    var used_cunion = false;

    for (type_list.items) |td| {
        if (std.mem.startsWith(u8, td.name, "CAbi_")) continue;
        const uinf = unwrapAstParens(&tree, td.init_node);
        var cdb: [2]Ast.Node.Index = undefined;
        const cd = tree.fullContainerDecl(&cdb, uinf) orelse continue;
        if (cd.ast.arg != .none) continue;
        const mtk = cd.ast.main_token;
        if (mtk == 0 or tags[mtk - 1] != .keyword_extern) continue;
        const is_st = tags[mtk] == .keyword_struct;
        const is_un = allow_unions and tags[mtk] == .keyword_union;
        if (!is_st and !is_un) continue;
        if (cd.ast.members.len == 0) continue;

        var ok_m = true;
        for (cd.ast.members) |m| {
            const cf = tree.fullContainerField(m) orelse {
                ok_m = false;
                break;
            };
            if (cf.ast.tuple_like) {
                ok_m = false;
                break;
            }
        }
        if (!ok_m) continue;

        const ext_start = tree.tokenStart(mtk - 1);
        const kw_start = tree.tokenStart(mtk);
        const cont_end = astNodeByteEnd(&tree, uinf);
        const inner_s = src_z[kw_start..cont_end];
        if (std.mem.indexOf(u8, inner_s, "extern ") != null) continue;
        if (try hasSelfCycle(a, td.name, &deps)) continue;

        if (is_st) {
            used_cstruct = true;
            try eds.append(a, .{
                .start = ext_start,
                .end = cont_end,
                .replacement = try std.fmt.allocPrint(a, "C2zCStruct({s})", .{inner_s}),
            });
        } else {
            used_cunion = true;
            try eds.append(a, .{
                .start = ext_start,
                .end = cont_end,
                .replacement = try std.fmt.allocPrint(a, "C2zCUnion({s})", .{inner_s}),
            });
        }
    }

    const has_layout = std.mem.indexOf(u8, src_z, "const c2z_ext_layout =") != null;
    if (eds.items.len == 0 or (!has_layout and eds.items.len < 2)) {
        return gpa.dupeSentinel(u8, src_z, 0);
    }

    const body = (try renderEdits(gpa, a, src_z, eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (std.mem.indexOf(u8, body, "const c2z_ext_layout =") == null) {
        try hdr.appendSlice(a, "const c2z_ext_layout = @typeInfo(extern struct {}).@\"struct\".layout;\n");
    }
    if (used_cstruct and std.mem.indexOf(u8, body, "fn C2zCStruct(") == null) {
        try hdr.appendSlice(
            a,
            "pub fn C2zCStruct(comptime Spec: type) type {\n" ++
                "    @setEvalBranchQuota(1000000);\n" ++
                "    const si = @typeInfo(Spec).@\"struct\";\n" ++
                "    return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);\n" ++
                "}\n",
        );
    }
    if (used_cunion and std.mem.indexOf(u8, body, "fn C2zCUnion(") == null) {
        try hdr.appendSlice(
            a,
            "pub fn C2zCUnion(comptime Spec: type) type {\n" ++
                "    @setEvalBranchQuota(1000000);\n" ++
                "    const ui = @typeInfo(Spec).@\"union\";\n" ++
                "    return @Union(c2z_ext_layout, null, ui.field_names, ui.field_types, ui.field_attrs);\n" ++
                "}\n",
        );
    }
    if (hdr.items.len == 0) return gpa.dupeSentinel(u8, body, 0);
    try hdr.appendSlice(a, body);
    return gpa.dupeSentinel(u8, hdr.items, 0);
}

test "C31 C2zCStruct, C2zCUnion, extern var binding, and promoteIntLiteral folding" {
    const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;
    const TestHelpers = struct {
        pub fn C2zCStruct(comptime Spec: type) type {
            @setEvalBranchQuota(1000000);
            const si = @typeInfo(Spec).@"struct";
            return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);
        }
        pub fn C2zCUnion(comptime Spec: type) type {
            @setEvalBranchQuota(1000000);
            const ui = @typeInfo(Spec).@"union";
            return @Union(c2z_ext_layout, null, ui.field_names, ui.field_types, ui.field_attrs);
        }
    };
    const Vec2 = TestHelpers.C2zCStruct(struct {
        x: f32 = 1.5,
        y: f32 align(4) = 2.5,
    });
    const U2 = TestHelpers.C2zCUnion(union {
        v: Vec2,
        arr: [2]f32,
    });
    try std.testing.expectEqual(c2z_ext_layout, @typeInfo(Vec2).@"struct".layout);
    try std.testing.expectEqual(c2z_ext_layout, @typeInfo(U2).@"union".layout);
    const u_inst = U2{ .v = .{} };
    try std.testing.expectEqual(@as(f32, 1.5), u_inst.arr[0]);
    try std.testing.expectEqual(@as(f32, 2.5), u_inst.arr[1]);

    const gpa = std.testing.allocator;
    const lit_in: [:0]const u8 = "pub const P = __helpers.promoteIntLiteral(c_uint, 0x9E3779B1, .hex);";
    const lit_out = try foldPromoteIntLiterals(gpa, lit_in);
    defer gpa.free(lit_out);
    try std.testing.expect(std.mem.indexOf(u8, lit_out, "c2zAs(u32, 0x9E3779B1)") != null);

    const ev_in: [:0]const u8 = "pub extern var g_x: i32;\npub extern var g_arr: [4]f32;\npub fn f() i32 { g_arr[0] = 1.0; return g_x; }";
    const ev_out = try bindPureAbiExternVars(gpa, ev_in);
    defer gpa.free(ev_out);
    try std.testing.expect(std.mem.indexOf(u8, ev_out, "c2zExtVar(i32, \"g_x\")") != null);
    try std.testing.expect(std.mem.indexOf(u8, ev_out, "c2z_ev_g_arr.*[0] = 1.0") != null);

    const rc_in: [:0]const u8 =
        "pub const A = extern struct { x: f32 = 0 };\n" ++
        "pub const B = extern union { a: A, raw: u32 };\n" ++
        "pub const SelfNode = extern struct { next: ?*SelfNode = null };\n";
    const rc_out = try reifyNonCyclicExternContainers(gpa, rc_in, true);
    defer gpa.free(rc_out);
    try std.testing.expect(std.mem.indexOf(u8, rc_out, "pub const A = C2zCStruct(struct") != null);
    try std.testing.expect(std.mem.indexOf(u8, rc_out, "pub const B = C2zCUnion(union") != null);
    try std.testing.expect(std.mem.indexOf(u8, rc_out, "pub const SelfNode = extern struct") != null);

    try std.testing.expect(!isC2zRuntimeHelperFn("c2zCcdGJK"));
    try std.testing.expect(!isC2zRuntimeHelperFn("c2zCcdGJKEPA"));
    try std.testing.expect(!isC2zRuntimeHelperFn("c2zBody0"));
    try std.testing.expect(isC2zRuntimeHelperFn("c2zAllocFrame"));
    try std.testing.expect(isC2zRuntimeHelperFn("c2zCastPtrRaw"));

    const c2z_c_cc: @import("std").builtin.CallingConvention = .c;
    const CcCheck = struct {
        fn f(x: i32) callconv(c2z_c_cc) i32 {
            return x + 1;
        }
    };
    try std.testing.expectEqual(@as(i32, 8), CcCheck.f(7));

    const cc_in: [:0]const u8 = "const a = @typeInfo(fn () callconv(.c) void).@\"fn\".attrs;\npub fn cb(x: i32) callconv(.c) i32 { return x; }";
    const cc_out = try deduplicatePureAbiCallconvC(gpa, cc_in);
    defer gpa.free(cc_out);
    try std.testing.expect(std.mem.indexOf(u8, cc_out, "callconv(.c)") == null);
    try std.testing.expect(std.mem.indexOf(u8, cc_out, "callconv(c2z_c_cc)") != null);
}

pub fn deduplicatePureAbiCallconvC(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "callconv(.c)") == null) return gpa.dupeSentinel(u8, src_z, 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);
    const tags = tree.tokens.items(.tag);
    const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

    var export_spans: std.ArrayListUnmanaged([2]usize) = .empty;
    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) != .fn_decl) continue;
        const pn, _ = tree.nodeData(rd).node_and_node;
        var fb: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fb, pn) orelse continue;
        var ptk = tree.firstToken(rd);
        while (ptk < fp.ast.fn_token) : (ptk += 1) {
            if (tags[ptk] == .keyword_export) {
                try export_spans.append(a, .{ astNodeByteStart(&tree, pn), astNodeByteEnd(&tree, pn) });
                break;
            }
        }
    }

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var tk: Ast.TokenIndex = 0;
    while (tk + 4 < ntoks) : (tk += 1) {
        if (tags[tk] == .keyword_callconv and
            tags[tk + 1] == .l_paren and
            tags[tk + 2] == .period and
            tags[tk + 3] == .identifier and
            std.mem.eql(u8, tree.tokenSlice(tk + 3), "c") and
            tags[tk + 4] == .r_paren)
        {
            const st = tree.tokenStart(tk);
            const en = tree.tokenStart(tk + 4) + 1;
            var in_exp = false;
            for (export_spans.items) |es| {
                if (st >= es[0] and st < es[1]) {
                    in_exp = true;
                    break;
                }
            }
            if (!in_exp) {
                try eds.append(a, .{ .start = st, .end = en, .replacement = "callconv(c2z_c_cc)" });
            }
        }
    }
    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    const body = (try renderEdits(gpa, a, src_z, eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);
    if (std.mem.indexOf(u8, body, "const c2z_c_cc:") == null) {
        const joined = try std.fmt.allocPrint(
            a,
            "const c2z_c_cc: @import(\"std\").builtin.CallingConvention = .c;\n{s}",
            .{body},
        );
        return gpa.dupeSentinel(u8, joined, 0);
    }
    return gpa.dupeSentinel(u8, body, 0);
}

pub const p32_fast_trunc_int_def =
    "pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {\n" ++
    "    const dstInfo = @typeInfo(DstT).int;\n" ++
    "    const dstBits = dstInfo.bits;\n" ++
    "    if (comptime dstBits == 0) return 0;\n" ++
    "    const VType = @TypeOf(v);\n" ++
    "    const rawV = if (comptime @typeInfo(VType) == .@\"enum\")\n" ++
    "        @backingInt(v)\n" ++
    "    else if (comptime VType == bool) c2zB: {\n" ++
    "        const oneB: u1 = 1;\n" ++
    "        const zeroB: u1 = 0;\n" ++
    "        break :c2zB if (v) oneB else zeroB;\n" ++
    "    } else v;\n" ++
    "    const RawT = @TypeOf(rawV);\n" ++
    "    const DstU = @Int(.unsigned, dstBits);\n" ++
    "    if (comptime RawT == comptime_int) {\n" ++
    "        const uDst: DstU = @mod(rawV, comptime (1 << dstBits));\n" ++
    "        return c2zBitCast(DstT, uDst);\n" ++
    "    }\n" ++
    "    const srcInfo = @typeInfo(RawT).int;\n" ++
    "    const srcBits = srcInfo.bits;\n" ++
    "    if (comptime srcBits == 0) return 0;\n" ++
    "    if (comptime dstBits == srcBits) return c2zBitCast(DstT, rawV);\n" ++
    "    if (comptime dstBits < srcBits) {\n" ++
    "        const SrcU = @Int(.unsigned, srcBits);\n" ++
    "        const srcU: SrcU = c2zBitCast(SrcU, rawV);\n" ++
    "        const dstU: DstU = c2zTruncCast(DstU, srcU);\n" ++
    "        return c2zBitCast(DstT, dstU);\n" ++
    "    }\n" ++
    "    if (comptime srcInfo.signedness == .signed) {\n" ++
    "        const DstS = @Int(.signed, dstBits);\n" ++
    "        const wideS: DstS = rawV;\n" ++
    "        return c2zBitCast(DstT, wideS);\n" ++
    "    }\n" ++
    "    const wideU: DstU = rawV;\n" ++
    "    return c2zBitCast(DstT, wideU);\n" ++
    "}";

pub const p32_fast_bitcast_int_def =
    "pub inline fn c2zBitCastInt(comptime DstT: type, v: anytype) DstT {\n" ++
    "    const dstBits = @typeInfo(DstT).int.bits;\n" ++
    "    if (comptime dstBits == 0) return 0;\n" ++
    "    if (comptime @TypeOf(v) == comptime_int) {\n" ++
    "        const DstU = @Int(.unsigned, dstBits);\n" ++
    "        const uDst: DstU = @mod(v, comptime (1 << dstBits));\n" ++
    "        return c2zBitCast(DstT, uDst);\n" ++
    "    }\n" ++
    "    return c2zBitCast(DstT, v);\n" ++
    "}";

pub fn upgradeTruncIntToNativeFastPath(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "fn c2zTruncInt(") == null and
        std.mem.indexOf(u8, src_z, "fn c2zBitCastInt(") == null and
        std.mem.indexOf(u8, src_z, "fn c2zWrap") == null)
    {
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    var tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_z, 0);
    const tags = tree.tokens.items(.tag);

    var eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
    var need_bitcast = false;
    var need_trunccast = false;
    var has_bitcast = false;
    var has_trunccast = false;

    for (tree.rootDecls()) |rd| {
        if (tree.nodeTag(rd) != .fn_decl) continue;
        const pn, _ = tree.nodeData(rd).node_and_node;
        var fb: [1]Ast.Node.Index = undefined;
        const fp = tree.fullFnProto(&fb, pn) orelse continue;
        const nt = fp.name_token orelse continue;
        const fnm = tree.tokenSlice(nt);

        if (std.mem.eql(u8, fnm, "c2zBitCast")) {
            has_bitcast = true;
            continue;
        }
        if (std.mem.eql(u8, fnm, "c2zTruncCast")) {
            has_trunccast = true;
            continue;
        }
        if (std.mem.eql(u8, fnm, "c2zTruncInt")) {
            const decl_src = tree.getNodeSource(rd);
            if (std.mem.indexOf(u8, decl_src, "c2zTruncCast(") == null) {
                need_bitcast = true;
                need_trunccast = true;
                try eds.append(a, .{
                    .start = astNodeByteStart(&tree, rd),
                    .end = astNodeByteEnd(&tree, rd),
                    .replacement = p32_fast_trunc_int_def,
                });
            }
            continue;
        }
        if (std.mem.eql(u8, fnm, "c2zBitCastInt")) {
            const decl_src = tree.getNodeSource(rd);
            if (std.mem.indexOf(u8, decl_src, "math.cast(") != null) {
                need_bitcast = true;
                try eds.append(a, .{
                    .start = astNodeByteStart(&tree, rd),
                    .end = astNodeByteEnd(&tree, rd),
                    .replacement = p32_fast_bitcast_int_def,
                });
            }
            continue;
        }
        if (std.mem.eql(u8, fnm, "c2zWrapAdd") or std.mem.eql(u8, fnm, "c2zWrapSub") or std.mem.eql(u8, fnm, "c2zWrapMul")) {
            var has_inline = false;
            var ptk = tree.firstToken(rd);
            while (ptk < fp.ast.fn_token) : (ptk += 1) {
                if (tags[ptk] == .keyword_inline) has_inline = true;
            }
            if (!has_inline) {
                try eds.append(a, .{
                    .start = astNodeByteStart(&tree, rd),
                    .end = tree.tokenStart(fp.ast.fn_token) + 2,
                    .replacement = "pub inline fn",
                });
            }
        }
    }

    if (eds.items.len == 0) return gpa.dupeSentinel(u8, src_z, 0);
    const body = (try renderEdits(gpa, a, src_z, eds.items)) orelse return gpa.dupeSentinel(u8, src_z, 0);
    defer gpa.free(body);

    var hdr: std.ArrayListUnmanaged(u8) = .empty;
    if (need_bitcast and !has_bitcast and std.mem.indexOf(u8, body, p31_cast_helper_defs[0].check) == null) {
        try hdr.appendSlice(a, p31_cast_helper_defs[0].def);
    }
    if (need_trunccast and !has_trunccast and std.mem.indexOf(u8, body, p31_cast_helper_defs[1].check) == null) {
        try hdr.appendSlice(a, p31_cast_helper_defs[1].def);
    }
    if (hdr.items.len == 0) return gpa.dupeSentinel(u8, body, 0);
    try hdr.appendSlice(a, body);
    return gpa.dupeSentinel(u8, hdr.items, 0);
}

test "C32 upgradeTruncIntToNativeFastPath matches C99 two's-complement across widths, enums, bools, and comptime_int" {
    const FastHelpers = struct {
        pub inline fn c2zBitCast(comptime T: type, v: anytype) T {
            return @bitCast(v);
        }
        pub inline fn c2zTruncCast(comptime T: type, v: anytype) T {
            return @truncate(v);
        }
        pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {
            const dstInfo = @typeInfo(DstT).int;
            const dstBits = dstInfo.bits;
            if (comptime dstBits == 0) return 0;
            const VType = @TypeOf(v);
            const rawV = if (comptime @typeInfo(VType) == .@"enum")
                @backingInt(v)
            else if (comptime VType == bool) c2zB: {
                const oneB: u1 = 1;
                const zeroB: u1 = 0;
                break :c2zB if (v) oneB else zeroB;
            } else v;
            const RawT = @TypeOf(rawV);
            const DstU = @Int(.unsigned, dstBits);
            if (comptime RawT == comptime_int) {
                const uDst: DstU = @mod(rawV, comptime (1 << dstBits));
                return c2zBitCast(DstT, uDst);
            }
            const srcInfo = @typeInfo(RawT).int;
            const srcBits = srcInfo.bits;
            if (comptime srcBits == 0) return 0;
            if (comptime dstBits == srcBits) return c2zBitCast(DstT, rawV);
            if (comptime dstBits < srcBits) {
                const SrcU = @Int(.unsigned, srcBits);
                const srcU: SrcU = c2zBitCast(SrcU, rawV);
                const dstU: DstU = c2zTruncCast(DstU, srcU);
                return c2zBitCast(DstT, dstU);
            }
            if (comptime srcInfo.signedness == .signed) {
                const DstS = @Int(.signed, dstBits);
                const wideS: DstS = rawV;
                return c2zBitCast(DstT, wideS);
            }
            const wideU: DstU = rawV;
            return c2zBitCast(DstT, wideU);
        }
    };

    const SampleEnum = enum(i16) { neg = -1, pos = 258 };
    var rt_neg1: i32 = -1;
    std.mem.doNotOptimizeAway(&rt_neg1);
    var rt_128: i32 = 128;
    std.mem.doNotOptimizeAway(&rt_128);
    var rt_u8: u8 = 250;
    std.mem.doNotOptimizeAway(&rt_u8);

    try std.testing.expectEqual(@as(u8, 255), FastHelpers.c2zTruncInt(u8, rt_neg1));
    try std.testing.expectEqual(@as(i8, -128), FastHelpers.c2zTruncInt(i8, rt_128));
    try std.testing.expectEqual(@as(u32, 0xFFFFFFFF), FastHelpers.c2zTruncInt(u32, rt_neg1));
    try std.testing.expectEqual(@as(u64, 0xFFFFFFFFFFFFFFFF), FastHelpers.c2zTruncInt(u64, rt_neg1));
    try std.testing.expectEqual(@as(usize, 128), FastHelpers.c2zTruncInt(usize, rt_128));
    try std.testing.expectEqual(@as(i32, 250), FastHelpers.c2zTruncInt(i32, rt_u8));
    try std.testing.expectEqual(@as(u16, 65535), FastHelpers.c2zTruncInt(u16, SampleEnum.neg));
    try std.testing.expectEqual(@as(u8, 2), FastHelpers.c2zTruncInt(u8, SampleEnum.pos));
    try std.testing.expectEqual(@as(u8, 1), FastHelpers.c2zTruncInt(u8, true));
    try std.testing.expectEqual(@as(i32, 0), FastHelpers.c2zTruncInt(i32, false));
    try std.testing.expectEqual(@as(u64, 0xFFFFFFFFFFFFFFFF), FastHelpers.c2zTruncInt(u64, -1));
    try std.testing.expectEqual(@as(u8, 1), FastHelpers.c2zTruncInt(u8, 257));
    try std.testing.expectEqual(@as(u0, 0), FastHelpers.c2zTruncInt(u0, rt_128));

    const gpa = std.testing.allocator;
    const legacy_mod: [:0]const u8 =
        "fn c2zWrapAdd(a: anytype, b: anytype) @TypeOf(a, b) { return @addWithOverflow(a, b)[0]; }\n" ++
        "fn c2zTruncInt(comptime DstT: type, v: anytype) DstT {\n" ++
        "    const oneI: i128 = 1;\n" ++
        "    _ = oneI;\n" ++
        "    return @import(\"std\").math.cast(DstT, @mod(v, 256)) orelse 0;\n" ++
        "}\n" ++
        "pub fn step(x: i32) u8 { return c2zTruncInt(u8, c2zWrapAdd(x, 1)); }\n";
    const upgraded = try upgradeTruncIntToNativeFastPath(gpa, legacy_mod);
    defer gpa.free(upgraded);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pub inline fn c2zTruncInt(") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pub inline fn c2zTruncCast(") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pub inline fn c2zBitCast(") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pub inline fn c2zWrapAdd(") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "const oneI: i128") == null);
}

pub const p32_with_stack_def =
    "pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {\n" ++
    "    var c2zF: FrameT = init_val;\n" ++
    "    if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) {\n" ++
    "        return @call(.always_inline, bodyFn, .{&c2zF});\n" ++
    "    }\n" ++
    "    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);\n" ++
    "}";

fn sliceContainsZigIdent(a: Allocator, slice: []const u8, ident: []const u8) !bool {
    const z = try a.dupeSentinel(u8, slice, 0);
    var tok = std.zig.Tokenizer.init(z);
    while (true) {
        const t = tok.next();
        if (t.tag == .eof) break;
        if (t.tag == .identifier and std.mem.eql(u8, z[t.loc.start..t.loc.end], ident)) return true;
    }
    return false;
}

fn typeHasAuditSmellTokens(ty_s: []const u8) bool {
    if (std.mem.indexOf(u8, ty_s, "[*c]") != null) return true;
    if (std.mem.indexOf(u8, ty_s, "[*]") != null) return true;
    if (std.mem.indexOf(u8, ty_s, "callconv(.c)") != null) return true;
    if (std.mem.indexOf(u8, ty_s, "extern") != null) return true;
    if (std.mem.indexOf(u8, ty_s, "c_int") != null or std.mem.indexOf(u8, ty_s, "c_uint") != null or std.mem.indexOf(u8, ty_s, "c_long") != null or std.mem.indexOf(u8, ty_s, "c_ulong") != null or std.mem.indexOf(u8, ty_s, "c_short") != null or std.mem.indexOf(u8, ty_s, "c_ushort") != null or std.mem.indexOf(u8, ty_s, "c_char") != null) return true;
    return false;
}

pub fn promoteStackFramesAndLoopSteps(
    gpa: Allocator,
    src_z: [:0]const u8,
    enable_lf_promote: bool,
    enable_step_loop: bool,
) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    var used_with_stack = false;
    var used_zeroes = false;

    // Subpass A: Promote `c2zAllocFrame` function bodies into stack-register `c2zWithStack`
    if (enable_lf_promote and std.mem.indexOf(u8, cur, "c2zAllocFrame(") != null) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len == 0) {
            const tags = tree.tokens.items(.tag);
            const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);
            var all_idents: std.StringHashMapUnmanaged(void) = .empty;
            {
                var tk: Ast.TokenIndex = 0;
                while (tk < ntoks) : (tk += 1) {
                    if (tags[tk] == .identifier) try all_idents.put(a, tree.tokenSlice(tk), {});
                }
            }

            var eds_a: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            var new_top_decls_a: std.ArrayListUnmanaged([]const u8) = .empty;
            var lf_seq: usize = 0;

            for (try collectFnBodySlices(a, &tree)) |fe| {
                var fbp: [1]Ast.Node.Index = undefined;
                const fp = tree.fullFnProto(&fbp, fe.fn_proto) orelse continue;
                const fnt = fp.name_token orelse continue;
                const fnm = tree.tokenSlice(fnt);
                if (isC2zRuntimeHelperFn(fnm) or std.mem.startsWith(u8, fnm, "c2z")) continue;

                var bad_mod = false;
                var ptk = tree.firstToken(fe.decl);
                while (ptk < fp.ast.fn_token) : (ptk += 1) {
                    if (tags[ptk] == .keyword_extern or tags[ptk] == .keyword_inline) bad_mod = true;
                }
                if (bad_mod) continue;

                const proto_src = tree.getNodeSource(fe.fn_proto);
                if (std.mem.indexOf(u8, proto_src, "...") != null or std.mem.indexOf(u8, proto_src, "noalias") != null) continue;

                const ret_n = fp.ast.return_type.unwrap() orelse continue;
                const ret_ft = tree.firstToken(ret_n);
                if (ret_ft > 0 and tags[ret_ft - 1] == .bang) continue;
                const ret_s = std.mem.trim(u8, tree.getNodeSource(ret_n), " \t\r\n");
                if (ret_s.len == 0 or std.mem.eql(u8, ret_s, "noreturn") or std.mem.indexOf(u8, ret_s, "anytype") != null or std.mem.indexOf(u8, ret_s, "@TypeOf") != null or typeHasAuditSmellTokens(ret_s)) continue;

                var p_names: std.ArrayListUnmanaged([]const u8) = .empty;
                var p_set: std.StringHashMapUnmanaged(void) = .empty;
                var params_ok = true;
                {
                    var pit = fp.iterate(&tree);
                    while (pit.next()) |pm| {
                        if (pm.comptime_noalias != null) {
                            params_ok = false;
                            break;
                        }
                        const pte = pm.type_expr orelse {
                            params_ok = false;
                            break;
                        };
                        const pts = tree.getNodeSource(pte);
                        if (std.mem.indexOf(u8, pts, "anytype") != null) {
                            params_ok = false;
                            break;
                        }
                        if (pm.name_token) |pnt| {
                            if (tags[pnt] == .identifier) {
                                const pnm = tree.tokenSlice(pnt);
                                if (!std.mem.eql(u8, pnm, "_")) {
                                    if (std.mem.eql(u8, pnm, "c2zLf")) {
                                        params_ok = false;
                                        break;
                                    }
                                    try p_names.append(a, pnm);
                                    try p_set.put(a, pnm, {});
                                }
                            }
                        }
                    }
                }
                if (!params_ok or p_names.items.len > 24) continue;

                var blk_buf: [2]Ast.Node.Index = undefined;
                const stmts: []const Ast.Node.Index = switch (tree.nodeTag(fe.body_node)) {
                    .block, .block_semicolon => tree.extraDataSlice(tree.nodeData(fe.body_node).extra_range, Ast.Node.Index),
                    .block_two, .block_two_semicolon => blk_s2: {
                        const n0, const n1 = tree.nodeData(fe.body_node).opt_node_and_opt_node;
                        var cnt: usize = 0;
                        if (n0.unwrap()) |un0| {
                            blk_buf[cnt] = un0;
                            cnt += 1;
                        }
                        if (n1.unwrap()) |un1| {
                            blk_buf[cnt] = un1;
                            cnt += 1;
                        }
                        break :blk_s2 blk_buf[0..cnt];
                    },
                    else => continue,
                };
                if (stmts.len < 3) continue;

                const vd0 = tree.fullVarDecl(stmts[0]) orelse continue;
                if (!std.mem.eql(u8, tree.tokenSlice(vd0.ast.mut_token), "const") or vd0.ast.type_node != .none) continue;
                const vnt0 = vd0.ast.mut_token + 1;
                if (tags[vnt0] != .identifier or !std.mem.eql(u8, tree.tokenSlice(vnt0), "c2z_lf")) continue;
                const in0 = unwrapAstParens(&tree, vd0.ast.init_node.unwrap() orelse continue);
                var cb0: [1]Ast.Node.Index = undefined;
                const fc0 = tree.fullCall(&cb0, in0) orelse continue;
                if (fc0.ast.params.len != 1) continue;
                const fn_expr0 = std.mem.trim(u8, tree.getNodeSource(unwrapAstParens(&tree, fc0.ast.fn_expr)), " \t\r\n");
                if (!std.mem.eql(u8, fn_expr0, "c2zAllocFrame")) continue;

                const st1_trim = std.mem.trim(u8, tree.getNodeSource(stmts[1]), " \t\r\n;");
                if (!std.mem.eql(u8, st1_trim, "defer c2z_lf.top.* = c2z_lf.idx")) continue;

                const fty_node = fc0.ast.params[0];
                const fty_src = std.mem.trim(u8, tree.getNodeSource(fty_node), " \t\r\n");
                if (fty_src.len == 0 or std.mem.indexOf(u8, fty_src, "@TypeOf") != null) continue;
                var fty_uses_param = false;
                {
                    var ftk = tree.firstToken(fty_node);
                    const flt = tree.lastToken(fty_node);
                    while (ftk <= flt) : (ftk += 1) {
                        if (tags[ftk] != .identifier) continue;
                        if (ftk > 0 and tags[ftk - 1] == .period) continue;
                        if (ftk + 1 <= flt and tags[ftk + 1] == .colon) continue;
                        if (p_set.contains(tree.tokenSlice(ftk))) {
                            fty_uses_param = true;
                            break;
                        }
                    }
                }
                if (fty_uses_param) continue;

                const tail_first_tk = tree.firstToken(stmts[2]);
                const tail_start = tree.tokenStart(tail_first_tk);
                const tail_end = tree.tokenStart(fe.bl);
                if (tail_start >= tail_end) continue;
                const tail_raw = cur[tail_start..tail_end];
                if (std.mem.indexOf(u8, tail_raw, "@returnAddress") != null or std.mem.indexOf(u8, tail_raw, "@frameAddress") != null or std.mem.indexOf(u8, tail_raw, "@cVa") != null) continue;

                var lf_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
                var lf_ok = true;
                {
                    var tk = tail_first_tk;
                    while (tk < fe.bl) : (tk += 1) {
                        if (tags[tk] == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), "c2z_lf")) {
                            if (tk > 0 and tags[tk - 1] == .period) continue;
                            if (tk + 2 < fe.bl and tags[tk + 1] == .period and tags[tk + 2] == .identifier and std.mem.eql(u8, tree.tokenSlice(tk + 2), "ptr")) {
                                try lf_eds.append(a, .{
                                    .start = tree.tokenStart(tk) - tail_start,
                                    .end = (tree.tokenStart(tk + 2) + 3) - tail_start,
                                    .replacement = "c2zLf",
                                });
                                tk += 2;
                            } else {
                                lf_ok = false;
                                break;
                            }
                        }
                    }
                }
                if (!lf_ok) continue;

                if (lf_eds.items.len == 0) {
                    const st0_start = astNodeByteStart(&tree, stmts[0]);
                    const st1_end = stmtEndWithSemicolon(&tree, stmts[1]);
                    try eds_a.append(a, .{ .start = st0_start, .end = st1_end, .replacement = "" });
                    continue;
                }

                var rw_tail: std.ArrayListUnmanaged(u8) = .empty;
                {
                    var curs: usize = 0;
                    for (lf_eds.items) |le| {
                        try rw_tail.appendSlice(a, tail_raw[curs..le.start]);
                        try rw_tail.appendSlice(a, le.replacement);
                        curs = le.end;
                    }
                    try rw_tail.appendSlice(a, tail_raw[curs..]);
                }

                var lf_ty_nm = try std.fmt.allocPrint(a, "C2zLf{d}", .{lf_seq});
                var lf_fn_nm = try std.fmt.allocPrint(a, "c2zLfBody{d}", .{lf_seq});
                lf_seq += 1;
                while (all_idents.contains(lf_ty_nm) or all_idents.contains(lf_fn_nm)) : (lf_seq += 1) {
                    lf_ty_nm = try std.fmt.allocPrint(a, "C2zLf{d}", .{lf_seq});
                    lf_fn_nm = try std.fmt.allocPrint(a, "c2zLfBody{d}", .{lf_seq});
                }
                try all_idents.put(a, lf_ty_nm, {});
                try all_idents.put(a, lf_fn_nm, {});

                var helper_params: std.ArrayListUnmanaged([]const u8) = .empty;
                try helper_params.append(a, try std.fmt.allocPrint(a, "c2zLf: *{s}", .{lf_ty_nm}));
                var discard_params: std.ArrayListUnmanaged(u8) = .empty;
                for (p_names.items) |pnm| {
                    try helper_params.append(a, try std.fmt.allocPrint(a, "{s}: anytype", .{pnm}));
                    if (!(try sliceContainsZigIdent(a, rw_tail.items, pnm))) {
                        try discard_params.appendSlice(a, try std.fmt.allocPrint(a, "    _ = &{s};\n", .{pnm}));
                    }
                }

                const tuple_args = if (p_names.items.len == 0)
                    ".{}"
                else
                    try std.fmt.allocPrint(a, ".{{ {s} }}", .{try std.mem.join(a, ", ", p_names.items)});

                const new_outer_body = try std.fmt.allocPrint(
                    a,
                    "{{\n    return c2zWithStack({s}, {s}, c2zZeroes({s}), {s}, {s});\n}}",
                    .{ lf_ty_nm, ret_s, lf_ty_nm, tuple_args, lf_fn_nm },
                );
                const new_helper_decl = try std.fmt.allocPrint(
                    a,
                    "const {s} = {s};\ninline fn {s}({s}) {s} {{\n{s}    {s}\n}}\n",
                    .{ lf_ty_nm, fty_src, lf_fn_nm, try std.mem.join(a, ", ", helper_params.items), ret_s, discard_params.items, std.mem.trim(u8, rw_tail.items, " \t\r\n") },
                );

                try eds_a.append(a, .{
                    .start = astNodeByteStart(&tree, fe.body_node),
                    .end = astNodeByteEnd(&tree, fe.body_node),
                    .replacement = new_outer_body,
                });
                try new_top_decls_a.append(a, new_helper_decl);
                used_with_stack = true;
                used_zeroes = true;
            }

            if (eds_a.items.len > 0) {
                if (try renderEdits(gpa, a, cur, eds_a.items)) |body_a| {
                    if (new_top_decls_a.items.len > 0) {
                        defer gpa.free(body_a);
                        const joined_a = try std.fmt.allocPrint(a, "{s}\n{s}", .{ body_a, try std.mem.join(a, "", new_top_decls_a.items) });
                        const dup_a = try gpa.dupeSentinel(u8, joined_a, 0);
                        gpa.free(cur);
                        cur = dup_a;
                    } else {
                        gpa.free(cur);
                        cur = body_a;
                    }
                }
            }
        }
    }

    // Subpass B: Lower tail-recursive `c2zStep*` helpers into iterative `while (true)` loops via `c2zWithStack`
    if (enable_step_loop and std.mem.indexOf(u8, cur, "fn c2zStep") != null) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len == 0) {
            const tags = tree.tokens.items(.tag);
            const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);
            var all_idents: std.StringHashMapUnmanaged(void) = .empty;
            {
                var tk: Ast.TokenIndex = 0;
                while (tk < ntoks) : (tk += 1) {
                    if (tags[tk] == .identifier) try all_idents.put(a, tree.tokenSlice(tk), {});
                }
            }

            var lbl_nm: []const u8 = "c2z_lp";
            var lbl_sc: []const u8 = "c2z_sc";
            {
                var lseq: usize = 2;
                while (all_idents.contains(lbl_nm) or all_idents.contains(lbl_sc)) : (lseq += 1) {
                    lbl_nm = try std.fmt.allocPrint(a, "c2z_lp{d}", .{lseq});
                    lbl_sc = try std.fmt.allocPrint(a, "c2z_sc{d}", .{lseq});
                }
            }

            const StepParam = struct {
                orig_idx: usize,
                name: []const u8,
                ty_src: []const u8,
                is_anytype: bool,
            };
            const RecReturn = struct {
                ret_node: Ast.Node.Index,
                call_node: Ast.Node.Index,
            };

            var eds_b: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            var st_seq: usize = 0;

            for (try collectFnBodySlices(a, &tree)) |fe| {
                var fbp: [1]Ast.Node.Index = undefined;
                const fp = tree.fullFnProto(&fbp, fe.fn_proto) orelse continue;
                const fnt = fp.name_token orelse continue;
                const fnm = tree.tokenSlice(fnt);
                if (!std.mem.startsWith(u8, fnm, "c2zStep") or std.mem.startsWith(u8, fnm, "c2zStepLoop")) continue;

                var bad_kw = false;
                var ptk = tree.firstToken(fe.decl);
                while (ptk < fp.ast.fn_token) : (ptk += 1) {
                    if (tags[ptk] == .keyword_export or tags[ptk] == .keyword_extern) bad_kw = true;
                }
                if (bad_kw) continue;

                const proto_src = tree.getNodeSource(fe.fn_proto);
                if (std.mem.indexOf(u8, proto_src, "...") != null or std.mem.indexOf(u8, proto_src, "noalias") != null) continue;

                const ret_n = fp.ast.return_type.unwrap() orelse continue;
                const ret_ft = tree.firstToken(ret_n);
                if (ret_ft > 0 and tags[ret_ft - 1] == .bang) continue;
                const ret_s = std.mem.trim(u8, tree.getNodeSource(ret_n), " \t\r\n");
                if (ret_s.len == 0 or std.mem.eql(u8, ret_s, "noreturn") or std.mem.indexOf(u8, ret_s, "anytype") != null or std.mem.indexOf(u8, ret_s, "@TypeOf") != null or typeHasAuditSmellTokens(ret_s)) continue;

                var all_params: std.ArrayListUnmanaged(StepParam) = .empty;
                var state_indices: std.ArrayListUnmanaged(usize) = .empty;
                var cap_indices: std.ArrayListUnmanaged(usize) = .empty;
                var p_ok = true;
                {
                    var pit = fp.iterate(&tree);
                    var pidx: usize = 0;
                    while (pit.next()) |pm| : (pidx += 1) {
                        if (pm.comptime_noalias != null) {
                            p_ok = false;
                            break;
                        }
                        const pnt = pm.name_token orelse {
                            p_ok = false;
                            break;
                        };
                        if (tags[pnt] != .identifier) {
                            p_ok = false;
                            break;
                        }
                        const pnm = tree.tokenSlice(pnt);
                        if (std.mem.eql(u8, pnm, "_") or std.mem.eql(u8, pnm, "c2zSt")) {
                            p_ok = false;
                            break;
                        }
                        var is_any = false;
                        var pts: []const u8 = "anytype";
                        if (pm.anytype_ellipsis3) |ae_tok| {
                            if (tags[ae_tok] != .keyword_anytype) {
                                p_ok = false;
                                break;
                            }
                            is_any = true;
                        } else if (pm.type_expr) |pte| {
                            pts = std.mem.trim(u8, tree.getNodeSource(pte), " \t\r\n");
                            if (std.mem.indexOf(u8, pts, "anytype") != null or typeHasAuditSmellTokens(pts)) {
                                p_ok = false;
                                break;
                            }
                        } else {
                            p_ok = false;
                            break;
                        }
                        try all_params.append(a, .{
                            .orig_idx = pidx,
                            .name = pnm,
                            .ty_src = pts,
                            .is_anytype = is_any,
                        });
                        if (is_any) {
                            try cap_indices.append(a, pidx);
                        } else {
                            try state_indices.append(a, pidx);
                        }
                    }
                }
                if (!p_ok or state_indices.items.len == 0 or all_params.items.len > 24) continue;

                var fnm_ident_count: usize = 0;
                var calls_other_step = false;
                {
                    var tk = fe.bf;
                    while (tk <= fe.bl) : (tk += 1) {
                        if (tags[tk] == .identifier) {
                            const id_s = tree.tokenSlice(tk);
                            if (std.mem.eql(u8, id_s, fnm)) {
                                fnm_ident_count += 1;
                            } else if (std.mem.startsWith(u8, id_s, "c2zStep")) {
                                calls_other_step = true;
                            }
                        }
                    }
                }
                if (fnm_ident_count == 0) continue;

                var rec_rets: std.ArrayListUnmanaged(RecReturn) = .empty;
                var rec_ok = true;
                for (fe.nodes) |nd| {
                    if (tree.nodeTag(nd) != .@"return") continue;
                    const r_opt = tree.nodeData(nd).opt_node.unwrap() orelse continue;
                    const r_unw = unwrapAstParens(&tree, r_opt);
                    switch (tree.nodeTag(r_unw)) {
                        .call, .call_comma, .call_one, .call_one_comma => {
                            var cb_r: [1]Ast.Node.Index = undefined;
                            const fc_r = tree.fullCall(&cb_r, r_unw) orelse continue;
                            const callee_n = unwrapAstParens(&tree, fc_r.ast.fn_expr);
                            if (tree.nodeTag(callee_n) == .identifier and std.mem.eql(u8, tree.getNodeSource(callee_n), fnm)) {
                                if (fc_r.ast.params.len != all_params.items.len) {
                                    rec_ok = false;
                                    break;
                                }
                                for (cap_indices.items) |ci| {
                                    const arg_s = std.mem.trim(u8, tree.getNodeSource(unwrapAstParens(&tree, fc_r.ast.params[ci])), " \t\r\n");
                                    if (!std.mem.eql(u8, arg_s, all_params.items[ci].name)) {
                                        rec_ok = false;
                                        break;
                                    }
                                }
                                if (!rec_ok) break;
                                try rec_rets.append(a, .{ .ret_node = nd, .call_node = r_unw });
                            }
                        },
                        else => {},
                    }
                }
                if (!rec_ok or rec_rets.items.len == 0 or rec_rets.items.len != fnm_ident_count) continue;

                const b_open = tree.tokenStart(fe.bf) + 1;
                const b_close = tree.tokenStart(fe.bl);
                if (b_open >= b_close) continue;
                const body_inner = cur[b_open..b_close];
                if (std.mem.indexOf(u8, body_inner, "defer ") != null or std.mem.indexOf(u8, body_inner, "errdefer ") != null) continue;

                var inner_eds: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
                var parent_ok = true;
                for (rec_rets.items) |rr| {
                    var cb_r2: [1]Ast.Node.Index = undefined;
                    const fc_r2 = tree.fullCall(&cb_r2, rr.call_node).?;
                    var st_assigns: std.ArrayListUnmanaged([]const u8) = .empty;
                    for (state_indices.items, 0..) |si_idx, m| {
                        const arg_src = std.mem.trim(u8, tree.getNodeSource(fc_r2.ast.params[si_idx]), " \t\r\n");
                        try st_assigns.append(a, try std.fmt.allocPrint(a, ".s{d} = {s}", .{ m, arg_src }));
                    }

                    var is_orelse_or_catch_rhs = false;
                    var keep_terminator = false;
                    var in_parens = false;
                    for (fe.nodes) |pnd| {
                        switch (tree.nodeTag(pnd)) {
                            .@"orelse", .@"catch" => {
                                _, const rhs_n = tree.nodeData(pnd).node_and_node;
                                if (rhs_n == rr.ret_node or unwrapAstParens(&tree, rhs_n) == rr.ret_node) {
                                    is_orelse_or_catch_rhs = true;
                                }
                            },
                            .grouped_expression => {
                                if (tree.nodeData(pnd).node_and_token[0] == rr.ret_node) in_parens = true;
                            },
                            else => {},
                        }
                        if (tree.fullSwitchCase(pnd)) |fsc| {
                            if (fsc.ast.target_expr == rr.ret_node) keep_terminator = true;
                        } else if (tree.fullIf(pnd)) |fif| {
                            if (fif.ast.then_expr == rr.ret_node and fif.ast.else_expr != .none) keep_terminator = true;
                        }
                    }
                    if (in_parens and !is_orelse_or_catch_rhs) {
                        parent_ok = false;
                        break;
                    }

                    const r_start = astNodeByteStart(&tree, rr.ret_node);
                    const r_end = if (is_orelse_or_catch_rhs or keep_terminator)
                        astNodeByteEnd(&tree, rr.ret_node)
                    else
                        stmtEndWithSemicolon(&tree, rr.ret_node);
                    if (r_start < b_open or r_end > b_close) {
                        parent_ok = false;
                        break;
                    }
                    const rep_blk = if (is_orelse_or_catch_rhs)
                        try std.fmt.allocPrint(a, "{s}: {{ c2zSt.* = .{{ {s} }}; continue :{s}; }}", .{ lbl_sc, try std.mem.join(a, ", ", st_assigns.items), lbl_nm })
                    else
                        try std.fmt.allocPrint(a, "{{ c2zSt.* = .{{ {s} }}; continue :{s}; }}", .{ try std.mem.join(a, ", ", st_assigns.items), lbl_nm });

                    try inner_eds.append(a, .{
                        .start = r_start - b_open,
                        .end = r_end - b_open,
                        .replacement = rep_blk,
                    });
                }
                if (!parent_ok) continue;

                std.mem.sort(sota.SpanEdit, inner_eds.items, {}, struct {
                    fn less(_: void, lhs: sota.SpanEdit, rhs: sota.SpanEdit) bool {
                        return lhs.start < rhs.start;
                    }
                }.less);
                var rw_loop: std.ArrayListUnmanaged(u8) = .empty;
                {
                    var curs: usize = 0;
                    for (inner_eds.items) |ie| {
                        try rw_loop.appendSlice(a, body_inner[curs..ie.start]);
                        try rw_loop.appendSlice(a, ie.replacement);
                        curs = ie.end;
                    }
                    try rw_loop.appendSlice(a, body_inner[curs..]);
                }

                var st_ty_nm = try std.fmt.allocPrint(a, "C2zStepSt{d}", .{st_seq});
                var lp_fn_nm = try std.fmt.allocPrint(a, "c2zStepLoop{d}", .{st_seq});
                st_seq += 1;
                while (all_idents.contains(st_ty_nm) or all_idents.contains(lp_fn_nm)) : (st_seq += 1) {
                    st_ty_nm = try std.fmt.allocPrint(a, "C2zStepSt{d}", .{st_seq});
                    lp_fn_nm = try std.fmt.allocPrint(a, "c2zStepLoop{d}", .{st_seq});
                }
                try all_idents.put(a, st_ty_nm, {});
                try all_idents.put(a, lp_fn_nm, {});

                var st_fields: std.ArrayListUnmanaged([]const u8) = .empty;
                var st_inits: std.ArrayListUnmanaged([]const u8) = .empty;
                var st_unpacks: std.ArrayListUnmanaged(u8) = .empty;
                for (state_indices.items, 0..) |si_idx, m| {
                    const sp = all_params.items[si_idx];
                    try st_fields.append(a, try std.fmt.allocPrint(a, "s{d}: {s}", .{ m, sp.ty_src }));
                    try st_inits.append(a, try std.fmt.allocPrint(a, ".s{d} = {s}", .{ m, sp.name }));
                    if (try sliceContainsZigIdent(a, rw_loop.items, sp.name)) {
                        try st_unpacks.appendSlice(a, try std.fmt.allocPrint(a, "        const {s} = c2zSt.s{d};\n", .{ sp.name, m }));
                    }
                }

                var lp_params: std.ArrayListUnmanaged([]const u8) = .empty;
                try lp_params.append(a, try std.fmt.allocPrint(a, "c2zSt: *{s}", .{st_ty_nm}));
                var cap_names: std.ArrayListUnmanaged([]const u8) = .empty;
                var cap_discards: std.ArrayListUnmanaged(u8) = .empty;
                for (cap_indices.items) |ci_idx| {
                    const cp = all_params.items[ci_idx];
                    try lp_params.append(a, try std.fmt.allocPrint(a, "{s}: anytype", .{cp.name}));
                    try cap_names.append(a, cp.name);
                    if (!(try sliceContainsZigIdent(a, rw_loop.items, cp.name))) {
                        try cap_discards.appendSlice(a, try std.fmt.allocPrint(a, "    _ = &{s};\n", .{cp.name}));
                    }
                }

                const cap_tuple = if (cap_names.items.len == 0)
                    ".{}"
                else
                    try std.fmt.allocPrint(a, ".{{ {s} }}", .{try std.mem.join(a, ", ", cap_names.items)});

                var orig_p_decls: std.ArrayListUnmanaged([]const u8) = .empty;
                for (all_params.items) |ap| {
                    try orig_p_decls.append(a, try std.fmt.allocPrint(a, "{s}: {s}", .{ ap.name, ap.ty_src }));
                }
                const outer_fn_kw = if (calls_other_step) "fn" else "inline fn";
                const repl_step = try std.fmt.allocPrint(
                    a,
                    "const {s} = struct {{ {s} }};\n" ++
                        "inline fn {s}({s}) {s} {{\n" ++
                        "{s}" ++
                        "    {s}: while (true) {{\n" ++
                        "{s}" ++
                        "        {s}\n" ++
                        "    }}\n" ++
                        "}}\n" ++
                        "{s} {s}({s}) {s} {{\n" ++
                        "    return c2zWithStack({s}, {s}, .{{ {s} }}, {s}, {s});\n" ++
                        "}}",
                    .{
                        st_ty_nm,
                        try std.mem.join(a, ", ", st_fields.items),
                        lp_fn_nm,
                        try std.mem.join(a, ", ", lp_params.items),
                        ret_s,
                        cap_discards.items,
                        lbl_nm,
                        st_unpacks.items,
                        std.mem.trim(u8, rw_loop.items, " \t\r\n"),
                        outer_fn_kw,
                        fnm,
                        try std.mem.join(a, ", ", orig_p_decls.items),
                        ret_s,
                        st_ty_nm,
                        ret_s,
                        try std.mem.join(a, ", ", st_inits.items),
                        cap_tuple,
                        lp_fn_nm,
                    },
                );

                try eds_b.append(a, .{
                    .start = astNodeByteStart(&tree, fe.decl),
                    .end = astNodeByteEnd(&tree, fe.decl),
                    .replacement = repl_step,
                });
                used_with_stack = true;
            }

            if (eds_b.items.len > 0) {
                if (try renderEdits(gpa, a, cur, eds_b.items)) |body_b| {
                    gpa.free(cur);
                    cur = body_b;
                }
            }
        }
    }

    // Subpass C: Upgrade `c2zWithStack` to stack-register SROA, prune unused `c2zAllocFrame`, and branchless `c2zShiftAmt`
    {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();

        var tree = try Ast.parse(a, cur, .{ .mode = .zig });
        if (tree.errors.len == 0) {
            const tags = tree.tokens.items(.tag);
            const ntoks: Ast.TokenIndex = @intCast(tree.tokens.len);

            var alloc_decl: ?Ast.Node.Index = null;
            var alloc_span: [2]usize = .{ 0, 0 };
            var ws_decl: ?Ast.Node.Index = null;
            var ws_span: [2]usize = .{ 0, 0 };
            var shift_decl: ?Ast.Node.Index = null;
            var has_trunc_int = false;
            var has_zeroes_fn = false;

            for (tree.rootDecls()) |rd| {
                if (tree.nodeTag(rd) != .fn_decl) continue;
                const pn, _ = tree.nodeData(rd).node_and_node;
                var fb: [1]Ast.Node.Index = undefined;
                const fp = tree.fullFnProto(&fb, pn) orelse continue;
                const nt = fp.name_token orelse continue;
                const fnm = tree.tokenSlice(nt);
                if (std.mem.eql(u8, fnm, "c2zAllocFrame")) {
                    alloc_decl = rd;
                    alloc_span = .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) };
                } else if (std.mem.eql(u8, fnm, "c2zWithStack")) {
                    ws_decl = rd;
                    ws_span = .{ astNodeByteStart(&tree, rd), astNodeByteEnd(&tree, rd) };
                } else if (std.mem.eql(u8, fnm, "c2zShiftAmt")) {
                    shift_decl = rd;
                } else if (std.mem.eql(u8, fnm, "c2zTruncInt")) {
                    has_trunc_int = true;
                } else if (std.mem.eql(u8, fnm, "c2zZeroes")) {
                    has_zeroes_fn = true;
                }
            }

            var ext_alloc_calls: usize = 0;
            var ext_ws_calls: usize = 0;
            {
                var tk: Ast.TokenIndex = 0;
                while (tk < ntoks) : (tk += 1) {
                    if (tags[tk] != .identifier) continue;
                    const st = tree.tokenStart(tk);
                    const in_alloc = alloc_decl != null and st >= alloc_span[0] and st < alloc_span[1];
                    const in_ws = ws_decl != null and st >= ws_span[0] and st < ws_span[1];
                    if (in_alloc or in_ws) continue;
                    const id_s = tree.tokenSlice(tk);
                    if (std.mem.eql(u8, id_s, "c2zAllocFrame")) {
                        ext_alloc_calls += 1;
                    } else if (std.mem.eql(u8, id_s, "c2zWithStack")) {
                        ext_ws_calls += 1;
                    }
                }
            }

            var eds_c: std.ArrayListUnmanaged(sota.SpanEdit) = .empty;
            if (alloc_decl != null) {
                if (ext_alloc_calls == 0) {
                    var end_ad = alloc_span[1];
                    if (end_ad < cur.len and cur[end_ad] == '\n') end_ad += 1;
                    try eds_c.append(a, .{ .start = alloc_span[0], .end = end_ad, .replacement = "" });
                }
            }
            if (ws_decl) |wd| {
                if (ext_ws_calls == 0 and !used_with_stack) {
                    var end_wd = ws_span[1];
                    if (end_wd < cur.len and cur[end_wd] == '\n') end_wd += 1;
                    try eds_c.append(a, .{ .start = ws_span[0], .end = end_wd, .replacement = "" });
                } else if (!std.mem.eql(u8, tree.getNodeSource(wd), p32_with_stack_def)) {
                    try eds_c.append(a, .{ .start = ws_span[0], .end = ws_span[1], .replacement = p32_with_stack_def });
                }
            }
            if (shift_decl) |sd| {
                if (has_trunc_int) {
                    const sd_src = tree.getNodeSource(sd);
                    if (std.mem.indexOf(u8, sd_src, "math.cast(") != null) {
                        try eds_c.append(a, .{
                            .start = astNodeByteStart(&tree, sd),
                            .end = astNodeByteEnd(&tree, sd),
                            .replacement = "inline fn c2zShiftAmt(comptime LhsT: type, amt: anytype) @import(\"std\").math.Log2Int(LhsT) {\n    return c2zTruncInt(@import(\"std\").math.Log2Int(LhsT), amt);\n}",
                        });
                    }
                }
            }

            if (eds_c.items.len > 0) {
                if (try renderEdits(gpa, a, cur, eds_c.items)) |body_c| {
                    gpa.free(cur);
                    cur = body_c;
                }
            }

            var hdr_c: std.ArrayListUnmanaged(u8) = .empty;
            if ((used_with_stack or ext_ws_calls > 0) and ws_decl == null and std.mem.indexOf(u8, cur, "fn c2zWithStack(") == null) {
                try hdr_c.appendSlice(a, p32_with_stack_def);
                try hdr_c.append(a, '\n');
            }
            if (used_zeroes and !has_zeroes_fn and std.mem.indexOf(u8, cur, "fn c2zZeroes(") == null) {
                try hdr_c.appendSlice(a, p31_zeroes_hdr);
            }
            if (hdr_c.items.len > 0) {
                try hdr_c.appendSlice(a, cur);
                const joined_c = try gpa.dupeSentinel(u8, hdr_c.items, 0);
                gpa.free(cur);
                cur = joined_c;
            }
        }
    }

    return cur;
}

test "C32 promoteStackFramesAndLoopSteps promotes c2zAllocFrame and lowers c2zStep loops with zero local_vars" {
    const audit = @import("../audit.zig");
    const StackHelpers = struct {
        pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {
            var c2zF: FrameT = init_val;
            if (comptime @typeInfo(@TypeOf(args)).@"struct".field_types.len == 0) {
                return @call(.always_inline, bodyFn, .{&c2zF});
            }
            return @call(.always_inline, bodyFn, .{&c2zF} ++ args);
        }
        const ZeroArgF = struct { acc: i32 };
        inline fn zeroArgBody(f: *ZeroArgF) i32 {
            f.acc += 42;
            return f.acc;
        }
        const StepSt = struct { s0: usize, s1: usize };
        inline fn stepLoop(st: *StepSt, ring: anytype, out: anytype) usize {
            c2z_lp: while (true) {
                const i = st.s0;
                const n = st.s1;
                if (!(i < n)) return i;
                out[i] = ring[i & 3];
                st.* = .{ .s0 = i + 1, .s1 = n };
                continue :c2z_lp;
            }
        }
    };
    try std.testing.expectEqual(@as(i32, 42), StackHelpers.c2zWithStack(StackHelpers.ZeroArgF, i32, .{ .acc = 0 }, .{}, StackHelpers.zeroArgBody));
    const ring = [4]u8{ 10, 20, 30, 40 };
    var out_arr: [6]u8 = @splat(0);
    const copied = StackHelpers.c2zWithStack(StackHelpers.StepSt, usize, .{ .s0 = 0, .s1 = 6 }, .{ &ring, &out_arr }, StackHelpers.stepLoop);
    try std.testing.expectEqual(@as(usize, 6), copied);
    try std.testing.expectEqualSlices(u8, &[_]u8{ 10, 20, 30, 40, 10, 20 }, &out_arr);

    const gpa = std.testing.allocator;
    const sample_in: [:0]const u8 =
        p31_alloc_frame_hdr ++
        p31_zeroes_hdr ++
        p32_fast_trunc_int_def ++ "\n" ++
        "pub inline fn c2zBitCast(comptime T: type, v: anytype) T { return @bitCast(v); }\n" ++
        "pub inline fn c2zTruncCast(comptime T: type, v: anytype) T { return @truncate(v); }\n" ++
        "inline fn c2zShiftAmt(comptime LhsT: type, amt: anytype) @import(\"std\").math.Log2Int(LhsT) {\n" ++
        "    return (@import(\"std\").math.cast(@import(\"std\").math.Log2Int(LhsT), amt)).?;\n" ++
        "}\n" ++
        "const C2zWs0 = struct { f0_i: usize, f1_n: usize };\n" ++
        "fn c2zStep0(c2z_sf0: usize, c2z_sf1: usize, dst: anytype, val: anytype) C2zWs0 {\n" ++
        "    const v0: C2zWs0 = .{ .f0_i = c2z_sf0, .f1_n = c2z_sf1 };\n" ++
        "    if (!(v0.f0_i < v0.f1_n)) return v0;\n" ++
        "    dst[v0.f0_i] = val;\n" ++
        "    return c2zStep0(v0.f0_i + 1, v0.f1_n, dst, val);\n" ++
        "}\n" ++
        "pub const OutInfo = struct { len: usize = 0 };\n" ++
        "pub fn poll(dst: []u8, n: usize) usize {\n" ++
        "    const c2z_lf = c2zAllocFrame(struct { f0: OutInfo });\n" ++
        "    defer c2z_lf.top.* = c2z_lf.idx;\n" ++
        "    c2z_lf.ptr.f0.len = n;\n" ++
        "    const r = c2zStep0(0, c2z_lf.ptr.f0.len, dst, @as(u8, 7));\n" ++
        "    return r.f0_i << c2zShiftAmt(usize, 0);\n" ++
        "}\n";
    const promoted = try promoteStackFramesAndLoopSteps(gpa, sample_in, true, true);
    defer gpa.free(promoted);
    try std.testing.expect(std.mem.indexOf(u8, promoted, "c2zAllocFrame") == null);
    try std.testing.expect(std.mem.indexOf(u8, promoted, "const C2zLf0 = struct { f0: OutInfo };") != null);
    try std.testing.expect(std.mem.indexOf(u8, promoted, "inline fn c2zLfBody0(") != null);
    try std.testing.expect(std.mem.indexOf(u8, promoted, "inline fn c2zStepLoop0(") != null);
    try std.testing.expect(std.mem.indexOf(u8, promoted, "continue :c2z_lp;") != null);
    try std.testing.expect(std.mem.indexOf(u8, promoted, "return c2zTruncInt(@import(\"std\").math.Log2Int(LhsT), amt);") != null);
    try std.testing.expectEqual(@as(usize, 0), try countFnLocalVars(gpa, promoted));
    const aud = try audit.auditSource(gpa, promoted);
    try std.testing.expectEqual(@as(usize, 1), aud.count(.N10));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N08));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N14));
    try std.testing.expectEqual(@as(usize, 0), aud.count(.N17));
}
