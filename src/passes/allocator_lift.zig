//! Pass: Zero-libc Heap Ownership & `std.mem.Allocator` Synthesis (`allocator_lift.zig`)
//!
//! Upgrades C heap shims (`c2zHeapMalloc`, `c2zHeapCalloc`, `c2zHeapRealloc`, `c2zHeapFree`)
//! from `if (builtin.link_libc) std.c.malloc(...) else null` to a zero-`libc`, 16-byte-aligned
//! `std.mem.Allocator` backend (`c2zDefaultAllocator`, `c2zHeapAllocWith`, `c2zHeapCallocWith`,
//! `c2zHeapReallocWith`, `c2zHeapFreeWith`) that works natively on `wasm32-freestanding`,
//! zero-`libc` Linux/native targets, and `-lc` targets alike.
//!
//! For every concrete function (public or internal) that directly or transitively allocates,
//! reallocates, or frees via `c2zHeap*`, synthesizes an idiomatic
//! `<fnName>WithAllocator(c2z_gpa: @import("std").mem.Allocator, ...)` entrypoint and turns the
//! original `<fnName>(...)` into a 1-line forwarding wrapper to `c2zDefaultAllocator()`.
//! This preserves 100% drop-in compatibility with `*_c_abi.zig` shims and function pointers,
//! introduces zero function-body duplication, zero function-local `var`s, and zero Audit v0
//! pattern regressions.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C35Stats = struct {
    heap_helpers_upgraded: usize = 0,
    lifted_pub_fns: usize = 0,
    lifted_internal_fns: usize = 0,
    heap_callsites_rewritten: usize = 0,
    callee_callsites_rewritten: usize = 0,

    pub fn totalLiftedFns(self: C35Stats) usize {
        return self.lifted_pub_fns + self.lifted_internal_fns;
    }
};

pub const LiftResult = struct {
    code: [:0]u8,
    stats: C35Stats,
};

const BytesCastMode = enum {
    cptr_mut,
    cast_ptr_cptr,
    fallback_opaque_bytes,
};

const FnInfo = struct {
    decl_node: Ast.Node.Index,
    name: []const u8,
    is_pub: bool,
    start_byte: usize,
    end_byte: usize,
    body_start_byte: usize,
    body_end_byte: usize,
    params_slice: []const u8,
    ret_slice: []const u8,
    param_names: []const []const u8,
    liftable: bool,
    direct_heap: bool,
    lifted: bool,
};

fn isHeapHelperName(name: []const u8) bool {
    return std.mem.eql(u8, name, "c2zHeapMalloc") or
        std.mem.eql(u8, name, "c2zHeapCalloc") or
        std.mem.eql(u8, name, "c2zHeapRealloc") or
        std.mem.eql(u8, name, "c2zHeapFree");
}

fn isC35RuntimeName(name: []const u8) bool {
    return std.mem.eql(u8, name, "c2zDefaultAllocator") or
        std.mem.eql(u8, name, "c2zHeapAllocWith") or
        std.mem.eql(u8, name, "c2zHeapCallocWith") or
        std.mem.eql(u8, name, "c2zHeapReallocWith") or
        std.mem.eql(u8, name, "c2zHeapFreeWith") or
        std.mem.eql(u8, name, "c2zOpaqueBytes");
}

fn heapWithName(name: []const u8) ?[]const u8 {
    if (std.mem.eql(u8, name, "c2zHeapMalloc")) return "c2zHeapAllocWith";
    if (std.mem.eql(u8, name, "c2zHeapCalloc")) return "c2zHeapCallocWith";
    if (std.mem.eql(u8, name, "c2zHeapRealloc")) return "c2zHeapReallocWith";
    if (std.mem.eql(u8, name, "c2zHeapFree")) return "c2zHeapFreeWith";
    return null;
}

fn nodeStartByte(tree: *const Ast, node: Ast.Node.Index) usize {
    return tree.tokenStart(tree.firstToken(node));
}

fn nodeEndByte(tree: *const Ast, node: Ast.Node.Index) usize {
    const last_tok = tree.lastToken(node);
    return tree.tokenStart(last_tok) + tree.tokenSlice(last_tok).len;
}

fn collectCalledIdents(gpa: Allocator, body_src: []const u8) !std.StringHashMapUnmanaged(void) {
    var set: std.StringHashMapUnmanaged(void) = .empty;
    const z = try gpa.dupeSentinel(u8, body_src, 0);
    defer gpa.free(z);
    var tz = std.zig.Tokenizer.init(z);
    var prev_tag: std.zig.Token.Tag = .invalid;
    var cur = tz.next();
    while (cur.tag != .eof) {
        const nxt = tz.next();
        if (cur.tag == .identifier and nxt.tag == .l_paren and prev_tag != .period) {
            const name = body_src[cur.loc.start..cur.loc.end];
            try set.put(gpa, name, {});
        }
        prev_tag = cur.tag;
        cur = nxt;
    }
    return set;
}

fn rewriteBodyCalls(
    gpa: Allocator,
    body_src: []const u8,
    lifted_map: *const std.StringHashMapUnmanaged(void),
    stats: *C35Stats,
) ![]u8 {
    const z = try gpa.dupeSentinel(u8, body_src, 0);
    defer gpa.free(z);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    var tz = std.zig.Tokenizer.init(z);
    var cursor: usize = 0;
    var prev_tag: std.zig.Token.Tag = .invalid;
    var cur = tz.next();
    while (cur.tag != .eof) {
        const nxt = tz.next();
        if (cur.tag == .identifier and nxt.tag == .l_paren and prev_tag != .period) {
            const name = body_src[cur.loc.start..cur.loc.end];
            const maybe_heap = heapWithName(name);
            const is_lifted_callee = lifted_map.contains(name);
            if (maybe_heap != null or is_lifted_callee) {
                try out.appendSlice(gpa, body_src[cursor..cur.loc.start]);
                if (maybe_heap) |h_name| {
                    try out.appendSlice(gpa, h_name);
                    stats.heap_callsites_rewritten += 1;
                } else {
                    try out.appendSlice(gpa, name);
                    try out.appendSlice(gpa, "WithAllocator");
                    stats.callee_callsites_rewritten += 1;
                }
                const after_lparen = tz.next();
                try out.append(gpa, '(');
                try out.appendSlice(gpa, "c2z_gpa");
                if (after_lparen.tag != .r_paren) {
                    try out.appendSlice(gpa, ", ");
                }
                cursor = nxt.loc.end;
                prev_tag = nxt.tag;
                cur = after_lparen;
                continue;
            }
        }
        prev_tag = cur.tag;
        cur = nxt;
    }
    try out.appendSlice(gpa, body_src[cursor..]);
    return try out.toOwnedSlice(gpa);
}

fn emitRuntimeBlock(
    gpa: Allocator,
    out: *std.ArrayListUnmanaged(u8),
    has_malloc: bool,
    has_calloc: bool,
    has_realloc: bool,
    has_free: bool,
    cast_mode: BytesCastMode,
) !void {
    try out.appendSlice(gpa,
        \\pub inline fn c2zDefaultAllocator() @import("std").mem.Allocator {
        \\    const b = @import("builtin");
        \\    if (b.cpu.arch.isWasm()) return @import("std").heap.wasm_allocator;
        \\    if (b.link_libc) return @import("std").heap.c_allocator;
        \\    return @import("std").heap.page_allocator;
        \\}
        \\
    );
    if ((has_realloc or has_free) and cast_mode == .fallback_opaque_bytes) {
        try out.appendSlice(gpa,
            \\inline fn c2zOpaqueBytes(p: *anyopaque) [*]u8 {
            \\    return @ptrCast(p);
            \\}
            \\
        );
    }
    const bytes_expr = switch (cast_mode) {
        .cptr_mut => "c2zCPtrMut(u8, p)",
        .cast_ptr_cptr => "c2zCastPtr(C2zCPtr(u8), p)",
        .fallback_opaque_bytes => "c2zOpaqueBytes(p)",
    };
    const new_bytes_expr = switch (cast_mode) {
        .cptr_mut => "c2zCPtrMut(u8, new_ptr)",
        .cast_ptr_cptr => "c2zCastPtr(C2zCPtr(u8), new_ptr)",
        .fallback_opaque_bytes => "c2zOpaqueBytes(new_ptr)",
    };

    if (has_malloc or has_realloc) {
        try out.appendSlice(gpa,
            \\fn c2zHeapAllocWith(gpa: @import("std").mem.Allocator, sz: usize) ?*anyopaque {
            \\    const hdr: usize = 16;
            \\    const total_ov = @addWithOverflow(sz, hdr);
            \\    if (total_ov[1] != 0) return null;
            \\    const total = total_ov[0];
            \\    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
            \\    @import("std").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
            \\    return &raw[hdr];
            \\}
            \\
        );
    }
    if (has_calloc) {
        try out.appendSlice(gpa,
            \\fn c2zHeapCallocWith(gpa: @import("std").mem.Allocator, nmemb: usize, sz: usize) ?*anyopaque {
            \\    const prod = @mulWithOverflow(nmemb, sz);
            \\    if (prod[1] != 0) return null;
            \\    const n = prod[0];
            \\    const hdr: usize = 16;
            \\    const total_ov = @addWithOverflow(n, hdr);
            \\    if (total_ov[1] != 0) return null;
            \\    const total = total_ov[0];
            \\    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
            \\    @import("std").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
            \\    if (n > 0) @memset(raw[hdr..total], 0);
            \\    return &raw[hdr];
            \\}
            \\
        );
    }
    if (has_free or has_realloc) {
        try out.appendSlice(gpa, "fn c2zHeapFreeWith(gpa: @import(\"std\").mem.Allocator, ptr: ?*anyopaque) void {\n");
        try out.appendSlice(gpa, "    const p = ptr orelse return;\n");
        try out.appendSlice(gpa, "    const hdr: usize = 16;\n");
        try out.appendSlice(gpa, "    const base = ");
        try out.appendSlice(gpa, bytes_expr);
        try out.appendSlice(gpa, " - hdr;\n");
        try out.appendSlice(gpa, "    const total = @import(\"std\").mem.readInt(usize, base[0..@sizeOf(usize)], .little);\n");
        try out.appendSlice(gpa, "    gpa.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());\n");
        try out.appendSlice(gpa, "}\n");
    }
    if (has_realloc) {
        try out.appendSlice(gpa, "fn c2zHeapReallocWith(gpa: @import(\"std\").mem.Allocator, ptr: ?*anyopaque, sz: usize) ?*anyopaque {\n");
        try out.appendSlice(gpa, "    const p = ptr orelse return c2zHeapAllocWith(gpa, sz);\n");
        try out.appendSlice(gpa, "    if (sz == 0) {\n");
        try out.appendSlice(gpa, "        c2zHeapFreeWith(gpa, p);\n");
        try out.appendSlice(gpa, "        return null;\n");
        try out.appendSlice(gpa, "    }\n");
        try out.appendSlice(gpa, "    const hdr: usize = 16;\n");
        try out.appendSlice(gpa, "    const old_bytes = ");
        try out.appendSlice(gpa, bytes_expr);
        try out.appendSlice(gpa, ";\n");
        try out.appendSlice(gpa, "    const base = old_bytes - hdr;\n");
        try out.appendSlice(gpa, "    const old_total = @import(\"std\").mem.readInt(usize, base[0..@sizeOf(usize)], .little);\n");
        try out.appendSlice(gpa, "    const old_sz = if (old_total > hdr) old_total - hdr else 0;\n");
        try out.appendSlice(gpa, "    const new_ptr = c2zHeapAllocWith(gpa, sz) orelse return null;\n");
        try out.appendSlice(gpa, "    const copy_len = @min(old_sz, sz);\n");
        try out.appendSlice(gpa, "    if (copy_len > 0) @memcpy(");
        try out.appendSlice(gpa, new_bytes_expr);
        try out.appendSlice(gpa, "[0..copy_len], old_bytes[0..copy_len]);\n");
        try out.appendSlice(gpa, "    c2zHeapFreeWith(gpa, p);\n");
        try out.appendSlice(gpa, "    return new_ptr;\n");
        try out.appendSlice(gpa, "}\n");
    }
    if (has_malloc) {
        try out.appendSlice(gpa,
            \\fn c2zHeapMalloc(sz: usize) ?*anyopaque {
            \\    return c2zHeapAllocWith(c2zDefaultAllocator(), sz);
            \\}
            \\
        );
    }
    if (has_calloc) {
        try out.appendSlice(gpa,
            \\fn c2zHeapCalloc(nmemb: usize, sz: usize) ?*anyopaque {
            \\    return c2zHeapCallocWith(c2zDefaultAllocator(), nmemb, sz);
            \\}
            \\
        );
    }
    if (has_realloc) {
        try out.appendSlice(gpa,
            \\fn c2zHeapRealloc(ptr: ?*anyopaque, sz: usize) ?*anyopaque {
            \\    return c2zHeapReallocWith(c2zDefaultAllocator(), ptr, sz);
            \\}
            \\
        );
    }
    if (has_free) {
        try out.appendSlice(gpa,
            \\fn c2zHeapFree(ptr: ?*anyopaque) void {
            \\    c2zHeapFreeWith(c2zDefaultAllocator(), ptr);
            \\}
            \\
        );
    }
}

pub fn liftHeapAllocatorsWithStats(gpa: Allocator, src_z: [:0]const u8) !LiftResult {
    // Fast skip if no c2zHeap* helpers or already lifted
    if (std.mem.indexOf(u8, src_z, "fn c2zHeapMalloc(") == null and
        std.mem.indexOf(u8, src_z, "fn c2zHeapCalloc(") == null and
        std.mem.indexOf(u8, src_z, "fn c2zHeapRealloc(") == null and
        std.mem.indexOf(u8, src_z, "fn c2zHeapFree(") == null)
    {
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }
    if (std.mem.indexOf(u8, src_z, "fn c2zDefaultAllocator(") != null) {
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = try Ast.parse(a, src_z, .{ .mode = .zig });
    if (tree.errors.len != 0) {
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    var has_malloc = false;
    var has_calloc = false;
    var has_realloc = false;
    var has_free = false;
    var has_cptr_mut = false;
    var has_cast_ptr = false;
    var has_cptr_type = false;

    const decls = tree.rootDecls();
    const Span = struct { start: usize, end: usize };
    var heap_decl_spans: std.ArrayListUnmanaged(Span) = .empty;
    var fns: std.ArrayListUnmanaged(FnInfo) = .empty;
    var fn_calls: std.ArrayListUnmanaged(std.StringHashMapUnmanaged(void)) = .empty;
    var existing_names: std.StringHashMapUnmanaged(void) = .empty;

    for (decls) |decl| {
        const tag = tree.nodeTag(decl);
        if (tag != .fn_decl) continue;
        var proto_buf: [1]Ast.Node.Index = undefined;
        const full = tree.fullFnProto(&proto_buf, tree.nodeData(decl).node_and_node[0]) orelse continue;
        const name_tok = full.name_token orelse continue;
        const name = tree.tokenSlice(name_tok);
        try existing_names.put(a, name, {});

        if (std.mem.eql(u8, name, "c2zCPtrMut")) has_cptr_mut = true;
        if (std.mem.eql(u8, name, "c2zCastPtr")) has_cast_ptr = true;
        if (std.mem.eql(u8, name, "C2zCPtr")) has_cptr_type = true;

        if (isHeapHelperName(name) or std.mem.startsWith(u8, name, "c2zZeroLibc")) {
            if (std.mem.eql(u8, name, "c2zHeapMalloc")) has_malloc = true;
            if (std.mem.eql(u8, name, "c2zHeapCalloc")) has_calloc = true;
            if (std.mem.eql(u8, name, "c2zHeapRealloc")) has_realloc = true;
            if (std.mem.eql(u8, name, "c2zHeapFree")) has_free = true;
            try heap_decl_spans.append(a, .{
                .start = nodeStartByte(&tree, decl),
                .end = nodeEndByte(&tree, decl),
            });
            continue;
        }
        if (isC35RuntimeName(name) or std.mem.startsWith(u8, name, "c2z") or std.mem.endsWith(u8, name, "WithAllocator")) {
            continue;
        }
        const is_export = full.extern_export_inline_token != null;
        if (is_export or full.ast.callconv_expr != .none) continue;

        const body_node = tree.nodeData(decl).node_and_node[1];
        const start_b = nodeStartByte(&tree, decl);
        const end_b = nodeEndByte(&tree, decl);
        const body_start_b = nodeStartByte(&tree, body_node);
        const body_end_b = nodeEndByte(&tree, body_node);

        var param_names: std.ArrayListUnmanaged([]const u8) = .empty;
        var liftable = true;
        var pit = full.iterate(&tree);
        while (pit.next()) |param| {
            if (param.comptime_noalias != null or param.anytype_ellipsis3 != null) {
                liftable = false;
                break;
            }
            const p_tok = param.name_token orelse {
                liftable = false;
                break;
            };
            const p_name = tree.tokenSlice(p_tok);
            if (std.mem.eql(u8, p_name, "c2z_gpa") or std.mem.eql(u8, p_name, "_")) {
                liftable = false;
                break;
            }
            try param_names.append(a, p_name);
        }

        const lparen_tok = full.lparen;
        const lparen_start = tree.tokenStart(lparen_tok);
        const ret_node = full.ast.return_type.unwrap() orelse {
            liftable = false;
            continue;
        };
        const ret_start = nodeStartByte(&tree, ret_node);
        const ret_end = nodeEndByte(&tree, ret_node);
        var rparen_pos = ret_start;
        while (rparen_pos > lparen_start and src_z[rparen_pos - 1] != ')') {
            rparen_pos -= 1;
        }
        if (rparen_pos <= lparen_start) {
            liftable = false;
            continue;
        }
        const params_slice = std.mem.trim(u8, src_z[lparen_start + 1 .. rparen_pos - 1], " \t\r\n");
        const ret_slice = src_z[ret_start..ret_end];

        const body_src = src_z[body_start_b..body_end_b];
        const calls = try collectCalledIdents(a, body_src);
        const direct_heap = calls.contains("c2zHeapMalloc") or
            calls.contains("c2zHeapCalloc") or
            calls.contains("c2zHeapRealloc") or
            calls.contains("c2zHeapFree");

        try fns.append(a, .{
            .decl_node = decl,
            .name = name,
            .is_pub = full.visib_token != null,
            .start_byte = start_b,
            .end_byte = end_b,
            .body_start_byte = body_start_b,
            .body_end_byte = body_end_b,
            .params_slice = params_slice,
            .ret_slice = ret_slice,
            .param_names = try param_names.toOwnedSlice(a),
            .liftable = liftable,
            .direct_heap = direct_heap,
            .lifted = liftable and direct_heap,
        });
        try fn_calls.append(a, calls);
    }

    if (!has_malloc and !has_calloc and !has_realloc and !has_free) {
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    const cast_mode: BytesCastMode = if (has_cptr_mut)
        .cptr_mut
    else if (has_cast_ptr and has_cptr_type)
        .cast_ptr_cptr
    else
        .fallback_opaque_bytes;

    // Fixed-point transitive closure
    var changed = true;
    while (changed) {
        changed = false;
        for (fns.items, 0..) |*fi, idx| {
            if (!fi.liftable or fi.lifted) continue;
            const cand_name = try std.fmt.allocPrint(a, "{s}WithAllocator", .{fi.name});
            if (existing_names.contains(cand_name)) continue;
            for (fns.items) |other| {
                if (!other.lifted) continue;
                if (fn_calls.items[idx].contains(other.name)) {
                    fi.lifted = true;
                    changed = true;
                    break;
                }
            }
        }
    }

    var lifted_map: std.StringHashMapUnmanaged(void) = .empty;
    var stats: C35Stats = .{};
    if (has_malloc) stats.heap_helpers_upgraded += 1;
    if (has_calloc) stats.heap_helpers_upgraded += 1;
    if (has_realloc) stats.heap_helpers_upgraded += 1;
    if (has_free) stats.heap_helpers_upgraded += 1;

    for (fns.items) |fi| {
        if (!fi.lifted) continue;
        const cand_name = try std.fmt.allocPrint(a, "{s}WithAllocator", .{fi.name});
        if (existing_names.contains(cand_name)) continue;
        try lifted_map.put(a, fi.name, {});
        if (fi.is_pub) {
            stats.lifted_pub_fns += 1;
        } else {
            stats.lifted_internal_fns += 1;
        }
    }

    const Edit = struct {
        start: usize,
        end: usize,
        replacement: []const u8,
    };
    var edits: std.ArrayListUnmanaged(Edit) = .empty;

    for (heap_decl_spans.items, 0..) |sp, idx| {
        if (idx == 0) {
            var rt_buf: std.ArrayListUnmanaged(u8) = .empty;
            try emitRuntimeBlock(a, &rt_buf, has_malloc, has_calloc, has_realloc, has_free, cast_mode);
            try edits.append(a, .{ .start = sp.start, .end = sp.end, .replacement = std.mem.trimEnd(u8, rt_buf.items, "\n") });
        } else {
            try edits.append(a, .{ .start = sp.start, .end = sp.end, .replacement = "" });
        }
    }

    for (fns.items) |fi| {
        if (!lifted_map.contains(fi.name)) continue;
        const rewritten_body = try rewriteBodyCalls(a, src_z[fi.body_start_byte..fi.body_end_byte], &lifted_map, &stats);
        var buf: std.ArrayListUnmanaged(u8) = .empty;
        const vis = if (fi.is_pub) "pub " else "";
        try buf.appendSlice(a, vis);
        try buf.appendSlice(a, "fn ");
        try buf.appendSlice(a, fi.name);
        try buf.append(a, '(');
        try buf.appendSlice(a, fi.params_slice);
        try buf.appendSlice(a, ") ");
        try buf.appendSlice(a, fi.ret_slice);
        try buf.appendSlice(a, " {\n    return ");
        try buf.appendSlice(a, fi.name);
        try buf.appendSlice(a, "WithAllocator(c2zDefaultAllocator()");
        for (fi.param_names) |pn| {
            try buf.appendSlice(a, ", ");
            try buf.appendSlice(a, pn);
        }
        try buf.appendSlice(a, ");\n}\n");

        try buf.appendSlice(a, vis);
        try buf.appendSlice(a, "fn ");
        try buf.appendSlice(a, fi.name);
        try buf.appendSlice(a, "WithAllocator(c2z_gpa: @import(\"std\").mem.Allocator");
        if (fi.params_slice.len > 0) {
            try buf.appendSlice(a, ", ");
            try buf.appendSlice(a, fi.params_slice);
        }
        try buf.appendSlice(a, ") ");
        try buf.appendSlice(a, fi.ret_slice);
        try buf.append(a, ' ');
        try buf.appendSlice(a, rewritten_body);

        try edits.append(a, .{
            .start = fi.start_byte,
            .end = fi.end_byte,
            .replacement = buf.items,
        });
    }

    std.mem.sort(Edit, edits.items, {}, struct {
        fn lessThan(_: void, lhs: Edit, rhs: Edit) bool {
            return lhs.start < rhs.start;
        }
    }.lessThan);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    for (edits.items) |ed| {
        if (ed.start < pos) continue;
        if (ed.replacement.len == 0) {
            var next_pos = ed.end;
            if (next_pos < src_z.len and src_z[next_pos] == '\n') next_pos += 1;
            try out.appendSlice(gpa, src_z[pos..ed.start]);
            pos = next_pos;
        } else {
            try out.appendSlice(gpa, src_z[pos..ed.start]);
            try out.appendSlice(gpa, ed.replacement);
            pos = ed.end;
        }
    }
    try out.appendSlice(gpa, src_z[pos..]);

    const cand_z = try gpa.dupeSentinel(u8, out.items, 0);
    out.deinit(gpa);
    errdefer gpa.free(cand_z);

    const check_tree = try Ast.parse(a, cand_z, .{ .mode = .zig });
    if (check_tree.errors.len != 0) {
        gpa.free(cand_z);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    return .{ .code = cand_z, .stats = stats };
}

pub fn liftHeapAllocators(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const res = try liftHeapAllocatorsWithStats(gpa, src_z);
    return res.code;
}

test "Pass: liftHeapAllocators synthesizes WithAllocator entrypoints with 0 Audit regressions and idempotence" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\fn c2zHeapMalloc(sz: usize) ?*anyopaque {
        \\    if (@import("builtin").link_libc) return @import("std").c.malloc(sz);
        \\    return null;
        \\}
        \\fn c2zHeapCalloc(nmemb: usize, sz: usize) ?*anyopaque {
        \\    if (@import("builtin").link_libc) return @import("std").c.calloc(nmemb, sz);
        \\    return null;
        \\}
        \\fn c2zHeapRealloc(ptr: ?*anyopaque, sz: usize) ?*anyopaque {
        \\    if (@import("builtin").link_libc) return @import("std").c.realloc(ptr, sz);
        \\    return null;
        \\}
        \\fn c2zHeapFree(ptr: ?*anyopaque) void {
        \\    if (@import("builtin").link_libc) @import("std").c.free(ptr);
        \\}
        \\pub fn C2zCPtr(comptime T: type) type {
        \\    return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null);
        \\}
        \\inline fn c2zCPtrMut(comptime T: type, p: anytype) C2zCPtr(T) {
        \\    return @ptrCast(@alignCast(p));
        \\}
        \\fn allocBuf(n: usize) ?*anyopaque {
        \\    return c2zHeapCalloc(n, 4);
        \\}
        \\pub fn makeBuf(n: usize) ?*anyopaque {
        \\    const p = allocBuf(n);
        \\    return c2zHeapRealloc(p, n * 8);
        \\}
        \\pub fn freeBuf(p: ?*anyopaque) void {
        \\    c2zHeapFree(p);
        \\}
        \\
    ;

    const aud0 = try audit.auditSource(gpa, sample);
    const res = try liftHeapAllocatorsWithStats(gpa, sample);
    defer gpa.free(res.code);

    try std.testing.expectEqual(@as(usize, 4), res.stats.heap_helpers_upgraded);
    try std.testing.expectEqual(@as(usize, 2), res.stats.lifted_pub_fns);
    try std.testing.expectEqual(@as(usize, 1), res.stats.lifted_internal_fns);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub inline fn c2zDefaultAllocator()") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub fn makeBufWithAllocator(c2z_gpa: @import(\"std\").mem.Allocator, n: usize) ?*anyopaque") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "allocBufWithAllocator(c2z_gpa, n)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "c2zHeapReallocWith(c2z_gpa, p, n * 8)") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub fn freeBufWithAllocator(c2z_gpa: @import(\"std\").mem.Allocator, p: ?*anyopaque) void") != null);

    const aud1 = try audit.auditSource(gpa, res.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));

    const res2 = try liftHeapAllocatorsWithStats(gpa, res.code);
    defer gpa.free(res2.code);
    try std.testing.expectEqualStrings(res.code, res2.code);
}

test "Pass: zero-libc 16-byte-aligned Allocator backend passes leak-free under std.testing.allocator" {
    const gpa = std.testing.allocator;
    const S = struct {
        fn allocWith(a: Allocator, sz: usize) ?*anyopaque {
            const hdr: usize = 16;
            const total_ov = @addWithOverflow(sz, hdr);
            if (total_ov[1] != 0) return null;
            const total = total_ov[0];
            const raw = a.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
            std.mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
            return &raw[hdr];
        }
        fn callocWith(a: Allocator, nmemb: usize, sz: usize) ?*anyopaque {
            const prod = @mulWithOverflow(nmemb, sz);
            if (prod[1] != 0) return null;
            const n = prod[0];
            const hdr: usize = 16;
            const total_ov = @addWithOverflow(n, hdr);
            if (total_ov[1] != 0) return null;
            const total = total_ov[0];
            const raw = a.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
            std.mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
            if (n > 0) @memset(raw[hdr..total], 0);
            return &raw[hdr];
        }
        fn freeWith(a: Allocator, ptr: ?*anyopaque) void {
            const p = ptr orelse return;
            const hdr: usize = 16;
            const base: [*]u8 = @as([*]u8, @ptrCast(p)) - hdr;
            const total = std.mem.readInt(usize, base[0..@sizeOf(usize)], .little);
            a.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());
        }
        fn reallocWith(a: Allocator, ptr: ?*anyopaque, sz: usize) ?*anyopaque {
            const p = ptr orelse return allocWith(a, sz);
            if (sz == 0) {
                freeWith(a, p);
                return null;
            }
            const hdr: usize = 16;
            const old_bytes: [*]u8 = @ptrCast(p);
            const base = old_bytes - hdr;
            const old_total = std.mem.readInt(usize, base[0..@sizeOf(usize)], .little);
            const old_sz = if (old_total > hdr) old_total - hdr else 0;
            const new_ptr = allocWith(a, sz) orelse return null;
            const copy_len = @min(old_sz, sz);
            if (copy_len > 0) @memcpy(@as([*]u8, @ptrCast(new_ptr))[0..copy_len], old_bytes[0..copy_len]);
            freeWith(a, p);
            return new_ptr;
        }
    };

    const p0 = S.callocWith(gpa, 8, @sizeOf(u32)) orelse return error.OutOfMemory;
    const words0: [*]u32 = @ptrCast(@alignCast(p0));
    try std.testing.expectEqual(@as(usize, 0), @intFromPtr(p0) % 16);
    for (0..8) |i| try std.testing.expectEqual(@as(u32, 0), words0[i]);
    words0[0] = 0xDEADBEEF;
    words0[7] = 0xCAFEBABE;

    const p1 = S.reallocWith(gpa, p0, 32 * @sizeOf(u32)) orelse return error.OutOfMemory;
    const words1: [*]u32 = @ptrCast(@alignCast(p1));
    try std.testing.expectEqual(@as(usize, 0), @intFromPtr(p1) % 16);
    try std.testing.expectEqual(@as(u32, 0xDEADBEEF), words1[0]);
    try std.testing.expectEqual(@as(u32, 0xCAFEBABE), words1[7]);
    S.freeWith(gpa, p1);
}
