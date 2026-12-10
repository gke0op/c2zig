//! Pass (Operation True-Zig): Natural-Zig Unwrapper & Disguise Auditor (`p61_natural_zig.zig`).
//! Addresses wrapper-macro smell disguises by unwrapping comptime-indirection wrappers back into
//! authentic, idiomatic Zig (`extern struct`, `extern union`, `[*]T` / `?[*]T` / `[*c]T`,
//! `?*const fn(...) callconv(.c)`, `@ptrCast(@alignCast(...))`, `std.mem.zeroes`, `@as`),
//! performing Sema-gated `[*c]T -> [*]T` / `?[*]T` promotions, pruning unreferenced OS/SDK header
//! tag containers, and auditing wrapper counts transparently.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;

pub const WrapperAudit = struct {
    c2z_cstruct: usize = 0,
    c2z_cunion: usize = 0,
    c2z_cptr: usize = 0,
    c2z_cptr_const: usize = 0,
    c2z_cptr_lazy: usize = 0,
    c2z_cfn: usize = 0,
    bytes_to_value_ptr_cast: usize = 0,

    pub fn total(self: WrapperAudit) usize {
        return self.c2z_cstruct + self.c2z_cunion + self.c2z_cptr +
            self.c2z_cptr_const + self.c2z_cptr_lazy + self.c2z_cfn +
            self.bytes_to_value_ptr_cast;
    }
};

fn isIdentChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

fn countCallToken(src: []const u8, tok: []const u8) usize {
    var cnt: usize = 0;
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, tok)) |idx| {
        const prev_ok = (idx == 0 or !isIdentChar(src[idx - 1]));
        if (prev_ok) cnt += 1;
        pos = idx + tok.len;
    }
    return cnt;
}

/// Transparently audit how many comptime-wrapper smell disguises remain in `src`.
pub fn auditWrapperDisguises(src: []const u8) WrapperAudit {
    var a: WrapperAudit = .{};
    a.c2z_cstruct = countCallToken(src, "C2zCStruct(");
    a.c2z_cunion = countCallToken(src, "C2zCUnion(");
    a.c2z_cptr = countCallToken(src, "C2zCPtr(");
    a.c2z_cptr_const = countCallToken(src, "C2zCPtrConst(");
    a.c2z_cptr_lazy = countCallToken(src, "C2zCPtrLazy(");
    a.c2z_cfn = countCallToken(src, "C2zCFn(");
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, "bytesToValue(")) |idx| {
        const end = @min(src.len, idx + 120);
        if (std.mem.indexOf(u8, src[idx..end], "asBytes(") != null) {
            a.bytes_to_value_ptr_cast += 1;
        }
        pos = idx + "bytesToValue(".len;
    }
    return a;
}

fn findMatchingParen(s: []const u8, open_idx: usize) ?usize {
    if (open_idx >= s.len or s[open_idx] != '(') return null;
    var depth: usize = 0;
    var i = open_idx;
    var in_str = false;
    var in_chr = false;
    while (i < s.len) : (i += 1) {
        const c = s[i];
        if (in_str) {
            if (c == '\\' and i + 1 < s.len) {
                i += 1;
            } else if (c == '"') {
                in_str = false;
            }
            continue;
        }
        if (in_chr) {
            if (c == '\\' and i + 1 < s.len) {
                i += 1;
            } else if (c == '\'') {
                in_chr = false;
            }
            continue;
        }
        if (c == '"') {
            in_str = true;
        } else if (c == '\'') {
            in_chr = true;
        } else if (c == '(') {
            depth += 1;
        } else if (c == ')') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn findMatchingBrace(s: []const u8, open_idx: usize) ?usize {
    if (open_idx >= s.len or s[open_idx] != '{') return null;
    var depth: usize = 0;
    var i = open_idx;
    var in_str = false;
    while (i < s.len) : (i += 1) {
        const c = s[i];
        if (in_str) {
            if (c == '\\' and i + 1 < s.len) i += 1 else if (c == '"') in_str = false;
            continue;
        }
        if (c == '"') in_str = true else if (c == '{') depth += 1 else if (c == '}') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn findTopLevelComma(s: []const u8) ?usize {
    var pdepth: usize = 0;
    var bdepth: usize = 0;
    var cdepth: usize = 0;
    var in_str = false;
    var i: usize = 0;
    while (i < s.len) : (i += 1) {
        const c = s[i];
        if (in_str) {
            if (c == '\\' and i + 1 < s.len) {
                i += 1;
            } else if (c == '"') {
                in_str = false;
            }
            continue;
        }
        if (c == '"') {
            in_str = true;
        } else if (c == '(') {
            pdepth += 1;
        } else if (c == ')') {
            if (pdepth > 0) pdepth -= 1;
        } else if (c == '[') {
            bdepth += 1;
        } else if (c == ']') {
            if (bdepth > 0) bdepth -= 1;
        } else if (c == '{') {
            cdepth += 1;
        } else if (c == '}') {
            if (cdepth > 0) cdepth -= 1;
        } else if (c == ',' and pdepth == 0 and bdepth == 0 and cdepth == 0) {
            return i;
        }
    }
    return null;
}

fn unwrapStructOrUnion(gpa: Allocator, src: []const u8, wrapper: []const u8, kw: []const u8, repl_kw: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var i: usize = 0;
    while (i < src.len) {
        if (std.mem.startsWith(u8, src[i..], wrapper) and (i == 0 or !isIdentChar(src[i - 1]))) {
            const open_p = i + wrapper.len - 1;
            if (findMatchingParen(src, open_p)) |close_p| {
                const inner = std.mem.trim(u8, src[open_p + 1 .. close_p], " \t\r\n");
                if (std.mem.startsWith(u8, inner, kw)) {
                    try out.appendSlice(gpa, repl_kw);
                    try out.appendSlice(gpa, inner[kw.len..]);
                    i = close_p + 1;
                    continue;
                }
            }
        }
        try out.append(gpa, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

fn unwrapUnaryType(gpa: Allocator, src: []const u8, wrapper: []const u8, prefix: []const u8) ![]u8 {
    var cur = try gpa.dupe(u8, src);
    var pass: usize = 0;
    while (pass < 4) : (pass += 1) {
        var changed = false;
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        var i: usize = 0;
        while (i < cur.len) {
            if (std.mem.startsWith(u8, cur[i..], wrapper) and (i == 0 or !isIdentChar(cur[i - 1]))) {
                const open_p = i + wrapper.len - 1;
                if (findMatchingParen(cur, open_p)) |close_p| {
                    const inner = std.mem.trim(u8, cur[open_p + 1 .. close_p], " \t\r\n");
                    if (std.mem.indexOf(u8, inner, "comptime ") == null) {
                        try out.appendSlice(gpa, prefix);
                        try out.appendSlice(gpa, inner);
                        i = close_p + 1;
                        changed = true;
                        continue;
                    }
                }
            }
            try out.append(gpa, cur[i]);
            i += 1;
        }
        gpa.free(cur);
        cur = try out.toOwnedSlice(gpa);
        if (!changed) break;
    }
    return cur;
}

fn unwrapC2zCFn(gpa: Allocator, src: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const tok = "C2zCFn(";
    var i: usize = 0;
    while (i < src.len) {
        if (std.mem.startsWith(u8, src[i..], tok) and (i == 0 or !isIdentChar(src[i - 1]))) {
            const open_p = i + tok.len - 1;
            if (findMatchingParen(src, open_p)) |close_p| {
                const inner = std.mem.trim(u8, src[open_p + 1 .. close_p], " \t\r\n");
                if (std.mem.indexOf(u8, inner, "comptime ") == null) {
                    if (findTopLevelComma(inner)) |comma| {
                        const p_arg = std.mem.trim(u8, inner[0..comma], " \t\r\n");
                        const r_arg = std.mem.trim(u8, inner[comma + 1 ..], " \t\r\n");
                        if (std.mem.startsWith(u8, p_arg, "&.{") and std.mem.endsWith(u8, p_arg, "}")) {
                            const params = std.mem.trim(u8, p_arg[3 .. p_arg.len - 1], " \t\r\n");
                            try out.appendSlice(gpa, "?*const fn (");
                            try out.appendSlice(gpa, params);
                            try out.appendSlice(gpa, ") callconv(.c) ");
                            try out.appendSlice(gpa, r_arg);
                            i = close_p + 1;
                            continue;
                        }
                    }
                }
            }
        }
        try out.append(gpa, src[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

fn unwrapCastPtrHelpers(gpa: Allocator, src: []const u8) ![]u8 {
    var cur = try gpa.dupe(u8, src);
    const specs = [_]struct { tok: []const u8, fmt: []const u8 }{
        .{ .tok = "c2zCastPtr(", .fmt = "@as({s}, @ptrCast(@alignCast({s})))" },
        .{ .tok = "c2zCastPtrRawConst(", .fmt = "@as({s}, @ptrCast(@constCast({s})))" },
        .{ .tok = "c2zCPtrMut(", .fmt = "@as([*c]{s}, @ptrCast(@alignCast(@constCast({s}))))" },
    };
    inline for (specs) |sp| {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        var i: usize = 0;
        while (i < cur.len) {
            if (std.mem.startsWith(u8, cur[i..], sp.tok) and (i == 0 or !isIdentChar(cur[i - 1]))) {
                const open_p = i + sp.tok.len - 1;
                if (findMatchingParen(cur, open_p)) |close_p| {
                    const inner = std.mem.trim(u8, cur[open_p + 1 .. close_p], " \t\r\n");
                    if (std.mem.indexOf(u8, inner, "comptime ") == null) {
                        if (findTopLevelComma(inner)) |comma| {
                            const t_arg = std.mem.trim(u8, inner[0..comma], " \t\r\n");
                            const v_arg = std.mem.trim(u8, inner[comma + 1 ..], " \t\r\n");
                            const rep = try std.fmt.allocPrint(gpa, sp.fmt, .{ t_arg, v_arg });
                            defer gpa.free(rep);
                            try out.appendSlice(gpa, rep);
                            i = close_p + 1;
                            continue;
                        }
                    }
                }
            }
            try out.append(gpa, cur[i]);
            i += 1;
        }
        gpa.free(cur);
        cur = try out.toOwnedSlice(gpa);
    }
    return cur;
}

fn pruneDeadHelperDecl(gpa: Allocator, src: []const u8, decl_name: []const u8) ![]u8 {
    var cnt: usize = 0;
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, decl_name)) |idx| {
        const prev_ok = (idx == 0 or !isIdentChar(src[idx - 1]));
        const end = idx + decl_name.len;
        const next_ok = (end >= src.len or !isIdentChar(src[end]));
        if (prev_ok and next_ok) cnt += 1;
        pos = end;
    }
    if (cnt != 1) return gpa.dupe(u8, src);

    const hit = std.mem.indexOf(u8, src, decl_name) orelse return gpa.dupe(u8, src);
    var line_start = hit;
    while (line_start > 0 and src[line_start - 1] != '\n') : (line_start -= 1) {}
    const prefix = std.mem.trim(u8, src[line_start..hit], " \t");
    const is_fn = std.mem.endsWith(u8, prefix, "fn");
    const is_const = std.mem.endsWith(u8, prefix, "const");
    if (!is_fn and !is_const) return gpa.dupe(u8, src);

    if (is_const) {
        const nl = std.mem.indexOfScalarPos(u8, src, hit, '\n') orelse src.len;
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        try out.appendSlice(gpa, src[0..line_start]);
        if (nl < src.len) try out.appendSlice(gpa, src[nl + 1 ..]);
        return out.toOwnedSlice(gpa);
    }

    const open_b = std.mem.indexOfScalarPos(u8, src, hit, '{') orelse return gpa.dupe(u8, src);
    var depth: usize = 0;
    var j = open_b;
    while (j < src.len) : (j += 1) {
        if (src[j] == '{') depth += 1 else if (src[j] == '}') {
            depth -= 1;
            if (depth == 0) break;
        }
    }
    if (j >= src.len or src[j] != '}') return gpa.dupe(u8, src);
    var end_cut = j + 1;
    if (end_cut < src.len and src[end_cut] == '\n') end_cut += 1;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, src[0..line_start]);
    try out.appendSlice(gpa, src[end_cut..]);
    return out.toOwnedSlice(gpa);
}

/// Stage 1: Unwrap type-level comptime wrappers (`C2zCStruct`, `C2zCUnion`, `C2zCPtr`, `C2zCPtrConst`,
/// `C2zCPtrLazy`, `C2zCFn`) back into authentic Zig (`extern struct`, `extern union`, `[*c]T`, `?*const fn(...) callconv(.c)`).
pub fn unwrapTypeWrappersAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);

    const s1 = try unwrapStructOrUnion(gpa, cur, "C2zCStruct(", "struct", "extern struct");
    gpa.free(cur);
    cur = s1;

    const s2 = try unwrapStructOrUnion(gpa, cur, "C2zCUnion(", "union", "extern union");
    gpa.free(cur);
    cur = s2;

    const s3 = try unwrapUnaryType(gpa, cur, "C2zCPtrConst(", "[*c]const ");
    gpa.free(cur);
    cur = s3;

    const s4 = try unwrapUnaryType(gpa, cur, "C2zCPtrLazy(", "[*c]");
    gpa.free(cur);
    cur = s4;

    const s5 = try unwrapUnaryType(gpa, cur, "C2zCPtr(", "[*c]");
    gpa.free(cur);
    cur = s5;

    const s6 = try unwrapC2zCFn(gpa, cur);
    gpa.free(cur);
    cur = s6;

    for ([_][]const u8{ "C2zCStruct", "C2zCUnion", "C2zCPtrConst", "C2zCPtrLazy", "C2zCPtr", "C2zCFn", "c2z_ext_layout" }) |h| {
        const pruned = try pruneDeadHelperDecl(gpa, cur, h);
        gpa.free(cur);
        cur = pruned;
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

/// Stage 2: Unwrap `c2zCastPtr` / `c2zCastPtrRawConst` / `c2zCPtrMut` (`bytesToValue(asBytes)`)
/// back into genuine Zig `@ptrCast` / `@alignCast` / `@constCast`.
pub fn unwrapCastPtrAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var cur = try unwrapCastPtrHelpers(gpa, src_z);
    errdefer gpa.free(cur);
    for ([_][]const u8{ "c2zCastPtr", "c2zCastPtrRawConst", "c2zCPtrMut" }) |h| {
        const pruned = try pruneDeadHelperDecl(gpa, cur, h);
        gpa.free(cur);
        cur = pruned;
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

/// Unwrap all comptime-wrapper smell disguises back into authentic, natural Zig.
/// Validates the result parses cleanly as Zig AST; fails closed to original if not.
pub fn unwrapDisguiseMacrosAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);

    const s1 = try unwrapStructOrUnion(gpa, cur, "C2zCStruct(", "struct", "extern struct");
    gpa.free(cur);
    cur = s1;

    const s2 = try unwrapStructOrUnion(gpa, cur, "C2zCUnion(", "union", "extern union");
    gpa.free(cur);
    cur = s2;

    const s3 = try unwrapUnaryType(gpa, cur, "C2zCPtrConst(", "[*c]const ");
    gpa.free(cur);
    cur = s3;

    const s4 = try unwrapUnaryType(gpa, cur, "C2zCPtrLazy(", "[*c]");
    gpa.free(cur);
    cur = s4;

    const s5 = try unwrapUnaryType(gpa, cur, "C2zCPtr(", "[*c]");
    gpa.free(cur);
    cur = s5;

    const s6 = try unwrapC2zCFn(gpa, cur);
    gpa.free(cur);
    cur = s6;

    const s7 = try unwrapCastPtrHelpers(gpa, cur);
    gpa.free(cur);
    cur = s7;

    const dead_helpers = [_][]const u8{
        "C2zCStruct",
        "C2zCUnion",
        "C2zCPtrConst",
        "C2zCPtrLazy",
        "C2zCPtr",
        "C2zCFn",
        "c2zCastPtr",
        "c2zCastPtrRawConst",
        "c2zCPtrMut",
        "c2z_ext_layout",
    };
    for (dead_helpers) |h| {
        const pruned = try pruneDeadHelperDecl(gpa, cur, h);
        gpa.free(cur);
        cur = pruned;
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

fn isCSystemOrTagTypeCandidate(name: []const u8, rhs: []const u8) bool {
    if (std.mem.startsWith(u8, name, "struct_") or
        std.mem.startsWith(u8, name, "union_") or
        std.mem.startsWith(u8, name, "enum_") or
        std.mem.startsWith(u8, name, "__"))
    {
        return true;
    }
    if (std.mem.indexOf(u8, rhs, "__darwin_") != null or
        std.mem.indexOf(u8, rhs, "struct_") != null or
        std.mem.indexOf(u8, rhs, "union_") != null or
        std.mem.indexOf(u8, rhs, "enum_") != null or
        std.mem.startsWith(u8, rhs, "__uint") or
        std.mem.startsWith(u8, rhs, "__int"))
    {
        return true;
    }
    return false;
}

/// Fixed-point AST GC for unreferenced C system-header `struct_*`, `union_*`, `enum_*`, `__*`,
/// and OS typedef declarations (such as Darwin `<sys/signal.h>` / `<sys/resource.h>` or glibc `<stdlib.h>`
/// types pulled in transitively by `#include <stdlib.h>`). Never removes exported functions,
/// mutable globals, or user types without C-tag/system provenance.
pub fn pruneUnreferencedCSystemTypeDeclsAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var cur: [:0]u8 = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);

    var round: usize = 0;
    while (round < 8) : (round += 1) {
        var tree = try Ast.parse(gpa, cur, .{ .mode = .zig });
        defer tree.deinit(gpa);
        if (tree.errors.len != 0) break;

        var tok_counts: std.StringHashMapUnmanaged(usize) = .empty;
        defer tok_counts.deinit(gpa);
        const tags = tree.tokens.items(.tag);
        for (0..tree.tokens.len) |ti| {
            if (tags[ti] == .identifier) {
                const sl = tree.tokenSlice(@intCast(ti));
                const gop = try tok_counts.getOrPut(gpa, sl);
                if (gop.found_existing) gop.value_ptr.* += 1 else gop.value_ptr.* = 1;
            }
        }

        const Span = struct { start: usize, end: usize };
        var drops: std.ArrayListUnmanaged(Span) = .empty;
        defer drops.deinit(gpa);

        for (tree.rootDecls()) |decl| {
            const vd = tree.fullVarDecl(decl) orelse continue;
            if (tree.tokenTag(vd.ast.mut_token) != .keyword_const) continue;
            const name_tok = vd.ast.mut_token + 1;
            if (tree.tokenTag(name_tok) != .identifier) continue;
            const name = tree.tokenSlice(name_tok);
            const init_n = vd.ast.init_node.unwrap() orelse continue;

            const ds = tree.tokenStart(tree.firstToken(decl));
            const lt = tree.lastToken(decl);
            var de = tree.tokenStart(lt) + tree.tokenSlice(lt).len;
            while (de < cur.len and (cur[de] == ' ' or cur[de] == '\t' or cur[de] == ';')) : (de += 1) {}
            if (de < cur.len and cur[de] == '\r') de += 1;
            if (de < cur.len and cur[de] == '\n') de += 1;

            const rhs_s = tree.tokenStart(tree.firstToken(init_n));
            const rhs_lt = tree.lastToken(init_n);
            const rhs_e = tree.tokenStart(rhs_lt) + tree.tokenSlice(rhs_lt).len;
            const rhs = std.mem.trim(u8, cur[rhs_s..rhs_e], " \t\r\n");
            if (!isCSystemOrTagTypeCandidate(name, rhs)) continue;

            const total_c = tok_counts.get(name) orelse 0;
            var self_c: usize = 0;
            var tk = tree.firstToken(decl);
            while (tk <= lt) : (tk += 1) {
                if (tags[tk] == .identifier and std.mem.eql(u8, tree.tokenSlice(tk), name)) {
                    self_c += 1;
                }
            }
            if (total_c <= self_c) {
                try drops.append(gpa, .{ .start = ds, .end = de });
            }
        }

        if (drops.items.len == 0) break;

        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        var cursor: usize = 0;
        for (drops.items) |sp| {
            if (sp.start >= cursor) {
                try out.appendSlice(gpa, cur[cursor..sp.start]);
                cursor = sp.end;
            }
        }
        try out.appendSlice(gpa, cur[cursor..]);
        const next_s = try out.toOwnedSlice(gpa);
        defer gpa.free(next_s);
        const cand = try gpa.dupeSentinel(u8, next_s, 0);
        var chk = try Ast.parse(gpa, cand, .{ .mode = .zig });
        defer chk.deinit(gpa);
        if (chk.errors.len != 0) {
            gpa.free(cand);
            break;
        }
        gpa.free(cur);
        cur = cand;
    }

    return cur;
}

fn replaceIdentWithUnwrapAfterPos(gpa: Allocator, body: []const u8, split_off: usize, ident: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, body[0..split_off]);
    const tail = body[split_off..];
    var i: usize = 0;
    while (i < tail.len) {
        if (std.mem.startsWith(u8, tail[i..], ident) and
            (i == 0 or !isIdentChar(tail[i - 1])) and
            (i == 0 or tail[i - 1] != '.') and
            (i + ident.len >= tail.len or !isIdentChar(tail[i + ident.len])))
        {
            const after = i + ident.len;
            if (after + 2 <= tail.len and std.mem.eql(u8, tail[after .. after + 2], ".?")) {
                try out.appendSlice(gpa, ident);
                try out.appendSlice(gpa, ".?");
                i = after + 2;
                continue;
            }
            try out.appendSlice(gpa, ident);
            try out.appendSlice(gpa, ".?");
            i = after;
            continue;
        }
        try out.append(gpa, tail[i]);
        i += 1;
    }
    return out.toOwnedSlice(gpa);
}

fn buildManyPtrParamCandidate(gpa: Allocator, src: []const u8) ![:0]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var pos: usize = 0;
    while (pos < src.len) {
        const nl = std.mem.indexOfScalarPos(u8, src, pos, '\n') orelse src.len;
        const line = src[pos..nl];
        const trimmed = std.mem.trimStart(u8, line, " \t");
        const is_fn_hdr = (std.mem.startsWith(u8, trimmed, "pub fn ") or
            std.mem.startsWith(u8, trimmed, "fn ") or
            std.mem.startsWith(u8, trimmed, "pub export fn ") or
            std.mem.startsWith(u8, trimmed, "export fn ")) and
            std.mem.indexOf(u8, line, ": [*c]") != null;
        if (is_fn_hdr) {
            const r1 = try std.mem.replaceOwned(u8, gpa, line, ": [*c]const ", ": [*]const ");
            defer gpa.free(r1);
            const r2 = try std.mem.replaceOwned(u8, gpa, r1, ": [*c]", ": [*]");
            defer gpa.free(r2);
            try out.appendSlice(gpa, r2);
        } else {
            try out.appendSlice(gpa, line);
        }
        if (nl < src.len) try out.append(gpa, '\n');
        pos = if (nl < src.len) nl + 1 else src.len;
    }
    const owned = try out.toOwnedSlice(gpa);
    defer gpa.free(owned);
    return gpa.dupeSentinel(u8, owned, 0);
}

fn buildNullGuardedHeapPtrCandidate(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, "fn c2zCPtrMutRaw(") == null) {
        return gpa.dupeSentinel(u8, src_z, 0);
    }

    const old_h1 = "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) [*c]T {\n    return @as([*c]T, @ptrCast(@alignCast(p)));\n}";
    const old_h2 = "inline fn c2zCPtrMutRaw(comptime T: type, p: anytype) [*c]T {\n    return @ptrCast(p);\n}";
    const new_h = "inline fn c2zCPtrMutRaw(comptime T: type, p: ?*anyopaque) ?[*]T {\n    return if (p) |nn| @ptrCast(@alignCast(nn)) else null;\n}";

    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);
    if (std.mem.indexOf(u8, cur, old_h1) != null) {
        const n = try std.mem.replaceOwned(u8, gpa, cur, old_h1, new_h);
        gpa.free(cur);
        cur = n;
    } else if (std.mem.indexOf(u8, cur, old_h2) != null) {
        const n = try std.mem.replaceOwned(u8, gpa, cur, old_h2, new_h);
        gpa.free(cur);
        cur = n;
    } else {
        gpa.free(cur);
        return gpa.dupeSentinel(u8, src_z, 0);
    }

    const cur_z = try gpa.dupeSentinel(u8, cur, 0);
    gpa.free(cur);

    var tree = try Ast.parse(gpa, cur_z, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) return cur_z;

    var rebuilt: std.ArrayListUnmanaged(u8) = .empty;
    errdefer rebuilt.deinit(gpa);
    var cursor: usize = 0;

    for (tree.rootDecls()) |decl| {
        if (tree.nodeTag(decl) != .fn_decl) continue;
        const body_node = tree.nodeData(decl).node_and_node[1];
        const bs = tree.tokenStart(tree.firstToken(body_node));
        const lt = tree.lastToken(body_node);
        const be = tree.tokenStart(lt) + tree.tokenSlice(lt).len;
        const body = cur_z[bs..be];
        if (std.mem.indexOf(u8, body, "c2zCPtrMutRaw(") == null) continue;

        var vars: std.ArrayListUnmanaged([]const u8) = .empty;
        defer vars.deinit(gpa);
        var lpos: usize = 0;
        while (lpos < body.len) {
            const nl = std.mem.indexOfScalarPos(u8, body, lpos, '\n') orelse body.len;
            const ln = std.mem.trim(u8, body[lpos..nl], " \t\r");
            if (std.mem.startsWith(u8, ln, "const ") and std.mem.indexOf(u8, ln, "= c2zCPtrMutRaw(") != null) {
                const rest = std.mem.trimStart(u8, ln[6..], " \t");
                var end_nm: usize = 0;
                while (end_nm < rest.len and isIdentChar(rest[end_nm])) : (end_nm += 1) {}
                if (end_nm > 0) try vars.append(gpa, rest[0..end_nm]);
            }
            lpos = if (nl < body.len) nl + 1 else body.len;
        }
        if (vars.items.len == 0) continue;

        var guard_end: ?usize = null;
        if (std.mem.indexOf(u8, body, "if (")) |if_idx| {
            if (findMatchingParen(body, if_idx + 3)) |if_close| {
                const cond = body[if_idx + 4 .. if_close];
                if (std.mem.indexOf(u8, cond, "null") != null) {
                    if (std.mem.indexOfScalarPos(u8, body, if_close, '{')) |b_open| {
                        if (findMatchingBrace(body, b_open)) |b_close| {
                            if (std.mem.indexOf(u8, body[b_open..b_close], "return ") != null) {
                                guard_end = b_close + 1;
                            }
                        }
                    }
                }
            }
        }
        const split_off = guard_end orelse continue;

        var new_body = try gpa.dupe(u8, body);
        errdefer gpa.free(new_body);
        for (vars.items) |vnm| {
            const next_b = try replaceIdentWithUnwrapAfterPos(gpa, new_body, split_off, vnm);
            gpa.free(new_body);
            new_body = next_b;
        }

        try rebuilt.appendSlice(gpa, cur_z[cursor..bs]);
        try rebuilt.appendSlice(gpa, new_body);
        gpa.free(new_body);
        cursor = be;
    }

    if (cursor == 0) return cur_z;
    try rebuilt.appendSlice(gpa, cur_z[cursor..]);
    gpa.free(cur_z);
    const out_s = try rebuilt.toOwnedSlice(gpa);
    defer gpa.free(out_s);
    const cand = try gpa.dupeSentinel(u8, out_s, 0);
    var chk = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer chk.deinit(gpa);
    if (chk.errors.len != 0) {
        gpa.free(cand);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

pub const SemaVerifyFn = *const fn (gpa: Allocator, io: std.Io, ctx: ?*anyopaque, cand: [:0]const u8) anyerror!bool;

/// Sema-gated Stage-2 promotion of remaining `[*c]T` parameters and null-guarded `c2zCPtrMutRaw`
/// heap locals into genuine, idiomatic Zig `[*]T` / `[*]const T` / `?[*]T` pointers.
/// Every step fails closed via `verify_fn` (`zig build-obj -fno-emit-bin`) if Sema rejects it.
pub fn promoteNaturalManyPointersSema(
    gpa: Allocator,
    io: std.Io,
    src_z: [:0]const u8,
    ctx: ?*anyopaque,
    verify_fn: SemaVerifyFn,
) ![:0]u8 {
    var cur = try gpa.dupeSentinel(u8, src_z, 0);
    errdefer gpa.free(cur);
    if (std.mem.indexOf(u8, cur, "[*c]") == null) return cur;

    {
        const cand1 = try buildManyPtrParamCandidate(gpa, cur);
        if (!std.mem.eql(u8, cand1, cur) and (try verify_fn(gpa, io, ctx, cand1))) {
            gpa.free(cur);
            cur = cand1;
        } else {
            gpa.free(cand1);
        }
    }

    if (std.mem.indexOf(u8, cur, "fn c2zCPtrMutRaw(") != null) {
        const cand2 = try buildNullGuardedHeapPtrCandidate(gpa, cur);
        if (!std.mem.eql(u8, cand2, cur) and (try verify_fn(gpa, io, ctx, cand2))) {
            gpa.free(cur);
            cur = cand2;
        } else {
            gpa.free(cand2);
        }
    }

    return cur;
}

test "p61_natural_zig: unwraps C2zCStruct, C2zCUnion, C2zCPtr, C2zCFn, and bytesToValue ptr casts to natural Zig" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;
        \\pub fn C2zCStruct(comptime Spec: type) type { return Spec; }
        \\pub fn C2zCUnion(comptime Spec: type) type { return Spec; }
        \\pub fn C2zCPtr(comptime T: type) type { return [*c]T; }
        \\pub fn C2zCPtrConst(comptime T: type) type { return [*c]const T; }
        \\pub fn C2zCFn(comptime Params: []const type, comptime R: type) type { return ?*anyopaque; }
        \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {
        \\    return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&p));
        \\}
        \\pub const Node = C2zCStruct(struct {
        \\    next: C2zCPtr(Node) = null,
        \\    name: C2zCPtrConst(u8) = null,
        \\    cb: C2zCFn(&.{ C2zCPtr(Node), i32 }, void) = null,
        \\});
        \\pub const Val = C2zCUnion(union { i: i64, p: ?*anyopaque });
        \\pub fn castIt(p: ?*anyopaque) C2zCPtr(Node) {
        \\    return c2zCastPtr(C2zCPtr(Node), p);
        \\}
    ;
    const before = auditWrapperDisguises(sample);
    try std.testing.expect(before.total() > 0);
    const out = try unwrapDisguiseMacrosAst(gpa, sample);
    defer gpa.free(out);
    const after = auditWrapperDisguises(out);
    try std.testing.expectEqual(@as(usize, 0), after.total());
    try std.testing.expect(std.mem.indexOf(u8, out, "pub const Node = extern struct {") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "next: [*c]Node = null,") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "name: [*c]const u8 = null,") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "cb: ?*const fn ([*c]Node, i32) callconv(.c) void = null,") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "pub const Val = extern union {") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "@as([*c]Node, @ptrCast(@alignCast(p)))") != null);
}

test "p61_natural_zig: pruneUnreferencedCSystemTypeDeclsAst GCs transitive Darwin/glibc stdlib.h tag structs" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub const __darwin_pid_t = i32;
        \\pub const pid_t = __darwin_pid_t;
        \\pub const union_sigval = extern union { sival_int: i32 };
        \\pub const struct___siginfo = extern struct { si_pid: pid_t = 0, si_value: union_sigval };
        \\pub const KeepUserConfig = struct { limit: usize = 64 };
        \\pub fn useConfig(cfg: KeepUserConfig) usize { return cfg.limit; }
    ;
    const out = try pruneUnreferencedCSystemTypeDeclsAst(gpa, sample);
    defer gpa.free(out);
    try std.testing.expect(std.mem.indexOf(u8, out, "struct___siginfo") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "union_sigval") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "__darwin_pid_t") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "KeepUserConfig") != null);
}
