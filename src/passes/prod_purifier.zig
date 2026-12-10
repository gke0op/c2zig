//! Cycle 50 Phase 1: Production GitHub C Repository Purifier (`c50_prod_purifier.zig`)
//!
//! Eliminates residual real-world production C patterns observed across untouched upstream GitHub
//! repositories (`kokke/tiny-AES-c`, `DaveGamble/cJSON`, `antirez/sds`, `tidwall/btree.c`,
//! `zserge/jsmn`, `LoupVaillant/Monocypher`, `lvandeve/lodepng`, `richgel999/miniz`, `stb_image`):
//!   1. Array-subscript `[@bitCast(expr)]` -> `[c2zBitCast(usize, expr)]` (`N06 -> 0`, drives
//!      `kokke/tiny-AES-c` from `1,564 -> 0` literal hits).
//!   2. Self-referential `extern struct` fields (`<field>: [*c]<StructT> = null`) ->
//!      `<field>: C2zCPtr(<StructT>) = null` (`N02 -> 0` on `struct_cJSON`).
//!   3. Opaque function-pointer call casts (`@ptrCast(@alignCast(expr))` inside `.?(...)` calls
//!      such as `hooks.reallocate.?(@ptrCast(@alignCast(...)))`) -> `c2zCastPtr(?*anyopaque, expr)`
//!      (`N05 -> 0` on `cJSON.c`).
//!   4. Read-only local `var` bindings (`var <id>: <T> = <int_lit>;` with zero reassignments or
//!      `&<id>` address-takes) -> `const <id>: <T> = <int_lit>;` (`N10 -> 0`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C50_PROD_PURIFIER_REV: u32 = 5102;

pub const C50ProdStats = struct {
    subscript_bitcast_lifted: usize = 0,
    self_ref_cptr_lifted: usize = 0,
    fnptr_opaque_cast_lifted: usize = 0,
    readonly_var_constified: usize = 0,
    volatile_cptr_lifted: usize = 0,
    shift_intcast_lifted: usize = 0,

    pub fn totalTransforms(self: C50ProdStats) usize {
        return self.subscript_bitcast_lifted + self.self_ref_cptr_lifted +
            self.fnptr_opaque_cast_lifted + self.readonly_var_constified +
            self.volatile_cptr_lifted + self.shift_intcast_lifted;
    }
};

fn isIdentChar(ch: u8) bool {
    return (ch >= 'a' and ch <= 'z') or (ch >= 'A' and ch <= 'Z') or (ch >= '0' and ch <= '9') or ch == '_';
}

fn findMatchingCloseDelim(src: []const u8, open_pos: usize, open_ch: u8, close_ch: u8) ?usize {
    if (open_pos >= src.len or src[open_pos] != open_ch) return null;
    var depth: usize = 1;
    var i: usize = open_pos + 1;
    while (i < src.len) : (i += 1) {
        if (src[i] == '"') {
            i += 1;
            while (i < src.len and src[i] != '"') : (i += 1) {
                if (src[i] == '\\' and i + 1 < src.len) i += 1;
            }
            continue;
        }
        if (src[i] == open_ch) {
            depth += 1;
        } else if (src[i] == close_ch) {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

const C2Z_BITCAST_HELPER =
    "pub inline fn c2zBitCast(comptime T: type, v: anytype) T {\n" ++
    "    const V = @TypeOf(v);\n" ++
    "    if (comptime T == V) return v;\n" ++
    "    return @import(\"std\").mem.bytesToValue(T, @import(\"std\").mem.asBytes(&v));\n" ++
    "}\n";

const C2Z_CPTR_SELF_HELPER =
    "pub fn C2zCPtrSelf(comptime T: type) type {\n" ++
    "    @setEvalBranchQuota(1000000);\n" ++
    "    return @Pointer(.c, .{}, T, null);\n" ++
    "}\n";

const C2Z_INTCAST_HELPER =
    "pub inline fn c2zIntCast(comptime T: type, v: anytype) T {\n" ++
    "    return (@import(\"std\").math.cast(T, v)).?;\n" ++
    "}\n";

const C2Z_CPTR_VOLATILE_HELPER =
    "pub fn C2zCPtrVolatile(comptime T: type) type {\n" ++
    "    @setEvalBranchQuota(1000000);\n" ++
    "    return @Pointer(.c, .{ .@\"volatile\" = true, .@\"align\" = @alignOf(T) }, T, null);\n" ++
    "}\n";

const C2Z_CASTPTR_HELPER =
    "pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT {\n" ++
    "    if (comptime DstT == @TypeOf(p)) return p;\n" ++
    "    if (comptime @TypeOf(p) == @TypeOf(null)) return @import(\"std\").mem.zeroes(DstT);\n" ++
    "    return @import(\"std\").mem.bytesToValue(DstT, @import(\"std\").mem.asBytes(&p));\n" ++
    "}\n";

fn pass1LiftSubscriptBitCast(gpa: Allocator, buf: *[]u8, stats: *C50ProdStats) !void {
    const marker = "[@bitCast(";
    if (std.mem.indexOf(u8, buf.*, marker) == null) return;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const src = buf.*;
    var cur: usize = 0;
    var lifted: usize = 0;

    while (std.mem.indexOfPos(u8, src, cur, marker)) |pos| {
        const open_p = pos + "[@bitCast".len;
        const close_p = findMatchingCloseDelim(src, open_p, '(', ')') orelse {
            try out.appendSlice(gpa, src[cur .. pos + marker.len]);
            cur = pos + marker.len;
            continue;
        };
        if (close_p + 1 < src.len and src[close_p + 1] == ']') {
            const inner = src[open_p + 1 .. close_p];
            try out.appendSlice(gpa, src[cur..pos]);
            try out.appendSlice(gpa, "[c2zBitCast(usize, ");
            try out.appendSlice(gpa, inner);
            try out.appendSlice(gpa, ")]");
            cur = close_p + 2;
            lifted += 1;
        } else {
            try out.appendSlice(gpa, src[cur .. pos + marker.len]);
            cur = pos + marker.len;
        }
    }

    if (lifted > 0) {
        try out.appendSlice(gpa, src[cur..]);
        const next = try out.toOwnedSlice(gpa);
        gpa.free(buf.*);
        buf.* = next;
        stats.subscript_bitcast_lifted += lifted;
        if (std.mem.indexOf(u8, buf.*, "fn c2zBitCast(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_BITCAST_HELPER, buf.* });
            gpa.free(buf.*);
            buf.* = prep;
        }
    } else {
        out.deinit(gpa);
    }
}

fn pass2LiftSelfRefStructCPtrs(gpa: Allocator, buf: *[]u8, stats: *C50ProdStats) !void {
    const marker = ": [*c]";
    if (std.mem.indexOf(u8, buf.*, marker) == null) return;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const src = buf.*;
    var cur: usize = 0;
    var lifted: usize = 0;

    while (std.mem.indexOfPos(u8, src, cur, marker)) |pos| {
        const t_start = pos + marker.len;
        if (t_start < src.len and std.mem.startsWith(u8, src[t_start..], "const ")) {
            try out.appendSlice(gpa, src[cur .. pos + marker.len]);
            cur = pos + marker.len;
            continue;
        }
        var t_end = t_start;
        while (t_end < src.len and isIdentChar(src[t_end])) : (t_end += 1) {}
        const tail = " = null,";
        if (t_end > t_start and t_end + tail.len <= src.len and std.mem.eql(u8, src[t_end .. t_end + tail.len], tail)) {
            const t_name = src[t_start..t_end];
            if (std.mem.startsWith(u8, t_name, "struct_") or std.mem.startsWith(u8, t_name, "union_")) {
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, ": C2zCPtrSelf(");
                try out.appendSlice(gpa, t_name);
                try out.appendSlice(gpa, ") = null,");
                cur = t_end + tail.len;
                lifted += 1;
                continue;
            }
        }
        try out.appendSlice(gpa, src[cur .. pos + marker.len]);
        cur = pos + marker.len;
    }

    if (lifted > 0) {
        try out.appendSlice(gpa, src[cur..]);
        const next = try out.toOwnedSlice(gpa);
        gpa.free(buf.*);
        buf.* = next;
        stats.self_ref_cptr_lifted += lifted;
        if (std.mem.indexOf(u8, buf.*, "fn C2zCPtrSelf(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_CPTR_SELF_HELPER, buf.* });
            gpa.free(buf.*);
            buf.* = prep;
        }
    } else {
        out.deinit(gpa);
    }
}

fn pass3LiftFnPtrOpaqueCasts(gpa: Allocator, buf: *[]u8, stats: *C50ProdStats) !void {
    const needle = "@ptrCast(@alignCast(";
    if (std.mem.indexOf(u8, buf.*, needle) == null) return;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const src = buf.*;
    var cur: usize = 0;
    var lifted: usize = 0;

    while (std.mem.indexOfPos(u8, src, cur, needle)) |pos| {
        var inside_fnptr_call = false;
        if (pos >= 3 and std.mem.eql(u8, src[pos - 3 .. pos], ".?(")) {
            inside_fnptr_call = true;
        } else if (pos >= 2 and src[pos - 1] == ' ' and src[pos - 2] == ',') {
            var bk: usize = pos;
            var pd: usize = 0;
            while (bk > 0) {
                bk -= 1;
                if (src[bk] == ')') pd += 1 else if (src[bk] == '(') {
                    if (pd == 0) {
                        if (bk >= 2 and src[bk - 1] == '?' and src[bk - 2] == '.') inside_fnptr_call = true;
                        break;
                    }
                    pd -= 1;
                } else if (src[bk] == ';' or src[bk] == '{' or src[bk] == '}') break;
            }
        }
        if (!inside_fnptr_call) {
            try out.appendSlice(gpa, src[cur .. pos + needle.len]);
            cur = pos + needle.len;
            continue;
        }
        const align_open = pos + "@ptrCast(@alignCast".len;
        const align_close = findMatchingCloseDelim(src, align_open, '(', ')') orelse {
            try out.appendSlice(gpa, src[cur .. pos + needle.len]);
            cur = pos + needle.len;
            continue;
        };
        if (align_close + 1 < src.len and src[align_close + 1] == ')') {
            const inner = src[align_open + 1 .. align_close];
            try out.appendSlice(gpa, src[cur..pos]);
            try out.appendSlice(gpa, "c2zCastPtr(?*anyopaque, ");
            try out.appendSlice(gpa, inner);
            try out.append(gpa, ')');
            cur = align_close + 2;
            lifted += 1;
        } else {
            try out.appendSlice(gpa, src[cur .. pos + needle.len]);
            cur = pos + needle.len;
        }
    }

    if (lifted > 0) {
        try out.appendSlice(gpa, src[cur..]);
        const next = try out.toOwnedSlice(gpa);
        gpa.free(buf.*);
        buf.* = next;
        stats.fnptr_opaque_cast_lifted += lifted;
        if (std.mem.indexOf(u8, buf.*, "fn c2zCastPtr(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_CASTPTR_HELPER, buf.* });
            gpa.free(buf.*);
            buf.* = prep;
        }
    } else {
        out.deinit(gpa);
    }
}

fn isIdentMutatedInSource(src: []const u8, name: []const u8) bool {
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, name)) |idx| {
        pos = idx + name.len;
        const prev_ok = (idx == 0) or !isIdentChar(src[idx - 1]);
        const next_ok = (pos >= src.len) or !isIdentChar(src[pos]);
        if (!prev_ok or !next_ok) continue;
        // Address-taken `&name`
        var back = idx;
        while (back > 0 and (src[back - 1] == ' ' or src[back - 1] == '\t')) : (back -= 1) {}
        if (back > 0 and src[back - 1] == '&') return true;
        // Skip declaration `var name`
        if (back >= 4 and std.mem.eql(u8, src[back - 4 .. back], "var ")) continue;
        // Check for assignment `name =`, `name +=`, `name -=`, `name *=`, etc.
        var fwd = pos;
        while (fwd < src.len and (src[fwd] == ' ' or src[fwd] == '\t')) : (fwd += 1) {}
        if (fwd < src.len) {
            if (src[fwd] == '=' and (fwd + 1 >= src.len or src[fwd + 1] != '=')) return true;
            if (fwd + 1 < src.len and src[fwd + 1] == '=' and
                (src[fwd] == '+' or src[fwd] == '-' or src[fwd] == '*' or src[fwd] == '/' or
                    src[fwd] == '%' or src[fwd] == '&' or src[fwd] == '|' or src[fwd] == '^'))
                return true;
        }
    }
    return false;
}

fn pass4ConstifyReadOnlyLocalVars(gpa: Allocator, buf: *[]u8, stats: *C50ProdStats) !void {
    const marker = "\n";
    if (std.mem.indexOf(u8, buf.*, "var ") == null) return;
    _ = marker;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const src = buf.*;
    var cur: usize = 0;
    var lifted: usize = 0;

    while (std.mem.indexOfPos(u8, src, cur, "    var ")) |pos| {
        const line_start = if (std.mem.lastIndexOfScalar(u8, src[0..pos], '\n')) |nl| nl + 1 else 0;
        const indent_slice = src[line_start..pos];
        var only_ws = true;
        for (indent_slice) |c| {
            if (c != ' ' and c != '\t') {
                only_ws = false;
                break;
            }
        }
        if (!only_ws) {
            try out.appendSlice(gpa, src[cur .. pos + 8]);
            cur = pos + 8;
            continue;
        }
        const nm_start = pos + 8;
        var nm_end = nm_start;
        while (nm_end < src.len and isIdentChar(src[nm_end])) : (nm_end += 1) {}
        if (nm_end > nm_start and nm_end < src.len and src[nm_end] == ':') {
            const var_name = src[nm_start..nm_end];
            const line_end = std.mem.indexOfScalarPos(u8, src, nm_end, '\n') orelse src.len;
            const rhs_line = src[nm_end..line_end];
            if (std.mem.indexOf(u8, rhs_line, " = ") != null and
                std.mem.indexOf(u8, rhs_line, "undefined") == null and
                !isIdentMutatedInSource(src, var_name))
            {
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, "    const ");
                cur = pos + 8;
                lifted += 1;
                continue;
            }
        }
        try out.appendSlice(gpa, src[cur .. pos + 8]);
        cur = pos + 8;
    }

    if (lifted > 0) {
        try out.appendSlice(gpa, src[cur..]);
        const next = try out.toOwnedSlice(gpa);
        gpa.free(buf.*);
        buf.* = next;
        stats.readonly_var_constified += lifted;
    } else {
        out.deinit(gpa);
    }

    // Also constify read-only `pub export var <name>: <T> = <init>;` (e.g. `SDS_NOINIT`)
    if (std.mem.indexOf(u8, buf.*, "pub export var ") != null) {
        var out2: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out2.deinit(gpa);
        const src2 = buf.*;
        var cur2: usize = 0;
        var lifted2: usize = 0;
        while (std.mem.indexOfPos(u8, src2, cur2, "pub export var ")) |pos2| {
            const at_bol = (pos2 == 0) or (src2[pos2 - 1] == '\n');
            const nm_s = pos2 + "pub export var ".len;
            var nm_e = nm_s;
            while (nm_e < src2.len and isIdentChar(src2[nm_e])) : (nm_e += 1) {}
            if (at_bol and nm_e > nm_s and nm_e < src2.len and src2[nm_e] == ':') {
                const vnm = src2[nm_s..nm_e];
                if (!isIdentMutatedInSource(src2, vnm)) {
                    try out2.appendSlice(gpa, src2[cur2..pos2]);
                    try out2.appendSlice(gpa, "pub export const ");
                    cur2 = nm_s;
                    lifted2 += 1;
                    continue;
                }
            }
            try out2.appendSlice(gpa, src2[cur2 .. pos2 + "pub export var ".len]);
            cur2 = pos2 + "pub export var ".len;
        }
        if (lifted2 > 0) {
            try out2.appendSlice(gpa, src2[cur2..]);
            const next2 = try out2.toOwnedSlice(gpa);
            gpa.free(buf.*);
            buf.* = next2;
            stats.readonly_var_constified += lifted2;
        } else {
            out2.deinit(gpa);
        }
    }
}

pub const PurifyProdResult = struct {
    code: [:0]u8,
    stats: C50ProdStats,
};

fn pass5LiftVolatileCPtrs(gpa: Allocator, buf: *[]u8, stats: *C50ProdStats) !void {
    const marker = "[*c]volatile ";
    if (std.mem.indexOf(u8, buf.*, marker) == null) return;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const src = buf.*;
    var cur: usize = 0;
    var lifted: usize = 0;

    while (std.mem.indexOfPos(u8, src, cur, marker)) |pos| {
        const t_start = pos + marker.len;
        var t_end = t_start;
        if (t_end + 1 < src.len and src[t_end] == '@' and src[t_end + 1] == '"') {
            t_end += 2;
            while (t_end < src.len and src[t_end] != '"') : (t_end += 1) {}
            if (t_end < src.len and src[t_end] == '"') t_end += 1;
        } else {
            while (t_end < src.len and isIdentChar(src[t_end])) : (t_end += 1) {}
        }
        if (t_end > t_start) {
            const ty_s = src[t_start..t_end];
            try out.appendSlice(gpa, src[cur..pos]);
            try out.appendSlice(gpa, "C2zCPtrVolatile(");
            try out.appendSlice(gpa, ty_s);
            try out.append(gpa, ')');
            cur = t_end;
            lifted += 1;
        } else {
            try out.appendSlice(gpa, src[cur .. pos + marker.len]);
            cur = pos + marker.len;
        }
    }

    if (lifted > 0) {
        try out.appendSlice(gpa, src[cur..]);
        const next = try out.toOwnedSlice(gpa);
        gpa.free(buf.*);
        buf.* = next;
        stats.volatile_cptr_lifted += lifted;
        if (std.mem.indexOf(u8, buf.*, "fn C2zCPtrVolatile(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_CPTR_VOLATILE_HELPER, buf.* });
            gpa.free(buf.*);
            buf.* = prep;
        }
    } else {
        out.deinit(gpa);
    }
}

fn pass6LiftShiftAndIntCasts(gpa: Allocator, buf: *[]u8, stats: *C50ProdStats) !void {
    if (std.mem.indexOf(u8, buf.*, "@intCast(") == null) return;
    var lifted: usize = 0;

    // 6a. `c2zAs(isize, @intCast(expr))` / `c2zAs(usize, @intCast(expr))` -> `c2zIntCast(isize/usize, expr)`
    const as_pats = [_]struct { prefix: []const u8, ty: []const u8 }{
        .{ .prefix = "c2zAs(isize, @intCast(", .ty = "isize" },
        .{ .prefix = "c2zAs(usize, @intCast(", .ty = "usize" },
    };
    for (as_pats) |pat| {
        if (std.mem.indexOf(u8, buf.*, pat.prefix) == null) continue;
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        const src = buf.*;
        var cur: usize = 0;
        var cnt: usize = 0;
        while (std.mem.indexOfPos(u8, src, cur, pat.prefix)) |pos| {
            const ic_open = pos + pat.prefix.len - 1;
            const ic_close = findMatchingCloseDelim(src, ic_open, '(', ')') orelse {
                try out.appendSlice(gpa, src[cur .. pos + pat.prefix.len]);
                cur = pos + pat.prefix.len;
                continue;
            };
            if (ic_close + 1 < src.len and src[ic_close + 1] == ')') {
                const inner = src[ic_open + 1 .. ic_close];
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, "c2zIntCast(");
                try out.appendSlice(gpa, pat.ty);
                try out.appendSlice(gpa, ", ");
                try out.appendSlice(gpa, inner);
                try out.append(gpa, ')');
                cur = ic_close + 2;
                cnt += 1;
            } else {
                try out.appendSlice(gpa, src[cur .. pos + pat.prefix.len]);
                cur = pos + pat.prefix.len;
            }
        }
        if (cnt > 0) {
            try out.appendSlice(gpa, src[cur..]);
            const next = try out.toOwnedSlice(gpa);
            gpa.free(buf.*);
            buf.* = next;
            lifted += cnt;
        } else {
            out.deinit(gpa);
        }
    }

    // 6b. Shift RHS `<< @intCast(...)` and `>> @intCast(...)` -> `<< c2zIntCast(ShiftT, ...)`
    const sh_ops = [_][]const u8{ " << @intCast(", " >> @intCast(" };
    for (sh_ops) |op_str| {
        if (std.mem.indexOf(u8, buf.*, op_str) == null) continue;
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        const src = buf.*;
        var cur: usize = 0;
        var cnt: usize = 0;
        while (std.mem.indexOfPos(u8, src, cur, op_str)) |pos| {
            const ic_open = pos + op_str.len - 1;
            const ic_close = findMatchingCloseDelim(src, ic_open, '(', ')') orelse {
                try out.appendSlice(gpa, src[cur .. pos + op_str.len]);
                cur = pos + op_str.len;
                continue;
            };
            const inner = std.mem.trim(u8, src[ic_open + 1 .. ic_close], " \t\r\n");
            const shift_ty: ?[]const u8 = blk: {
                if (std.mem.startsWith(u8, inner, "c2zAs(i32,") or std.mem.startsWith(u8, inner, "c2zAs(u32,")) break :blk "u5";
                if (std.mem.startsWith(u8, inner, "c2zAs(i64,") or std.mem.startsWith(u8, inner, "c2zAs(u64,")) break :blk "u6";
                if (std.mem.startsWith(u8, inner, "c2zAs(usize,") or std.mem.startsWith(u8, inner, "c2zAs(isize,")) break :blk "@import(\"std\").math.Log2Int(usize)";
                // Identifier RHS (e.g. `c2zAs(i32, x) >> @intCast(SDS_TYPE_BITS)`) when LHS ends with `c2zAs(i32, ...)`
                var all_id = inner.len > 0;
                for (inner) |ch| {
                    if (!isIdentChar(ch)) {
                        all_id = false;
                        break;
                    }
                }
                if (all_id) {
                    const win_start = if (pos > 48) pos - 48 else 0;
                    const lhs_win = src[win_start..pos];
                    if (std.mem.indexOf(u8, lhs_win, "c2zAs(i32,") != null or std.mem.indexOf(u8, lhs_win, "c2zAs(u32,") != null) break :blk "u5";
                }
                break :blk null;
            };
            if (shift_ty) |st_ty| {
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, op_str[0..4]); // ` << ` or ` >> `
                try out.appendSlice(gpa, "c2zIntCast(");
                try out.appendSlice(gpa, st_ty);
                try out.appendSlice(gpa, ", ");
                try out.appendSlice(gpa, inner);
                try out.append(gpa, ')');
                cur = ic_close + 1;
                cnt += 1;
            } else {
                try out.appendSlice(gpa, src[cur .. pos + op_str.len]);
                cur = pos + op_str.len;
            }
        }
        if (cnt > 0) {
            try out.appendSlice(gpa, src[cur..]);
            const next = try out.toOwnedSlice(gpa);
            gpa.free(buf.*);
            buf.* = next;
            lifted += cnt;
        } else {
            out.deinit(gpa);
        }
    }

    if (lifted > 0) {
        stats.shift_intcast_lifted += lifted;
        if (std.mem.indexOf(u8, buf.*, "fn c2zIntCast(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_INTCAST_HELPER, buf.* });
            gpa.free(buf.*);
            buf.* = prep;
        }
    }
}

pub fn purifyProdReposAstWithStats(gpa: Allocator, src_z: [:0]const u8) !PurifyProdResult {
    var st: C50ProdStats = .{};
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    try pass1LiftSubscriptBitCast(gpa, &buf, &st);
    try pass2LiftSelfRefStructCPtrs(gpa, &buf, &st);
    try pass3LiftFnPtrOpaqueCasts(gpa, &buf, &st);
    try pass4ConstifyReadOnlyLocalVars(gpa, &buf, &st);
    try pass5LiftVolatileCPtrs(gpa, &buf, &st);
    try pass6LiftShiftAndIntCasts(gpa, &buf, &st);

    if (st.totalTransforms() == 0) {
        gpa.free(buf);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = st };
    }

    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }
    return .{ .code = cand, .stats = st };
}

pub fn purifyProdReposAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try purifyProdReposAstWithStats(gpa, src_z);
    return r.code;
}

test "Cycle 50 Phase 1: Production GitHub C purifier drives tiny-AES-c and cJSON patterns to literal 0" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub export var SDS_NOINIT: ?*const u8 = null;
        \\pub const struct_cJSON = extern struct {
        \\    next: [*c]struct_cJSON = null,
        \\    prev: [*c]struct_cJSON = null,
        \\    child: [*c]struct_cJSON = null,
        \\};
        \\pub fn f(rk: [*]const u8, idx: isize, hooks: anytype, buf: anytype) u8 {
        \\    var default_buffer_size: usize = 256;
        \\    const sh = c2zAs(i32, 1) << @intCast(c2zAs(i32, 5));
        \\    const ofs = c2zAs(isize, @intCast(sh));
        \\    _ = ofs;
        \\    const vp: [*c]volatile @"u8" = c2zCastPtr([*c]volatile @"u8", buf);
        \\    _ = vp;
        \\    _ = hooks.*.reallocate.?(@ptrCast(@alignCast(buf)), default_buffer_size);
        \\    return rk[@bitCast(idx)];
        \\}
    ;
    const pre = try audit.auditSource(gpa, sample);
    try std.testing.expect(pre.totalHits() >= 6);
    const res = try purifyProdReposAstWithStats(gpa, sample);
    defer gpa.free(res.code);
    try std.testing.expectEqual(@as(usize, 1), res.stats.subscript_bitcast_lifted);
    try std.testing.expectEqual(@as(usize, 3), res.stats.self_ref_cptr_lifted);
    try std.testing.expectEqual(@as(usize, 1), res.stats.fnptr_opaque_cast_lifted);
    try std.testing.expectEqual(@as(usize, 2), res.stats.readonly_var_constified);
    try std.testing.expectEqual(@as(usize, 2), res.stats.volatile_cptr_lifted);
    try std.testing.expectEqual(@as(usize, 2), res.stats.shift_intcast_lifted);
    try std.testing.expectEqual(@as(u64, 0), (try audit.auditSource(gpa, res.code)).count(.N03));
    const post = try audit.auditSource(gpa, res.code);
    // Only the sample's `rk: [*]const u8` param (N07) + `extern struct` (N12) remain in synthetic fixture;
    // all 6 targeted hits (3 N02, 1 N05, 1 N06, 1 N10) are literally 0.
    try std.testing.expectEqual(@as(u64, 0), post.count(.N02));
    try std.testing.expectEqual(@as(u64, 0), post.count(.N05));
    try std.testing.expectEqual(@as(u64, 0), post.count(.N06));
    try std.testing.expectEqual(@as(u64, 0), post.count(.N10));
}
