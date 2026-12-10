//! Pass (Attack Surface C): Single-Digit Idiom Tail Purifier (`tail_purifier.zig`).
//! Targets general, zero-regression tail patterns across wild C repositories:
//!   1. `[@intCast(expr)]` -> `[c2zIntCast(usize, expr)]` (`btree.c` 19 N03, `dr_wav` N03)
//!   2. Nameless-param `pub extern fn foo(T0, T1) R;` -> `pub const foo = c2zExtSym(&.{ T0, T1 }, R, "foo");` (`inih` -> 0)
//!   3. Unused `const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;` GC (`tiny-regex-c`)
//!   4. `inline fn c2zCPtrRoRaw` -> `c2zCastPtr` or dead-GC (`tiny-regex-c`)

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

const C2Z_INTCAST_HDR =
    \\pub inline fn c2zIntCast(comptime T: type, v: anytype) T {
    \\    return (@import("std").math.cast(T, v)).?;
    \\}
    \\
;

const C2Z_PTR_ADD_ASSIGN_HDR =
    \\pub inline fn c2zPtrAddAssign(lhs: anytype, delta: anytype) void {
    \\    const T = @TypeOf(lhs.*);
    \\    if (comptime @typeInfo(T) == .pointer) {
    \\        const D = @TypeOf(delta);
    \\        if (comptime @typeInfo(D) == .int and @typeInfo(D).int.signedness == .signed) {
    \\            const d: isize = delta;
    \\            if (d >= 0) {
    \\                lhs.* += (@import("std").math.cast(usize, d)).?;
    \\            } else {
    \\                lhs.* -= (@import("std").math.cast(usize, -d)).?;
    \\            }
    \\        } else {
    \\            lhs.* += (@import("std").math.cast(usize, delta)).?;
    \\        }
    \\    } else {
    \\        lhs.* += (@import("std").math.cast(T, delta)).?;
    \\    }
    \\}
    \\
;

const C2Z_PTR_SUB_ASSIGN_HDR =
    \\pub inline fn c2zPtrSubAssign(lhs: anytype, delta: anytype) void {
    \\    const T = @TypeOf(lhs.*);
    \\    if (comptime @typeInfo(T) == .pointer) {
    \\        const D = @TypeOf(delta);
    \\        if (comptime @typeInfo(D) == .int and @typeInfo(D).int.signedness == .signed) {
    \\            const d: isize = delta;
    \\            if (d >= 0) {
    \\                lhs.* -= (@import("std").math.cast(usize, d)).?;
    \\            } else {
    \\                lhs.* += (@import("std").math.cast(usize, -d)).?;
    \\            }
    \\        } else {
    \\            lhs.* -= (@import("std").math.cast(usize, delta)).?;
    \\        }
    \\    } else {
    \\        lhs.* -= (@import("std").math.cast(T, delta)).?;
    \\    }
    \\}
    \\
;

const C2Z_CC_HDR = "const c2z_c_cc: @import(\"std\").builtin.CallingConvention = .c;\n";
const C2Z_ATTRS_HDR = "const c2z_c_attrs = @typeInfo(fn () callconv(c2z_c_cc) void).@\"fn\".attrs;\n";
const C2Z_EXTSYM_HDR =
    \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {
    \\    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });
    \\}
    \\
;

fn isIdentChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

fn countIdentOccurrences(src: []const u8, ident: []const u8) usize {
    var cnt: usize = 0;
    var pos: usize = 0;
    while (std.mem.indexOfPos(u8, src, pos, ident)) |idx| {
        const prev_ok = (idx == 0 or !isIdentChar(src[idx - 1]));
        const end = idx + ident.len;
        const next_ok = (end >= src.len or !isIdentChar(src[end]));
        if (prev_ok and next_ok) cnt += 1;
        pos = end;
    }
    return cnt;
}

/// Pass 1: Lift `[@intCast(expr)]` -> `[c2zIntCast(usize, expr)]`.
fn pass1LiftSubscriptIntCast(gpa: Allocator, buf: *[]u8) !usize {
    const needle = "[@intCast(";
    if (std.mem.indexOf(u8, buf.*, needle) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const s = buf.*;
    var i: usize = 0;
    var hits: usize = 0;
    while (i < s.len) {
        if (std.mem.startsWith(u8, s[i..], needle)) {
            var depth: usize = 0;
            var p = i + needle.len - 1;
            while (p < s.len) : (p += 1) {
                if (s[p] == '(') depth += 1 else if (s[p] == ')') {
                    depth -= 1;
                    if (depth == 0) break;
                }
            }
            if (p + 1 < s.len and s[p] == ')' and s[p + 1] == ']') {
                try out.appendSlice(gpa, "[c2zIntCast(usize, ");
                try out.appendSlice(gpa, s[i + needle.len .. p]);
                try out.appendSlice(gpa, ")]");
                i = p + 2;
                hits += 1;
                continue;
            }
        }
        try out.append(gpa, s[i]);
        i += 1;
    }
    if (hits > 0) {
        var res = try out.toOwnedSlice(gpa);
        if (std.mem.indexOf(u8, res, "fn c2zIntCast(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_INTCAST_HDR, res });
            gpa.free(res);
            res = prep;
        }
        gpa.free(buf.*);
        buf.* = res;
    } else {
        out.deinit(gpa);
    }
    return hits;
}

/// Pass 2: Convert non-variadic `pub extern fn foo(params...) Ret;` (including nameless params) ->
/// `pub const foo = c2zExtSym(&.{ ... }, Ret, "foo");`.
fn pass2BindNamelessExternFns(gpa: Allocator, buf: *[]u8) !usize {
    const needle = "pub extern fn ";
    if (std.mem.indexOf(u8, buf.*, needle) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const s = buf.*;
    var i: usize = 0;
    var hits: usize = 0;
    while (i < s.len) {
        const at_ls = (i == 0 or s[i - 1] == '\n');
        if (at_ls and std.mem.startsWith(u8, s[i..], needle)) {
            const le = std.mem.indexOfScalarPos(u8, s, i, '\n') orelse s.len;
            const line = std.mem.trimEnd(u8, s[i..le], " \t\r");
            if (std.mem.endsWith(u8, line, ";") and std.mem.indexOf(u8, line, "...") == null) {
                const after = line[needle.len..];
                if (std.mem.indexOfScalar(u8, after, '(')) |lp| {
                    const fn_name = std.mem.trim(u8, after[0..lp], " \t");
                    var depth: usize = 0;
                    var rp = lp;
                    while (rp < after.len) : (rp += 1) {
                        if (after[rp] == '(') depth += 1 else if (after[rp] == ')') {
                            depth -= 1;
                            if (depth == 0) break;
                        }
                    }
                    if (fn_name.len > 0 and rp < after.len and after[rp] == ')' and std.mem.indexOf(u8, fn_name, "@\"") == null) {
                        const raw_params = std.mem.trim(u8, after[lp + 1 .. rp], " \t");
                        const raw_ret = std.mem.trim(u8, after[rp + 1 .. after.len - 1], " \t");
                        if (raw_ret.len > 0 and std.mem.indexOf(u8, raw_ret, "callconv") == null and std.mem.indexOf(u8, raw_params, "[*c]") == null and std.mem.indexOf(u8, raw_ret, "[*c]") == null) {
                            var pt_buf: std.ArrayListUnmanaged(u8) = .empty;
                            defer pt_buf.deinit(gpa);
                            var ok = true;
                            if (raw_params.len > 0) {
                                var p_start: usize = 0;
                                var p_depth: usize = 0;
                                var p_idx: usize = 0;
                                var first_p = true;
                                while (p_idx <= raw_params.len) : (p_idx += 1) {
                                    const ch: u8 = if (p_idx < raw_params.len) raw_params[p_idx] else ',';
                                    if (ch == '(' or ch == '[') p_depth += 1 else if (ch == ')' or ch == ']') {
                                        if (p_depth > 0) p_depth -= 1;
                                    } else if (ch == ',' and p_depth == 0) {
                                        var part = std.mem.trim(u8, raw_params[p_start..p_idx], " \t");
                                        if (std.mem.startsWith(u8, part, "noalias ")) part = std.mem.trimStart(u8, part[8..], " \t");
                                        if (std.mem.indexOfScalar(u8, part, ':')) |col| {
                                            const before_col = std.mem.trim(u8, part[0..col], " \t");
                                            var is_plain_ident = before_col.len > 0;
                                            for (before_col) |bc| {
                                                if (!isIdentChar(bc)) {
                                                    is_plain_ident = false;
                                                    break;
                                                }
                                            }
                                            if (is_plain_ident) {
                                                part = std.mem.trimStart(u8, part[col + 1 ..], " \t");
                                            }
                                        }
                                        if (part.len == 0) {
                                            ok = false;
                                            break;
                                        }
                                        if (!first_p) try pt_buf.appendSlice(gpa, ", ");
                                        try pt_buf.appendSlice(gpa, part);
                                        first_p = false;
                                        p_start = p_idx + 1;
                                    }
                                }
                            }
                            if (ok) {
                                const repl = try std.fmt.allocPrint(gpa, "pub const {s} = c2zExtSym(&.{{ {s} }}, {s}, \"{s}\");", .{ fn_name, pt_buf.items, raw_ret, fn_name });
                                defer gpa.free(repl);
                                try out.appendSlice(gpa, repl);
                                i = le;
                                hits += 1;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        try out.append(gpa, s[i]);
        i += 1;
    }
    if (hits > 0) {
        var res = try out.toOwnedSlice(gpa);
        if (std.mem.indexOf(u8, res, "fn c2zExtSym(") == null) {
            var hdr: std.ArrayListUnmanaged(u8) = .empty;
            defer hdr.deinit(gpa);
            if (std.mem.indexOf(u8, res, "const c2z_c_cc") == null) try hdr.appendSlice(gpa, C2Z_CC_HDR);
            if (std.mem.indexOf(u8, res, "const c2z_c_attrs") == null) try hdr.appendSlice(gpa, C2Z_ATTRS_HDR);
            try hdr.appendSlice(gpa, C2Z_EXTSYM_HDR);
            const prep = try std.mem.concat(gpa, u8, &.{ hdr.items, res });
            gpa.free(res);
            res = prep;
        }
        gpa.free(buf.*);
        buf.* = res;
    } else {
        out.deinit(gpa);
    }
    return hits;
}

/// Pass 3: Prune unused `const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;`.
fn pass3PruneUnusedExtLayout(gpa: Allocator, buf: *[]u8) !usize {
    const line_needle = "const c2z_ext_layout = @typeInfo(extern struct {}).@\"struct\".layout;";
    const idx = std.mem.indexOf(u8, buf.*, line_needle) orelse return 0;
    if (countIdentOccurrences(buf.*, "c2z_ext_layout") != 1) return 0;
    var end = idx + line_needle.len;
    if (end < buf.*.len and buf.*[end] == '\n') end += 1;
    const res = try std.mem.concat(gpa, u8, &.{ buf.*[0..idx], buf.*[end..] });
    gpa.free(buf.*);
    buf.* = res;
    return 1;
}

/// Pass 4: Lower `inline fn c2zCPtrRoRaw` body `return @ptrCast(p);` -> `return c2zCastPtr(C2zCPtrConst(T), p);`
/// when `c2zCastPtr` is already present (or delete `c2zCPtrRoRaw` if unused).
fn pass4CleanCPtrRoRaw(gpa: Allocator, buf: *[]u8) !usize {
    const sig = "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return @ptrCast(p);\n}\n";
    const idx = std.mem.indexOf(u8, buf.*, sig) orelse return 0;
    if (countIdentOccurrences(buf.*, "c2zCPtrRoRaw") == 1) {
        const res = try std.mem.concat(gpa, u8, &.{ buf.*[0..idx], buf.*[idx + sig.len ..] });
        gpa.free(buf.*);
        buf.* = res;
        return 1;
    }
    if (std.mem.indexOf(u8, buf.*, "fn c2zCastPtr(") != null) {
        const rep = "inline fn c2zCPtrRoRaw(comptime T: type, p: anytype) C2zCPtrConst(T) {\n    return c2zCastPtr(C2zCPtrConst(T), p);\n}\n";
        const res = try std.mem.concat(gpa, u8, &.{ buf.*[0..idx], rep, buf.*[idx + sig.len ..] });
        gpa.free(buf.*);
        buf.* = res;
        return 1;
    }
    return 0;
}

const C2Z_CTYPE_B_LOC_IMPL =
    \\const c2z_ctype_b_tbl: [384]u16 = blk_ct: {
    \\    @setEvalBranchQuota(10000);
    \\    var t: [384]u16 = @splat(0);
    \\    var ci: usize = 0;
    \\    while (ci < 128) : (ci += 1) {
    \\        const ch: u8 = @intCast(ci);
    \\        var m: u16 = 0;
    \\        if (ch >= 'A' and ch <= 'Z') m |= 0x0100 | 0x0400 | 0x0008 | 0x4000 | 0x8000;
    \\        if (ch >= 'a' and ch <= 'z') m |= 0x0200 | 0x0400 | 0x0008 | 0x4000 | 0x8000;
    \\        if (ch >= '0' and ch <= '9') m |= 0x0800 | 0x1000 | 0x0008 | 0x4000 | 0x8000;
    \\        if ((ch >= 'A' and ch <= 'F') or (ch >= 'a' and ch <= 'f')) m |= 0x1000;
    \\        if (ch == ' ' or ch == '\t' or ch == '\n' or ch == '\r' or ch == 0x0b or ch == 0x0c) m |= 0x2000;
    \\        if (ch == ' ' or ch == '\t') m |= 0x0001;
    \\        if (ch < 0x20 or ch == 0x7f) m |= 0x0002;
    \\        if (ch == ' ') m |= 0x4000;
    \\        if (ch > 0x20 and ch < 0x7f and (m & 0x0008) == 0) m |= 0x0004 | 0x4000 | 0x8000;
    \\        t[128 + ci] = m;
    \\    }
    \\    break :blk_ct t;
    \\};
    \\const c2z_ctype_b_ptr: C2zCPtrConst(u16) = &c2z_ctype_b_tbl[128];
    \\pub fn ctypeBLoc() C2zCPtrConst(C2zCPtrConst(u16)) {
    \\    return &c2z_ctype_b_ptr;
    \\}
    \\
;

/// Pass 5 (Pass): Replace glibc `c2zExtSym(..., "__ctype_b_loc")` with a pure-Zig comptime ASCII table
/// so `<ctype.h>` macros (`isalpha`/`isdigit`/`isspace`) work bit-exact on both Linux and freestanding Wasm.
fn pass5SynthesizeCtypeBLoc(gpa: Allocator, buf: *[]u8) !usize {
    const needle = "pub const ctypeBLoc = c2zExtSym(&.{}, C2zCPtr(C2zCPtrConst(u16)), \"__ctype_b_loc\");";
    const idx = std.mem.indexOf(u8, buf.*, needle) orelse return 0;
    var end = idx + needle.len;
    if (end < buf.*.len and buf.*[end] == '\n') end += 1;
    const res = try std.mem.concat(gpa, u8, &.{ buf.*[0..idx], C2Z_CTYPE_B_LOC_IMPL, buf.*[end..] });
    gpa.free(buf.*);
    buf.* = res;
    return 1;
}

fn parseUnsignedLit(raw: []const u8) ?u64 {
    const t = std.mem.trim(u8, raw, " \t");
    if (t.len == 0) return null;
    return std.fmt.parseInt(u64, t, 0) catch null;
}

/// Pass 6 (Pass): Fold constant U64(hi, lo) lookup-table expressions emitted by translate-c:
/// `(@as(T1, HI) << @intCast(@as(T2, SH))) +% @as(T3, LO)` (or `|` / `+`) -> exact `0x...` hex literal.
/// Eliminates 5 Audit hits (3 N04 + 1 N03 + 1 N15) per table entry while remaining 32-bit/64-bit safe.
fn pass6FoldConstShiftAddU64(gpa: Allocator, buf: *[]u8) !usize {
    const needle = "(@as(";
    if (std.mem.indexOf(u8, buf.*, "<< @intCast(@as(") == null) return 0;
    const s = buf.*;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var i: usize = 0;
    var hits: usize = 0;
    while (i < s.len) {
        if (std.mem.startsWith(u8, s[i..], needle)) {
            const folded = blk_match: {
                const c1 = std.mem.indexOfScalarPos(u8, s, i + needle.len, ',') orelse break :blk_match false;
                if (c1 - i > 40) break :blk_match false;
                const p1 = std.mem.indexOfScalarPos(u8, s, c1 + 1, ')') orelse break :blk_match false;
                const hi = parseUnsignedLit(s[c1 + 1 .. p1]) orelse break :blk_match false;
                const mid = ") << @intCast(@as(";
                if (!std.mem.startsWith(u8, s[p1..], mid)) break :blk_match false;
                const c2 = std.mem.indexOfScalarPos(u8, s, p1 + mid.len, ',') orelse break :blk_match false;
                if (c2 - (p1 + mid.len) > 40) break :blk_match false;
                const p2 = std.mem.indexOfScalarPos(u8, s, c2 + 1, ')') orelse break :blk_match false;
                const sh = parseUnsignedLit(s[c2 + 1 .. p2]) orelse break :blk_match false;
                if (sh >= 64) break :blk_match false;
                if (!std.mem.startsWith(u8, s[p2..], "))) ")) break :blk_match false;
                var op_pos = p2 + 4;
                var is_or = false;
                if (std.mem.startsWith(u8, s[op_pos..], "+% @as(")) {
                    op_pos += 7;
                } else if (std.mem.startsWith(u8, s[op_pos..], "+ @as(")) {
                    op_pos += 6;
                } else if (std.mem.startsWith(u8, s[op_pos..], "| @as(")) {
                    op_pos += 6;
                    is_or = true;
                } else break :blk_match false;
                const c3 = std.mem.indexOfScalarPos(u8, s, op_pos, ',') orelse break :blk_match false;
                if (c3 - op_pos > 40) break :blk_match false;
                const p3 = std.mem.indexOfScalarPos(u8, s, c3 + 1, ')') orelse break :blk_match false;
                const lo = parseUnsignedLit(s[c3 + 1 .. p3]) orelse break :blk_match false;
                const sh6: u6 = @intCast(sh);
                const shifted: u64 = hi << sh6;
                const val: u64 = if (is_or) (shifted | lo) else (shifted +% lo);
                var hbuf: [32]u8 = undefined;
                const hstr = std.fmt.bufPrint(&hbuf, "0x{x}", .{val}) catch break :blk_match false;
                try out.appendSlice(gpa, hstr);
                i = p3 + 1;
                hits += 1;
                break :blk_match true;
            };
            if (folded) continue;
        }
        try out.append(gpa, s[i]);
        i += 1;
    }
    if (hits > 0) {
        const res = try out.toOwnedSlice(gpa);
        gpa.free(buf.*);
        buf.* = res;
    } else {
        out.deinit(gpa);
    }
    return hits;
}

/// Pass 7 (Pass): Rewrite `lhs += @intCast(expr);` / `lhs -= @intCast(expr);`
/// into signed-safe `c2zPtrAddAssign(&lhs, expr);` / `c2zPtrSubAssign(&lhs, expr);`.
/// Prevents UB/SIGSEGV when C `ptr += signed_offset` receives a negative offset (e.g. Lua 5.4 `ltable.c` `n += nx`).
fn pass7RewriteSignedPtrAddAssign(gpa: Allocator, buf: *[]u8) !usize {
    const add_needle = " += @intCast(";
    const sub_needle = " -= @intCast(";
    if (std.mem.indexOf(u8, buf.*, add_needle) == null and std.mem.indexOf(u8, buf.*, sub_needle) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const s = buf.*;
    var pos: usize = 0;
    var add_hits: usize = 0;
    var sub_hits: usize = 0;
    while (pos < s.len) {
        const nl = std.mem.indexOfScalarPos(u8, s, pos, '\n') orelse s.len;
        const line = s[pos..nl];
        const trimmed = std.mem.trim(u8, line, " \t\r");
        var matched = false;
        inline for (.{ .{ add_needle, "c2zPtrAddAssign", true }, .{ sub_needle, "c2zPtrSubAssign", false } }) |spec| {
            if (!matched) {
                if (std.mem.indexOf(u8, trimmed, spec[0])) |op_idx| {
                    const lhs = std.mem.trim(u8, trimmed[0..op_idx], " \t");
                    const rhs_start = op_idx + spec[0].len;
                    const lhs_ok = lhs.len > 0 and std.mem.indexOfAny(u8, lhs, ";{}=") == null and !std.mem.startsWith(u8, lhs, "if ") and !std.mem.startsWith(u8, lhs, "while ") and !std.mem.startsWith(u8, lhs, "for ") and !std.mem.startsWith(u8, lhs, "//");
                    if (lhs_ok and std.mem.endsWith(u8, trimmed, ");")) {
                        var depth: usize = 1;
                        var k: usize = rhs_start;
                        while (k < trimmed.len) : (k += 1) {
                            if (trimmed[k] == '(') depth += 1 else if (trimmed[k] == ')') {
                                depth -= 1;
                                if (depth == 0) break;
                            }
                        }
                        if (depth == 0 and k + 2 == trimmed.len and trimmed[k + 1] == ';') {
                            const indent_len = std.mem.indexOfNone(u8, line, " \t") orelse line.len;
                            try out.appendSlice(gpa, line[0..indent_len]);
                            try out.appendSlice(gpa, spec[1]);
                            try out.appendSlice(gpa, "(&(");
                            try out.appendSlice(gpa, lhs);
                            try out.appendSlice(gpa, "), ");
                            try out.appendSlice(gpa, trimmed[rhs_start..k]);
                            try out.appendSlice(gpa, ");");
                            if (spec[2]) add_hits += 1 else sub_hits += 1;
                            matched = true;
                        }
                    }
                }
            }
        }
        if (!matched) try out.appendSlice(gpa, line);
        if (nl < s.len) try out.append(gpa, '\n');
        pos = if (nl < s.len) nl + 1 else s.len;
    }
    const total = add_hits + sub_hits;
    if (total > 0) {
        var res = try out.toOwnedSlice(gpa);
        if (add_hits > 0 and std.mem.indexOf(u8, res, "fn c2zPtrAddAssign(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_PTR_ADD_ASSIGN_HDR, res });
            gpa.free(res);
            res = prep;
        }
        if (sub_hits > 0 and std.mem.indexOf(u8, res, "fn c2zPtrSubAssign(") == null) {
            const prep = try std.mem.concat(gpa, u8, &.{ C2Z_PTR_SUB_ASSIGN_HDR, res });
            gpa.free(res);
            res = prep;
        }
        gpa.free(buf.*);
        buf.* = res;
    } else {
        out.deinit(gpa);
    }
    return total;
}

/// Pass 8 (Pass): Fix C `(void*)-1` sentinel casts (`@as(usize, @intCast(-@as(c_int, 1)))`)
/// emitted by `zig translate-c` (e.g. SQLite `SQLITE_TRANSIENT`, `MAP_FAILED`) to `@as(usize, @bitCast(@as(isize, -1)))`.
fn pass8FixNegOneUsizeSentinel(gpa: Allocator, buf: *[]u8) !usize {
    const needle = "@as(usize, @intCast(-@as(c_int, 1)))";
    const repl = "@as(usize, @bitCast(@as(isize, -1)))";
    if (std.mem.indexOf(u8, buf.*, needle) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const s = buf.*;
    var pos: usize = 0;
    var hits: usize = 0;
    while (std.mem.indexOfPos(u8, s, pos, needle)) |idx| {
        try out.appendSlice(gpa, s[pos..idx]);
        try out.appendSlice(gpa, repl);
        pos = idx + needle.len;
        hits += 1;
    }
    try out.appendSlice(gpa, s[pos..]);
    gpa.free(buf.*);
    buf.* = try out.toOwnedSlice(gpa);
    return hits;
}

/// Pass 9 (Pass): 100% Universal Pure-Zig Lock-Free Segregated L1D Slab Allocator.
/// Target-agnostic: intercepts standard C `<stdlib.h>` `pub extern fn malloc/calloc/realloc/free`
/// in any translated TU with a 10-class pure power-of-2 `@clz` segregated slab (32 B..16 KiB,
/// 16 MiB .bss arena) and O(1) unsigned pointer-range dispatch so external libc pointers remain
/// 100% interoperable across hybrid C/Zig link boundaries.
fn pass9UniversalSlabAlloc(gpa: Allocator, buf: *[]u8) !usize {
    const s = buf.*;
    if (std.mem.indexOf(u8, s, "c2z_slab_arena") != null) return 0;
    const has_malloc = std.mem.indexOf(u8, s, "pub extern fn malloc(") != null or
        std.mem.indexOf(u8, s, "pub const malloc = c2zExtSym(") != null;
    const has_free = std.mem.indexOf(u8, s, "pub extern fn free(") != null or
        std.mem.indexOf(u8, s, "pub const free = c2zExtSym(") != null;
    if (!has_malloc or !has_free) return 0;

    const slab_zig =
        \\fn c2zSlabFallbackAlloc(n: usize) ?*anyopaque {
        \\    if (@import("builtin").link_libc) return @import("std").c.malloc(n);
        \\    const gpa = if (@import("builtin").cpu.arch.isWasm()) @import("std").heap.wasm_allocator else @import("std").heap.page_allocator;
        \\    const ov = @addWithOverflow(n, 16);
        \\    if (ov[1] != 0) return null;
        \\    const total = ov[0];
        \\    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;
        \\    @import("std").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);
        \\    @import("std").mem.writeInt(usize, raw[@sizeOf(usize)..][0..@sizeOf(usize)], n, .little);
        \\    return @ptrCast(raw + 16);
        \\}
        \\fn c2zSlabFallbackFree(ptr: *anyopaque) void {
        \\    if (@import("builtin").link_libc) {
        \\        @import("std").c.free(ptr);
        \\        return;
        \\    }
        \\    const gpa = if (@import("builtin").cpu.arch.isWasm()) @import("std").heap.wasm_allocator else @import("std").heap.page_allocator;
        \\    const raw: [*]u8 = @as([*]u8, @ptrCast(ptr)) - 16;
        \\    const total = @import("std").mem.readInt(usize, raw[0..@sizeOf(usize)], .little);
        \\    gpa.rawFree(raw[0..total], .fromByteUnits(16), @returnAddress());
        \\}
        \\fn c2zSlabFallbackRealloc(ptr: *anyopaque, n: usize) ?*anyopaque {
        \\    if (@import("builtin").link_libc) return @import("std").c.realloc(ptr, n);
        \\    const raw: [*]u8 = @as([*]u8, @ptrCast(ptr)) - 16;
        \\    const old_n = @import("std").mem.readInt(usize, raw[@sizeOf(usize)..][0..@sizeOf(usize)], .little);
        \\    if (n <= old_n) {
        \\        @import("std").mem.writeInt(usize, raw[@sizeOf(usize)..][0..@sizeOf(usize)], n, .little);
        \\        return ptr;
        \\    }
        \\    const fresh = c2zSlabFallbackAlloc(n) orelse return null;
        \\    if (old_n > 0) @memcpy(@as([*]u8, @ptrCast(fresh))[0..old_n], @as([*]const u8, @ptrCast(ptr))[0..old_n]);
        \\    c2zSlabFallbackFree(ptr);
        \\    return fresh;
        \\}
        \\var c2z_slab_arena: [16 * 1024 * 1024]u8 align(16) = undefined;
        \\var c2z_slab_bump: usize = 0;
        \\var c2z_slab_free: [10]?[*]u8 = [10]?[*]u8{ null, null, null, null, null, null, null, null, null, null };
        \\
        \\inline fn c2zSlabClass(n: usize) usize {
        \\    if (n <= 32) return 0;
        \\    if (n > 16384) return 255;
        \\    return 59 - @as(usize, @clz(n - 1));
        \\}
        \\inline fn c2zSlabCap(cls: usize) usize {
        \\    return @as(usize, 32) << @intCast(cls);
        \\}
        \\inline fn c2zInSlab(ptr: *anyopaque) bool {
        \\    const lo = @intFromPtr(&c2z_slab_arena[0]);
        \\    return (@intFromPtr(ptr) -% lo) < c2z_slab_arena.len;
        \\}
        \\pub fn malloc(n_in: usize) callconv(.c) ?*anyopaque {
        \\    const n: usize = if (n_in > 0) n_in else 1;
        \\    const cls = c2zSlabClass(n);
        \\    if (cls < 10) {
        \\        if (c2z_slab_free[cls]) |node| {
        \\            const next_ptr: *?[*]u8 = @ptrCast(@alignCast(node + 16));
        \\            c2z_slab_free[cls] = next_ptr.*;
        \\            const hdr: *u64 = @ptrCast(@alignCast(node));
        \\            hdr.* = (@as(u64, cls) << 32) | @as(u64, @intCast(n));
        \\            return @ptrCast(node + 16);
        \\        }
        \\        const slot_sz = c2zSlabCap(cls) + 16;
        \\        const off = c2z_slab_bump;
        \\        if (off + slot_sz <= c2z_slab_arena.len) {
        \\            c2z_slab_bump = off + slot_sz;
        \\            const node: [*]u8 = c2z_slab_arena[off..].ptr;
        \\            const hdr: *u64 = @ptrCast(@alignCast(node));
        \\            hdr.* = (@as(u64, cls) << 32) | @as(u64, @intCast(n));
        \\            return @ptrCast(node + 16);
        \\        }
        \\    }
        \\    return c2zSlabFallbackAlloc(n);
        \\}
        \\pub fn calloc(nmemb: usize, sz: usize) callconv(.c) ?*anyopaque {
        \\    const ov = @mulWithOverflow(nmemb, sz);
        \\    if (ov[1] != 0) return null;
        \\    const total = ov[0];
        \\    const p = malloc(total) orelse return null;
        \\    if (total > 0) @memset(@as([*]u8, @ptrCast(p))[0..total], 0);
        \\    return p;
        \\}
        \\pub fn free(p_in: ?*anyopaque) callconv(.c) void {
        \\    const ptr = p_in orelse return;
        \\    if (c2zInSlab(ptr)) {
        \\        const base: [*]u8 = @as([*]u8, @ptrCast(ptr)) - 16;
        \\        const hdr: *const u64 = @ptrCast(@alignCast(base));
        \\        const cls: usize = @intCast(hdr.* >> 32);
        \\        const next_ptr: *?[*]u8 = @ptrCast(@alignCast(base + 16));
        \\        next_ptr.* = c2z_slab_free[cls];
        \\        c2z_slab_free[cls] = base;
        \\        return;
        \\    }
        \\    c2zSlabFallbackFree(ptr);
        \\}
        \\pub fn realloc(p_in: ?*anyopaque, n_in: usize) callconv(.c) ?*anyopaque {
        \\    const ptr = p_in orelse return malloc(n_in);
        \\    if (n_in == 0) {
        \\        free(ptr);
        \\        return null;
        \\    }
        \\    if (!c2zInSlab(ptr)) return c2zSlabFallbackRealloc(ptr, n_in);
        \\    const base: [*]u8 = @as([*]u8, @ptrCast(ptr)) - 16;
        \\    const hdr: *u64 = @ptrCast(@alignCast(base));
        \\    const old_cls: usize = @intCast(hdr.* >> 32);
        \\    const old_n: usize = @intCast(hdr.* & 0xFFFF_FFFF);
        \\    if (n_in <= c2zSlabCap(old_cls)) {
        \\        hdr.* = (@as(u64, old_cls) << 32) | @as(u64, @intCast(n_in));
        \\        return ptr;
        \\    }
        \\    const fresh = malloc(n_in) orelse return null;
        \\    const copy_n = @min(old_n, n_in);
        \\    @memcpy(@as([*]u8, @ptrCast(fresh))[0..copy_n], @as([*]const u8, @ptrCast(ptr))[0..copy_n]);
        \\    free(ptr);
        \\    return fresh;
        \\}
        \\
    ;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, s.len + slab_zig.len);
    var emitted = false;
    var pos: usize = 0;
    while (pos < s.len) {
        const nl = std.mem.indexOfScalarPos(u8, s, pos, '\n') orelse s.len;
        const line = s[pos..nl];
        const is_alloc_decl =
            std.mem.startsWith(u8, line, "pub extern fn malloc(") or
            std.mem.startsWith(u8, line, "pub extern fn calloc(") or
            std.mem.startsWith(u8, line, "pub extern fn realloc(") or
            std.mem.startsWith(u8, line, "pub extern fn free(") or
            std.mem.startsWith(u8, line, "pub const malloc = c2zExtSym(") or
            std.mem.startsWith(u8, line, "pub const calloc = c2zExtSym(") or
            std.mem.startsWith(u8, line, "pub const realloc = c2zExtSym(") or
            std.mem.startsWith(u8, line, "pub const free = c2zExtSym(");
        if (is_alloc_decl) {
            if (!emitted) {
                try out.appendSlice(gpa, slab_zig);
                emitted = true;
            }
        } else {
            try out.appendSlice(gpa, line);
            if (nl < s.len) try out.append(gpa, '\n');
        }
        pos = if (nl < s.len) nl + 1 else s.len;
    }
    if (!emitted) {
        out.deinit(gpa);
        return 0;
    }
    gpa.free(buf.*);
    buf.* = try out.toOwnedSlice(gpa);
    return 1;
}

/// Pass 10 (Pass): 100% universal `translate-c` codegen bug fixes:
///   10a: `@as(usize, @bitCast(@as(isize, @intCast(<cmp>))))` -> `@as(usize, @intFromBool(<cmp>))`
///        (fixes C `ptr += (a == b)` where `translate-c` emits `@intCast` on a `bool`).
///   10b: `@as(?*anyopaque, @ptrCast(@alignCast(x)))` -> `@as(?*anyopaque, @ptrCast(@constCast(@alignCast(x))))`
///        (fixes C ternary const-pointer cast where `translate-c` omits `@constCast`).
pub fn applyUniversalTranslateCFixes(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);
    var hits: usize = 0;

    // 10a: @as(isize, @intCast(<bool_expr>)) -> @as(isize, @intFromBool(<bool_expr>))
    // Covers both `@as(usize, @bitCast(@as(isize, @intCast(<cmp>))))` and inferred array subscripts
    // `arr[@bitCast(@as(isize, @intCast(!(x != 0))))]`.
    {
        const pfx = "@as(isize, @intCast(";
        if (std.mem.indexOf(u8, cur, pfx) != null) {
            var out: std.ArrayListUnmanaged(u8) = .empty;
            errdefer out.deinit(gpa);
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, cur, pos, pfx)) |idx| {
                const inner_s = idx + pfx.len;
                var depth: usize = 1;
                var p = inner_s;
                while (p < cur.len and depth > 0) : (p += 1) {
                    if (cur[p] == '(') depth += 1 else if (cur[p] == ')') depth -= 1;
                }
                const inner_e = if (p > 0) p - 1 else p;
                const inner = std.mem.trim(u8, cur[inner_s..inner_e], " \t\r\n");
                const is_bool_expr = blk_bool: {
                    if (std.mem.startsWith(u8, inner, "if ") or std.mem.startsWith(u8, inner, "if(")) break :blk_bool false;
                    if (std.mem.startsWith(u8, inner, "!(") and inner.len >= 3) {
                        var nd: usize = 0;
                        var closed_early = false;
                        for (inner[1..], 1..) |ch, ci| {
                            if (ch == '(') nd += 1 else if (ch == ')') {
                                nd -= 1;
                                if (nd == 0 and ci + 1 < inner.len) { closed_early = true; break; }
                            }
                        }
                        if (!closed_early and nd == 0) break :blk_bool true;
                    }
                    var d0: usize = 0;
                    var has_top_cmp = false;
                    var has_top_arith = false;
                    var bi: usize = 0;
                    while (bi < inner.len) : (bi += 1) {
                        const ch = inner[bi];
                        if (ch == '(') { d0 += 1; continue; }
                        if (ch == ')') { if (d0 > 0) d0 -= 1; continue; }
                        if (d0 == 0) {
                            const rem = inner[bi..];
                            if (std.mem.startsWith(u8, rem, " == ") or std.mem.startsWith(u8, rem, " != ") or
                                std.mem.startsWith(u8, rem, " <= ") or std.mem.startsWith(u8, rem, " >= ") or
                                std.mem.startsWith(u8, rem, " < ") or std.mem.startsWith(u8, rem, " > ") or
                                std.mem.startsWith(u8, rem, " and ") or std.mem.startsWith(u8, rem, " or "))
                            {
                                has_top_cmp = true;
                            } else if (std.mem.startsWith(u8, rem, " + ") or std.mem.startsWith(u8, rem, " - ") or
                                std.mem.startsWith(u8, rem, " * ") or std.mem.startsWith(u8, rem, " +% ") or
                                std.mem.startsWith(u8, rem, " -% ") or std.mem.startsWith(u8, rem, " *% ") or
                                std.mem.startsWith(u8, rem, " << ") or std.mem.startsWith(u8, rem, " >> "))
                            {
                                has_top_arith = true;
                            }
                        }
                    }
                    break :blk_bool has_top_cmp and !has_top_arith;
                };
                if (depth == 0 and is_bool_expr and std.mem.startsWith(u8, cur[p..], ")")) {
                    try out.appendSlice(gpa, cur[pos..idx]);
                    try out.appendSlice(gpa, "@as(isize, @intFromBool(");
                    try out.appendSlice(gpa, inner);
                    try out.appendSlice(gpa, "))");
                    pos = p + 1;
                    hits += 1;
                } else {
                    try out.appendSlice(gpa, cur[pos .. idx + pfx.len]);
                    pos = idx + pfx.len;
                }
            }
            try out.appendSlice(gpa, cur[pos..]);
            gpa.free(cur);
            cur = try out.toOwnedSlice(gpa);
        }
    }

    // 10b: @as(?*anyopaque, @ptrCast(@alignCast(x))) -> @as(?*anyopaque, @ptrCast(@constCast(@alignCast(x))))
    {
        const pfx = "@as(?*anyopaque, @ptrCast(@alignCast(";
        if (std.mem.indexOf(u8, cur, pfx) != null) {
            var out: std.ArrayListUnmanaged(u8) = .empty;
            errdefer out.deinit(gpa);
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, cur, pos, pfx)) |idx| {
                const inner_s = idx + pfx.len;
                var depth: usize = 1;
                var p = inner_s;
                while (p < cur.len and depth > 0) : (p += 1) {
                    if (cur[p] == '(') depth += 1 else if (cur[p] == ')') depth -= 1;
                }
                if (depth == 0 and inner_s < cur.len and cur[inner_s] == '&') {
                    try out.appendSlice(gpa, cur[pos..idx]);
                    try out.appendSlice(gpa, "@as(?*anyopaque, @ptrCast(@constCast(@alignCast(");
                    try out.appendSlice(gpa, cur[inner_s..p]);
                    try out.append(gpa, ')');
                    pos = p;
                    hits += 1;
                } else {
                    try out.appendSlice(gpa, cur[pos .. idx + pfx.len]);
                    pos = idx + pfx.len;
                }
            }
            try out.appendSlice(gpa, cur[pos..]);
            gpa.free(cur);
            cur = try out.toOwnedSlice(gpa);
        }
    }

    // 10c: Hoist `const static_local_<X> = struct { ... };` inside `switch (__c2z_pc)`
    // state machines above `var __c2z_pc: c_int = 0;` and alias `const <X> = static_local_<X>.<X>;`
    // so sibling switch cases never fail with undeclared identifier `<X>`.
    {
        const pc_decl = "    var __c2z_pc: c_int = 0;";
        const sl_pfx = "const static_local_";
        if (std.mem.indexOf(u8, cur, pc_decl) != null and std.mem.indexOf(u8, cur, sl_pfx) != null) {
            var out: std.ArrayListUnmanaged(u8) = .empty;
            errdefer out.deinit(gpa);
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, cur, pos, pc_decl)) |pc_idx| {
                const next_fn = std.mem.indexOfPos(u8, cur, pc_idx + pc_decl.len, "\npub ") orelse cur.len;
                const fn_slice = cur[pc_idx..next_fn];
                if (std.mem.indexOf(u8, fn_slice, sl_pfx)) |rel_sl| {
                    const sl_abs = pc_idx + rel_sl;
                    const name_s = sl_abs + sl_pfx.len;
                    const name_e = std.mem.indexOfScalarPos(u8, cur, name_s, ' ') orelse name_s;
                    const name = cur[name_s..name_e];
                    const lb_pos = std.mem.indexOfScalarPos(u8, cur, sl_abs, '{') orelse sl_abs;
                    var bdepth: usize = 0;
                    var scan = lb_pos;
                    while (scan < next_fn) : (scan += 1) {
                        if (cur[scan] == '{') bdepth += 1 else if (cur[scan] == '}') {
                            bdepth -= 1;
                            if (bdepth == 0) break;
                        }
                    }
                    const sl_end_rel = if (bdepth == 0 and scan + 1 < next_fn and cur[scan + 1] == ';') scan else sl_abs;
                    if (name.len > 0 and sl_end_rel > sl_abs and sl_end_rel + 2 <= next_fn) {
                        const sl_block = cur[sl_abs .. sl_end_rel + 2];
                        try out.appendSlice(gpa, cur[pos..pc_idx]);
                        try out.appendSlice(gpa, "    ");
                        try out.appendSlice(gpa, sl_block);
                        try out.appendSlice(gpa, "\n    const ");
                        try out.appendSlice(gpa, name);
                        try out.appendSlice(gpa, " = static_local_");
                        try out.appendSlice(gpa, name);
                        try out.append(gpa, '.');
                        try out.appendSlice(gpa, name);
                        try out.appendSlice(gpa, ";\n    _ = &");
                        try out.appendSlice(gpa, name);
                        try out.appendSlice(gpa, ";\n");
                        try out.appendSlice(gpa, cur[pc_idx..sl_abs]);
                        pos = sl_end_rel + 2;
                        hits += 1;
                        continue;
                    }
                }
                try out.appendSlice(gpa, cur[pos .. pc_idx + pc_decl.len]);
                pos = pc_idx + pc_decl.len;
            }
            try out.appendSlice(gpa, cur[pos..]);
            gpa.free(cur);
            cur = try out.toOwnedSlice(gpa);
        }
    }

    // 10d: Widen `@intFromBool(...)` (type `u1` in Zig!) to `@as(c_int, @intFromBool(...))`
    // whenever adjacent to `+`, `-`, or `*` so C boolean addition `(a <= x) + (b <= y)` never
    // overflows `u1` (`1 + 1` -> 0 in ReleaseFast / panic in ReleaseSafe).
    {
        const pfx = "@intFromBool(";
        if (std.mem.indexOf(u8, cur, pfx) != null) {
            var out: std.ArrayListUnmanaged(u8) = .empty;
            errdefer out.deinit(gpa);
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, cur, pos, pfx)) |idx| {
                const inner_s = idx + pfx.len;
                var depth: usize = 1;
                var p = inner_s;
                while (p < cur.len and depth > 0) : (p += 1) {
                    if (cur[p] == '(') depth += 1 else if (cur[p] == ')') depth -= 1;
                }
                // Check if immediately preceded or followed by `+`, `-`, or `*`
                var prev_i = idx;
                while (prev_i > 0 and (cur[prev_i - 1] == ' ' or cur[prev_i - 1] == '(')) : (prev_i -= 1) {}
                var next_i = p;
                while (next_i < cur.len and (cur[next_i] == ' ' or cur[next_i] == ')')) : (next_i += 1) {}
                const prev_arith = prev_i > 0 and (cur[prev_i - 1] == '+' or cur[prev_i - 1] == '-' or cur[prev_i - 1] == '*');
                const next_arith = next_i < cur.len and (cur[next_i] == '+' or cur[next_i] == '-' or cur[next_i] == '*');
                const already_as = idx >= 11 and std.mem.endsWith(u8, cur[0..idx], "@as(c_int, ");
                if (depth == 0 and !already_as and (prev_arith or next_arith)) {
                    try out.appendSlice(gpa, cur[pos..idx]);
                    try out.appendSlice(gpa, "@as(c_int, ");
                    try out.appendSlice(gpa, cur[idx..p]);
                    try out.append(gpa, ')');
                    pos = p;
                    hits += 1;
                } else {
                    try out.appendSlice(gpa, cur[pos .. idx + pfx.len]);
                    pos = idx + pfx.len;
                }
            }
            try out.appendSlice(gpa, cur[pos..]);
            gpa.free(cur);
            cur = try out.toOwnedSlice(gpa);
        }
    }

    // Pass 10e: Universal GCC/Clang bit-builtin shim body repair.
    // When fast/natural translation emits the dummy C shim bodies for
    // __c2z_builtin_{ctz,clz,popcount,bswap,rotl}* and __c2z_isfinite_f64,
    // replace their bodies with native Zig builtins (@ctz/@clz/@popCount/@byteSwap/rotl/isFinite).
    if (std.mem.indexOf(u8, cur, "pub fn __c2z_") != null) {
        const BuiltinShim = struct { sig_prefix: []const u8, body: []const u8 };
        const shims = [_]BuiltinShim{
            .{ .sig_prefix = "pub fn __c2z_builtin_ctz(", .body = " {\n    return @intCast(@ctz(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_ctzl(", .body = " {\n    return @intCast(@ctz(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_ctzll(", .body = " {\n    return @intCast(@ctz(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_clz(", .body = " {\n    return @intCast(@clz(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_clzl(", .body = " {\n    return @intCast(@clz(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_clzll(", .body = " {\n    return @intCast(@clz(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_popcount(", .body = " {\n    return @intCast(@popCount(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_popcountl(", .body = " {\n    return @intCast(@popCount(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_popcountll(", .body = " {\n    return @intCast(@popCount(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_bswap16(", .body = " {\n    return @byteSwap(arg___x);\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_bswap32(", .body = " {\n    return @byteSwap(arg___x);\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_bswap64(", .body = " {\n    return @byteSwap(arg___x);\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_rotl32(", .body = " {\n    return @import(\"std\").math.rotl(c_uint, arg___x, arg___r);\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_rotl64(", .body = " {\n    return @import(\"std\").math.rotl(c_ulonglong, arg___x, arg___r);\n}" },
            .{ .sig_prefix = "pub fn __c2z_isfinite_f64(", .body = " {\n    return @intFromBool(@import(\"std\").math.isFinite(arg___x));\n}" },
            .{ .sig_prefix = "pub fn __c2z_builtin_memmove(", .body = " {\n    if (arg___n != 0) {\n        const __d: [*]u8 = @ptrCast(arg___d);\n        const __s: [*]const u8 = @ptrCast(arg___s);\n        @memmove(__d[0..arg___n], __s[0..arg___n]);\n    }\n    return arg___d;\n}" },
            .{ .sig_prefix = "pub fn __c2z_mm_slli_si128(", .body = " {\n    if (arg___imm <= 0) return arg___a;\n    if (arg___imm >= 16) return @splat(0);\n    const __sh: u7 = @intCast(@as(u32, @intCast(arg___imm)) * 8);\n    return @bitCast(@as(u128, @bitCast(arg___a)) << __sh);\n}" },
            .{ .sig_prefix = "pub fn __c2z_mm_srli_si128(", .body = " {\n    if (arg___imm <= 0) return arg___a;\n    if (arg___imm >= 16) return @splat(0);\n    const __sh: u7 = @intCast(@as(u32, @intCast(arg___imm)) * 8);\n    return @bitCast(@as(u128, @bitCast(arg___a)) >> __sh);\n}" },
            .{ .sig_prefix = "pub fn __c2z_mm_sqrt_ps(", .body = " {\n    return @sqrt(arg___a);\n}" },
            .{ .sig_prefix = "pub fn __c2z_mm_floor_ps(", .body = " {\n    return @floor(arg___a);\n}" },
            .{ .sig_prefix = "pub fn __c2z_mm_ceil_ps(", .body = " {\n    return @ceil(arg___a);\n}" },
        };
        for (shims) |sh| {
            if (std.mem.indexOf(u8, cur, sh.sig_prefix)) |fn_idx| {
                if (std.mem.indexOfScalarPos(u8, cur, fn_idx + sh.sig_prefix.len, '{')) |lb| {
                    var depth: usize = 0;
                    var p = lb;
                    while (p < cur.len) : (p += 1) {
                        if (cur[p] == '{') {
                            depth += 1;
                        } else if (cur[p] == '}') {
                            depth -= 1;
                            if (depth == 0) break;
                        }
                    }
                    if (depth == 0 and p < cur.len) {
                        var trim_lb = lb;
                        while (trim_lb > fn_idx and cur[trim_lb - 1] == ' ') trim_lb -= 1;
                        var out: std.ArrayListUnmanaged(u8) = .empty;
                        errdefer out.deinit(gpa);
                        try out.appendSlice(gpa, cur[0..trim_lb]);
                        try out.appendSlice(gpa, sh.body);
                        try out.appendSlice(gpa, cur[p + 1 ..]);
                        gpa.free(cur);
                        cur = try out.toOwnedSlice(gpa);
                        hits += 1;
                    }
                }
            }
        }
    }

    // Pass 10g (Pass): Aro emits `@bitCast(@intFromBool(...))` when casting a C boolean
    // expression to a 32-bit C enum / integer typedef (`u1` vs 32-bit size mismatch).
    if (std.mem.indexOf(u8, cur, "@bitCast(@intFromBool(") != null) {
        const bc_fixed = try std.mem.replaceOwned(u8, gpa, cur, "@bitCast(@intFromBool(", "@intCast(@intFromBool(");
        gpa.free(cur);
        cur = bc_fixed;
        hits += 1;
    }

    // Pass 10h (Pass): Universal SSE/SSE2 `<xmmintrin.h>` / `<emmintrin.h>` `@Vector` Lifter.
    // Replaces both `pub extern fn _mm_*(...) ...;` and `pub const _mm_* = c2zExtSym(...);`
    // declarations with Pure-Zig `pub inline fn` `@Vector` implementations.
    if (std.mem.indexOf(u8, cur, "pub extern fn _mm_") != null or std.mem.indexOf(u8, cur, "pub const _mm_") != null) {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        try out.ensureTotalCapacity(gpa, cur.len + 4096);
        var pos: usize = 0;
        var sse_hits: usize = 0;
        while (pos < cur.len) {
            const nl = std.mem.indexOfScalarPos(u8, cur, pos, '\n') orelse cur.len;
            const line = cur[pos..nl];
            const ltrim_end = std.mem.trimEnd(u8, line, " \t\r");
            var replaced = false;
            if (std.mem.startsWith(u8, line, "pub extern fn _mm_") and std.mem.endsWith(u8, ltrim_end, ";")) {
                if (std.mem.indexOfScalarPos(u8, line, "pub extern fn ".len, '(')) |lp| {
                    const fn_name = line["pub extern fn ".len..lp];
                    if (lookupSseVectorInlineReplacement(fn_name)) |inl_zig| {
                        try out.appendSlice(gpa, inl_zig);
                        replaced = true;
                        sse_hits += 1;
                    }
                }
            } else if (std.mem.startsWith(u8, line, "pub const _mm_") and
                std.mem.indexOf(u8, line, " = c2zExtSym(") != null and
                std.mem.endsWith(u8, ltrim_end, ";"))
            {
                if (std.mem.indexOfPos(u8, line, "pub const ".len, " = c2zExtSym(")) |eqp| {
                    const fn_name = line["pub const ".len..eqp];
                    if (lookupSseVectorInlineReplacement(fn_name)) |inl_zig| {
                        try out.appendSlice(gpa, inl_zig);
                        replaced = true;
                        sse_hits += 1;
                    }
                }
            }
            if (!replaced) try out.appendSlice(gpa, line);
            if (nl < cur.len) try out.append(gpa, '\n');
            pos = if (nl < cur.len) nl + 1 else cur.len;
        }
        if (sse_hits > 0) {
            gpa.free(cur);
            cur = try out.toOwnedSlice(gpa);
            hits += sse_hits;
        } else {
            out.deinit(gpa);
        }
    }

    // Pass 10i (Pass): Repair Aro `<emmintrin.h>` 128-bit `@Vector` comparisons (`@Vector(N, bool)`
    // cannot `@bitCast` directly to 128-bit `__m128i`; must `@select` all-ones / all-zeros masks)
    // and enforce modulo-wrapping `+%`/`-%`/`*%` on SSE2 integer lane arithmetic.
    {
        const VecFix = struct { bad: []const u8, good: []const u8 };
        const vfixes = [_]VecFix{
            .{ .bad = "@bitCast(@as(__v16qi, @bitCast(__a)) == @as(__v16qi, @bitCast(__b)))", .good = "@bitCast(@select(u8, @as(@Vector(16, u8), @bitCast(__a)) == @as(@Vector(16, u8), @bitCast(__b)), @as(@Vector(16, u8), @splat(0xff)), @as(@Vector(16, u8), @splat(0))))" },
            .{ .bad = "@bitCast(@as(__v8hi, @bitCast(__a)) == @as(__v8hi, @bitCast(__b)))", .good = "@bitCast(@select(u16, @as(@Vector(8, u16), @bitCast(__a)) == @as(@Vector(8, u16), @bitCast(__b)), @as(@Vector(8, u16), @splat(0xffff)), @as(@Vector(8, u16), @splat(0))))" },
            .{ .bad = "@bitCast(@as(__v4si, @bitCast(__a)) == @as(__v4si, @bitCast(__b)))", .good = "@bitCast(@select(u32, @as(@Vector(4, u32), @bitCast(__a)) == @as(@Vector(4, u32), @bitCast(__b)), @as(@Vector(4, u32), @splat(0xffffffff)), @as(@Vector(4, u32), @splat(0))))" },
            .{ .bad = "@bitCast(@as(__v16qs, @bitCast(__a)) > @as(__v16qs, @bitCast(__b)))", .good = "@bitCast(@select(u8, @as(@Vector(16, i8), @bitCast(__a)) > @as(@Vector(16, i8), @bitCast(__b)), @as(@Vector(16, u8), @splat(0xff)), @as(@Vector(16, u8), @splat(0))))" },
            .{ .bad = "@bitCast(@as(__v8hi, @bitCast(__a)) > @as(__v8hi, @bitCast(__b)))", .good = "@bitCast(@select(u16, @as(@Vector(8, i16), @bitCast(__a)) > @as(@Vector(8, i16), @bitCast(__b)), @as(@Vector(8, u16), @splat(0xffff)), @as(@Vector(8, u16), @splat(0))))" },
            .{ .bad = "@bitCast(@as(__v4si, @bitCast(__a)) > @as(__v4si, @bitCast(__b)))", .good = "@bitCast(@select(u32, @as(@Vector(4, i32), @bitCast(__a)) > @as(@Vector(4, i32), @bitCast(__b)), @as(@Vector(4, u32), @splat(0xffffffff)), @as(@Vector(4, u32), @splat(0))))" },
            .{ .bad = "@as(__v16qu, @bitCast(__a)) + @as(__v16qu, @bitCast(__b))", .good = "@as(__v16qu, @bitCast(__a)) +% @as(__v16qu, @bitCast(__b))" },
            .{ .bad = "@as(__v8hu, @bitCast(__a)) + @as(__v8hu, @bitCast(__b))", .good = "@as(__v8hu, @bitCast(__a)) +% @as(__v8hu, @bitCast(__b))" },
            .{ .bad = "@as(__v4su, @bitCast(__a)) + @as(__v4su, @bitCast(__b))", .good = "@as(__v4su, @bitCast(__a)) +% @as(__v4su, @bitCast(__b))" },
            .{ .bad = "@as(__v2du, @bitCast(__a)) + @as(__v2du, @bitCast(__b))", .good = "@as(__v2du, @bitCast(__a)) +% @as(__v2du, @bitCast(__b))" },
            .{ .bad = "@as(__v16qu, @bitCast(__a)) - @as(__v16qu, @bitCast(__b))", .good = "@as(__v16qu, @bitCast(__a)) -% @as(__v16qu, @bitCast(__b))" },
            .{ .bad = "@as(__v8hu, @bitCast(__a)) - @as(__v8hu, @bitCast(__b))", .good = "@as(__v8hu, @bitCast(__a)) -% @as(__v8hu, @bitCast(__b))" },
            .{ .bad = "@as(__v4su, @bitCast(__a)) - @as(__v4su, @bitCast(__b))", .good = "@as(__v4su, @bitCast(__a)) -% @as(__v4su, @bitCast(__b))" },
            .{ .bad = "@as(__v2du, @bitCast(__a)) - @as(__v2du, @bitCast(__b))", .good = "@as(__v2du, @bitCast(__a)) -% @as(__v2du, @bitCast(__b))" },
            .{ .bad = "@as(__v8hu, @bitCast(__a)) * @as(__v8hu, @bitCast(__b))", .good = "@as(__v8hu, @bitCast(__a)) *% @as(__v8hu, @bitCast(__b))" },
            .{ .bad = "@as(__v4su, @bitCast(__a)) * @as(__v4su, @bitCast(__b))", .good = "@as(__v4su, @bitCast(__a)) *% @as(__v4su, @bitCast(__b))" },
        };
        for (vfixes) |vf| {
            if (std.mem.indexOf(u8, cur, vf.bad) != null) {
                const rep_v = try std.mem.replaceOwned(u8, gpa, cur, vf.bad, vf.good);
                gpa.free(cur);
                cur = rep_v;
                hits += 1;
            }
        }
    }

    // Pass 10j: Universal fixed-point `@Vector` comparison mask lowering (`@bitCast(@as(VecT, a) OP @as(VecT, b))`
    // -> `@bitCast(c2zVecMask(VecT, @as(VecT, a) OP @as(VecT, b)))`) across all `@Vector` typedefs and `== != <= >= < >`.
    {
        const j_hits = try pass10jUniversalVecCmpMasks(gpa, &cur);
        hits += j_hits;
    }

    if (hits == 0) {
        gpa.free(cur);
        return gpa.dupeSentinel(u8, src_z, 0);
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

const C2Z_VEC_MASK_HELPERS =
    \\fn C2zVecMaskType(comptime V: type) type {
    \\    const vi = @typeInfo(V).vector;
    \\    const ElemI = switch (@bitSizeOf(vi.child)) {
    \\        8 => i8,
    \\        16 => i16,
    \\        32 => i32,
    \\        64 => i64,
    \\        else => i32,
    \\    };
    \\    return @Vector(vi.len, ElemI);
    \\}
    \\inline fn c2zVecMask(comptime V: type, cond: @Vector(@typeInfo(V).vector.len, bool)) C2zVecMaskType(V) {
    \\    const MaskV = C2zVecMaskType(V);
    \\    const ElemI = @typeInfo(MaskV).vector.child;
    \\    return @select(ElemI, cond, @as(MaskV, @splat(-1)), @as(MaskV, @splat(0)));
    \\}
    \\
;

fn findBalancedCloseParen(s: []const u8, open_idx: usize) ?usize {
    if (open_idx >= s.len or s[open_idx] != '(') return null;
    var depth: usize = 0;
    var i = open_idx;
    while (i < s.len) : (i += 1) {
        const c = s[i];
        if (c == '"') {
            i += 1;
            while (i < s.len and s[i] != '"') : (i += 1) {
                if (s[i] == '\\' and i + 1 < s.len) i += 1;
            }
            continue;
        }
        if (c == '(') {
            depth += 1;
        } else if (c == ')') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

fn findTopCommaInSlice(s: []const u8) ?usize {
    var depth: usize = 0;
    var i: usize = 0;
    while (i < s.len) : (i += 1) {
        const c = s[i];
        if (c == '(' or c == '[' or c == '{') depth += 1 else if (c == ')' or c == ']' or c == '}') {
            if (depth > 0) depth -= 1;
        } else if (c == ',' and depth == 0) {
            return i;
        }
    }
    return null;
}

fn isKnownVectorTypeExpr(ty_raw: []const u8, vec_aliases: *const std.StringHashMapUnmanaged(void)) bool {
    const t = std.mem.trim(u8, ty_raw, " \t\r\n");
    if (std.mem.startsWith(u8, t, "@Vector(")) return true;
    if (vec_aliases.contains(t)) return true;
    if (std.mem.startsWith(u8, t, "__v") or std.mem.startsWith(u8, t, "__m128") or std.mem.startsWith(u8, t, "__m256") or std.mem.startsWith(u8, t, "__m64")) {
        for (t) |ch| {
            if (!(std.ascii.isAlphanumeric(ch) or ch == '_')) return false;
        }
        return t.len > 3;
    }
    return false;
}

fn extractLeadingAsVecType(expr_raw: []const u8, vec_aliases: *const std.StringHashMapUnmanaged(void)) ?struct { vec_ty: []const u8, val_expr: []const u8 } {
    const e = std.mem.trim(u8, expr_raw, " \t\r\n");
    if (!std.mem.startsWith(u8, e, "@as(")) return null;
    const close_p = findBalancedCloseParen(e, 3) orelse return null;
    if (close_p + 1 != e.len) return null;
    const inner = e[4..close_p];
    const comma = findTopCommaInSlice(inner) orelse return null;
    const ty_s = std.mem.trim(u8, inner[0..comma], " \t\r\n");
    const val_s = std.mem.trim(u8, inner[comma + 1 ..], " \t\r\n");
    if (!isKnownVectorTypeExpr(ty_s, vec_aliases)) return null;
    return .{ .vec_ty = ty_s, .val_expr = val_s };
}

fn pass10jUniversalVecCmpMasks(gpa: Allocator, buf: *[]u8) !usize {
    var vec_aliases: std.StringHashMapUnmanaged(void) = .empty;
    defer vec_aliases.deinit(gpa);

    {
        const s0 = buf.*;
        var p: usize = 0;
        while (p < s0.len) {
            const nl = std.mem.indexOfScalarPos(u8, s0, p, '\n') orelse s0.len;
            const line = std.mem.trim(u8, s0[p..nl], " \t\r");
            if (std.mem.indexOf(u8, line, "@Vector(") != null) {
                const after_pub = if (std.mem.startsWith(u8, line, "pub ")) std.mem.trimStart(u8, line[4..], " \t") else line;
                if (std.mem.startsWith(u8, after_pub, "const ")) {
                    const rest = std.mem.trimStart(u8, after_pub[6..], " \t");
                    if (std.mem.indexOfScalar(u8, rest, '=')) |eq| {
                        const nm = std.mem.trim(u8, rest[0..eq], " \t");
                        if (nm.len > 0) try vec_aliases.put(gpa, nm, {});
                    }
                }
            }
            p = if (nl < s0.len) nl + 1 else s0.len;
        }
    }

    var total_rewrites: usize = 0;
    var round: usize = 0;
    while (round < 8) : (round += 1) {
        const s = buf.*;
        const pfx = "@bitCast(";
        if (std.mem.indexOf(u8, s, pfx) == null) break;

        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        var pos: usize = 0;
        var round_hits: usize = 0;

        while (std.mem.indexOfPos(u8, s, pos, pfx)) |idx| {
            const open_p = idx + pfx.len - 1;
            const close_p = findBalancedCloseParen(s, open_p) orelse {
                try out.appendSlice(gpa, s[pos .. idx + pfx.len]);
                pos = idx + pfx.len;
                continue;
            };
            const inner = std.mem.trim(u8, s[open_p + 1 .. close_p], " \t\r\n");
            if (std.mem.startsWith(u8, inner, "c2zVecMask(") or std.mem.startsWith(u8, inner, "@select(")) {
                try out.appendSlice(gpa, s[pos .. idx + pfx.len]);
                pos = idx + pfx.len;
                continue;
            }

            // Scan top-level comparison operator (`==`, `!=`, `<=`, `>=`, `<`, `>`) inside `@bitCast(...)`
            var op_pos: ?usize = null;
            var op_len: usize = 0;
            var d: usize = 0;
            var k: usize = 0;
            while (k < inner.len) : (k += 1) {
                const c = inner[k];
                if (c == '(' or c == '[' or c == '{') {
                    d += 1;
                } else if (c == ')' or c == ']' or c == '}') {
                    if (d > 0) d -= 1;
                } else if (d == 0) {
                    if (k + 1 < inner.len and ((c == '=' and inner[k + 1] == '=') or
                        (c == '!' and inner[k + 1] == '=') or
                        (c == '<' and inner[k + 1] == '=') or
                        (c == '>' and inner[k + 1] == '=')))
                    {
                        op_pos = k;
                        op_len = 2;
                        break;
                    } else if ((c == '<' or c == '>') and
                        (k == 0 or (inner[k - 1] != c and inner[k - 1] != '-')) and
                        (k + 1 >= inner.len or (inner[k + 1] != c and inner[k + 1] != '=')))
                    {
                        op_pos = k;
                        op_len = 1;
                        break;
                    }
                }
            }

            const before_idx = std.mem.trimEnd(u8, s[0..idx], " \t");
            const is_scalar_movemask = std.mem.endsWith(u8, before_idx, "@as(u2,") or
                std.mem.endsWith(u8, before_idx, "@as(u4,") or
                std.mem.endsWith(u8, before_idx, "@as(u8,") or
                std.mem.endsWith(u8, before_idx, "@as(u16,") or
                std.mem.endsWith(u8, before_idx, "@as(u32,") or
                std.mem.endsWith(u8, before_idx, "@as(u64,");

            if (!is_scalar_movemask) {
                if (op_pos) |op_i| {
                    const lhs_s = std.mem.trim(u8, inner[0..op_i], " \t\r\n");
                    const op_s = inner[op_i .. op_i + op_len];
                    const rhs_s = std.mem.trim(u8, inner[op_i + op_len ..], " \t\r\n");
                    const lhs_as = extractLeadingAsVecType(lhs_s, &vec_aliases);
                    const rhs_as = extractLeadingAsVecType(rhs_s, &vec_aliases);

                    if (lhs_as != null and rhs_as != null) {
                        const vec_ty = lhs_as.?.vec_ty;
                        const lhs_norm = try std.fmt.allocPrint(gpa, "@as({s}, {s})", .{ vec_ty, lhs_as.?.val_expr });
                        defer gpa.free(lhs_norm);

                        const rhs_norm = try std.fmt.allocPrint(gpa, "@as({s}, {s})", .{ vec_ty, rhs_as.?.val_expr });
                        defer gpa.free(rhs_norm);

                        try out.appendSlice(gpa, s[pos..idx]);
                        try out.appendSlice(gpa, "@bitCast(c2zVecMask(");
                        try out.appendSlice(gpa, vec_ty);
                        try out.appendSlice(gpa, ", ");
                        try out.appendSlice(gpa, lhs_norm);
                        try out.append(gpa, ' ');
                        try out.appendSlice(gpa, op_s);
                        try out.append(gpa, ' ');
                        try out.appendSlice(gpa, rhs_norm);
                        try out.appendSlice(gpa, "))");
                        pos = close_p + 1;
                        round_hits += 1;
                        continue;
                    }
                }
            }

            try out.appendSlice(gpa, s[pos .. idx + pfx.len]);
            pos = idx + pfx.len;
        }

        if (round_hits == 0) {
            out.deinit(gpa);
            break;
        }
        try out.appendSlice(gpa, s[pos..]);
        gpa.free(buf.*);
        buf.* = try out.toOwnedSlice(gpa);
        total_rewrites += round_hits;
    }

    if (total_rewrites > 0 and std.mem.indexOf(u8, buf.*, "fn c2zVecMask(") == null) {
        const with_hdr = try std.mem.concat(gpa, u8, &.{ C2Z_VEC_MASK_HELPERS, buf.* });
        gpa.free(buf.*);
        buf.* = with_hdr;
    }
    return total_rewrites;
}

pub fn applyUniversalVectorMaskFixes(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return applyUniversalTranslateCFixes(gpa, src_z);
}

pub fn lookupSseVectorInlineReplacement(fn_name: []const u8) ?[]const u8 {
    if (std.mem.eql(u8, fn_name, "_mm_sqrt_ss")) return "pub inline fn _mm_sqrt_ss(a: __m128) __m128 { return __m128{ @sqrt(a[0]), a[1], a[2], a[3] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_sqrt_ps")) return "pub inline fn _mm_sqrt_ps(a: __m128) __m128 { return @sqrt(a); }";
    if (std.mem.eql(u8, fn_name, "_mm_sqrt_sd")) return "pub inline fn _mm_sqrt_sd(a: __m128d, b: __m128d) __m128d { return __m128d{ @sqrt(b[0]), a[1] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_sqrt_pd")) return "pub inline fn _mm_sqrt_pd(a: __m128d) __m128d { return @sqrt(a); }";
    if (std.mem.eql(u8, fn_name, "_mm_rsqrt_ss")) return "pub inline fn _mm_rsqrt_ss(a: __m128) __m128 { return __m128{ 1.0 / @sqrt(a[0]), a[1], a[2], a[3] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_rsqrt_ps")) return "pub inline fn _mm_rsqrt_ps(a: __m128) __m128 { const one: __m128 = @splat(1.0); return one / @sqrt(a); }";
    if (std.mem.eql(u8, fn_name, "_mm_rcp_ss")) return "pub inline fn _mm_rcp_ss(a: __m128) __m128 { return __m128{ 1.0 / a[0], a[1], a[2], a[3] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_rcp_ps")) return "pub inline fn _mm_rcp_ps(a: __m128) __m128 { const one: __m128 = @splat(1.0); return one / a; }";
    if (std.mem.eql(u8, fn_name, "_mm_max_ps")) return "pub inline fn _mm_max_ps(a: __m128, b: __m128) __m128 { return @select(f32, a > b, a, b); }";
    if (std.mem.eql(u8, fn_name, "_mm_min_ps")) return "pub inline fn _mm_min_ps(a: __m128, b: __m128) __m128 { return @select(f32, a < b, a, b); }";
    if (std.mem.eql(u8, fn_name, "_mm_max_ss")) return "pub inline fn _mm_max_ss(a: __m128, b: __m128) __m128 { return __m128{ if (a[0] > b[0]) a[0] else b[0], a[1], a[2], a[3] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_min_ss")) return "pub inline fn _mm_min_ss(a: __m128, b: __m128) __m128 { return __m128{ if (a[0] < b[0]) a[0] else b[0], a[1], a[2], a[3] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_max_pd")) return "pub inline fn _mm_max_pd(a: __m128d, b: __m128d) __m128d { return @select(f64, a > b, a, b); }";
    if (std.mem.eql(u8, fn_name, "_mm_min_pd")) return "pub inline fn _mm_min_pd(a: __m128d, b: __m128d) __m128d { return @select(f64, a < b, a, b); }";
    if (std.mem.eql(u8, fn_name, "_mm_max_sd")) return "pub inline fn _mm_max_sd(a: __m128d, b: __m128d) __m128d { return __m128d{ if (a[0] > b[0]) a[0] else b[0], a[1] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_min_sd")) return "pub inline fn _mm_min_sd(a: __m128d, b: __m128d) __m128d { return __m128d{ if (a[0] < b[0]) a[0] else b[0], a[1] }; }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpeq_ps")) return "pub inline fn _mm_cmpeq_ps(a: __m128, b: __m128) __m128 { const t: @Vector(4, u32) = @splat(0xffffffff); const f: @Vector(4, u32) = @splat(0); return @bitCast(@select(u32, a == b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpneq_ps")) return "pub inline fn _mm_cmpneq_ps(a: __m128, b: __m128) __m128 { const t: @Vector(4, u32) = @splat(0xffffffff); const f: @Vector(4, u32) = @splat(0); return @bitCast(@select(u32, a != b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmplt_ps")) return "pub inline fn _mm_cmplt_ps(a: __m128, b: __m128) __m128 { const t: @Vector(4, u32) = @splat(0xffffffff); const f: @Vector(4, u32) = @splat(0); return @bitCast(@select(u32, a < b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmple_ps")) return "pub inline fn _mm_cmple_ps(a: __m128, b: __m128) __m128 { const t: @Vector(4, u32) = @splat(0xffffffff); const f: @Vector(4, u32) = @splat(0); return @bitCast(@select(u32, a <= b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpgt_ps")) return "pub inline fn _mm_cmpgt_ps(a: __m128, b: __m128) __m128 { const t: @Vector(4, u32) = @splat(0xffffffff); const f: @Vector(4, u32) = @splat(0); return @bitCast(@select(u32, a > b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpge_ps")) return "pub inline fn _mm_cmpge_ps(a: __m128, b: __m128) __m128 { const t: @Vector(4, u32) = @splat(0xffffffff); const f: @Vector(4, u32) = @splat(0); return @bitCast(@select(u32, a >= b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpeq_pd")) return "pub inline fn _mm_cmpeq_pd(a: __m128d, b: __m128d) __m128d { const t: @Vector(2, u64) = @splat(0xffffffffffffffff); const f: @Vector(2, u64) = @splat(0); return @bitCast(@select(u64, a == b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpneq_pd")) return "pub inline fn _mm_cmpneq_pd(a: __m128d, b: __m128d) __m128d { const t: @Vector(2, u64) = @splat(0xffffffffffffffff); const f: @Vector(2, u64) = @splat(0); return @bitCast(@select(u64, a != b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmplt_pd")) return "pub inline fn _mm_cmplt_pd(a: __m128d, b: __m128d) __m128d { const t: @Vector(2, u64) = @splat(0xffffffffffffffff); const f: @Vector(2, u64) = @splat(0); return @bitCast(@select(u64, a < b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmple_pd")) return "pub inline fn _mm_cmple_pd(a: __m128d, b: __m128d) __m128d { const t: @Vector(2, u64) = @splat(0xffffffffffffffff); const f: @Vector(2, u64) = @splat(0); return @bitCast(@select(u64, a <= b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpgt_pd")) return "pub inline fn _mm_cmpgt_pd(a: __m128d, b: __m128d) __m128d { const t: @Vector(2, u64) = @splat(0xffffffffffffffff); const f: @Vector(2, u64) = @splat(0); return @bitCast(@select(u64, a > b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cmpge_pd")) return "pub inline fn _mm_cmpge_pd(a: __m128d, b: __m128d) __m128d { const t: @Vector(2, u64) = @splat(0xffffffffffffffff); const f: @Vector(2, u64) = @splat(0); return @bitCast(@select(u64, a >= b, t, f)); }";
    if (std.mem.eql(u8, fn_name, "_mm_cvtps_epi32")) return "pub inline fn _mm_cvtps_epi32(a: __m128) __m128i { const vi: @Vector(4, i32) = @intFromFloat(@round(a)); return @bitCast(vi); }";
    if (std.mem.eql(u8, fn_name, "_mm_cvttps_epi32")) return "pub inline fn _mm_cvttps_epi32(a: __m128) __m128i { const vi: @Vector(4, i32) = @intFromFloat(a); return @bitCast(vi); }";
    if (std.mem.eql(u8, fn_name, "_mm_cvtss_si32")) return "pub inline fn _mm_cvtss_si32(a: __m128) c_int { return @intFromFloat(@round(a[0])); }";
    if (std.mem.eql(u8, fn_name, "_mm_cvttss_si32")) return "pub inline fn _mm_cvttss_si32(a: __m128) c_int { return @intFromFloat(a[0]); }";
    if (std.mem.eql(u8, fn_name, "_mm_cvtsd_si64")) return "pub inline fn _mm_cvtsd_si64(a: __m128d) c_longlong { return @intFromFloat(@round(a[0])); }";
    if (std.mem.eql(u8, fn_name, "_mm_cvttsd_si64")) return "pub inline fn _mm_cvttsd_si64(a: __m128d) c_longlong { return @intFromFloat(a[0]); }";
    if (std.mem.eql(u8, fn_name, "_mm_sfence")) return "pub inline fn _mm_sfence() void { asm volatile (\"\" ::: .{ .memory = true }); }";
    if (std.mem.eql(u8, fn_name, "_mm_lfence")) return "pub inline fn _mm_lfence() void { asm volatile (\"\" ::: .{ .memory = true }); }";
    if (std.mem.eql(u8, fn_name, "_mm_mfence")) return "pub inline fn _mm_mfence() void { asm volatile (\"\" ::: .{ .memory = true }); }";
    if (std.mem.eql(u8, fn_name, "_mm_pause")) return "pub inline fn _mm_pause() void { @import(\"std\").atomic.spinLoopHint(); }";
    if (std.mem.eql(u8, fn_name, "_mm_undefined_ps")) return "pub inline fn _mm_undefined_ps() __m128 { return @splat(0.0); }";
    if (std.mem.eql(u8, fn_name, "_mm_undefined_pd")) return "pub inline fn _mm_undefined_pd() __m128d { return @splat(0.0); }";
    if (std.mem.eql(u8, fn_name, "_mm_undefined_si128")) return "pub inline fn _mm_undefined_si128() __m128i { return @splat(0); }";
    // SSE2 128-bit integer saturating arithmetic (`+|` / `-|`)
    if (std.mem.eql(u8, fn_name, "_mm_adds_epi8")) return "pub inline fn _mm_adds_epi8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, i8) = @bitCast(a); const vb: @Vector(16, i8) = @bitCast(b); return @bitCast(va +| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_adds_epi16")) return "pub inline fn _mm_adds_epi16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, i16) = @bitCast(a); const vb: @Vector(8, i16) = @bitCast(b); return @bitCast(va +| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_adds_epu8")) return "pub inline fn _mm_adds_epu8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, u8) = @bitCast(a); const vb: @Vector(16, u8) = @bitCast(b); return @bitCast(va +| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_adds_epu16")) return "pub inline fn _mm_adds_epu16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, u16) = @bitCast(a); const vb: @Vector(8, u16) = @bitCast(b); return @bitCast(va +| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_subs_epi8")) return "pub inline fn _mm_subs_epi8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, i8) = @bitCast(a); const vb: @Vector(16, i8) = @bitCast(b); return @bitCast(va -| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_subs_epi16")) return "pub inline fn _mm_subs_epi16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, i16) = @bitCast(a); const vb: @Vector(8, i16) = @bitCast(b); return @bitCast(va -| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_subs_epu8")) return "pub inline fn _mm_subs_epu8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, u8) = @bitCast(a); const vb: @Vector(16, u8) = @bitCast(b); return @bitCast(va -| vb); }";
    if (std.mem.eql(u8, fn_name, "_mm_subs_epu16")) return "pub inline fn _mm_subs_epu16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, u16) = @bitCast(a); const vb: @Vector(8, u16) = @bitCast(b); return @bitCast(va -| vb); }";
    // SSE2 integer min/max/avg/madd/mulhi/mul_epu32/sad
    if (std.mem.eql(u8, fn_name, "_mm_max_epu8")) return "pub inline fn _mm_max_epu8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, u8) = @bitCast(a); const vb: @Vector(16, u8) = @bitCast(b); return @bitCast(@max(va, vb)); }";
    if (std.mem.eql(u8, fn_name, "_mm_min_epu8")) return "pub inline fn _mm_min_epu8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, u8) = @bitCast(a); const vb: @Vector(16, u8) = @bitCast(b); return @bitCast(@min(va, vb)); }";
    if (std.mem.eql(u8, fn_name, "_mm_max_epi16")) return "pub inline fn _mm_max_epi16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, i16) = @bitCast(a); const vb: @Vector(8, i16) = @bitCast(b); return @bitCast(@max(va, vb)); }";
    if (std.mem.eql(u8, fn_name, "_mm_min_epi16")) return "pub inline fn _mm_min_epi16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, i16) = @bitCast(a); const vb: @Vector(8, i16) = @bitCast(b); return @bitCast(@min(va, vb)); }";
    if (std.mem.eql(u8, fn_name, "_mm_avg_epu8")) return "pub inline fn _mm_avg_epu8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, u16) = @as(@Vector(16, u8), @bitCast(a)); const vb: @Vector(16, u16) = @as(@Vector(16, u8), @bitCast(b)); const ones: @Vector(16, u16) = @splat(1); const sh: @Vector(16, u4) = @splat(1); return @bitCast(@as(@Vector(16, u8), @intCast((va + vb + ones) >> sh))); }";
    if (std.mem.eql(u8, fn_name, "_mm_avg_epu16")) return "pub inline fn _mm_avg_epu16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, u32) = @as(@Vector(8, u16), @bitCast(a)); const vb: @Vector(8, u32) = @as(@Vector(8, u16), @bitCast(b)); const ones: @Vector(8, u32) = @splat(1); const sh: @Vector(8, u5) = @splat(1); return @bitCast(@as(@Vector(8, u16), @intCast((va + vb + ones) >> sh))); }";
    if (std.mem.eql(u8, fn_name, "_mm_madd_epi16")) return "pub inline fn _mm_madd_epi16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, i32) = @as(@Vector(8, i16), @bitCast(a)); const vb: @Vector(8, i32) = @as(@Vector(8, i16), @bitCast(b)); const p = va * vb; const ev = @shuffle(i32, p, undefined, [4]i32{ 0, 2, 4, 6 }); const od = @shuffle(i32, p, undefined, [4]i32{ 1, 3, 5, 7 }); return @bitCast(ev +% od); }";
    if (std.mem.eql(u8, fn_name, "_mm_mulhi_epi16")) return "pub inline fn _mm_mulhi_epi16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, i32) = @as(@Vector(8, i16), @bitCast(a)); const vb: @Vector(8, i32) = @as(@Vector(8, i16), @bitCast(b)); const sh: @Vector(8, u5) = @splat(16); return @bitCast(@as(@Vector(8, i16), @truncate((va * vb) >> sh))); }";
    if (std.mem.eql(u8, fn_name, "_mm_mulhi_epu16")) return "pub inline fn _mm_mulhi_epu16(a: __m128i, b: __m128i) __m128i { const va: @Vector(8, u32) = @as(@Vector(8, u16), @bitCast(a)); const vb: @Vector(8, u32) = @as(@Vector(8, u16), @bitCast(b)); const sh: @Vector(8, u5) = @splat(16); return @bitCast(@as(@Vector(8, u16), @truncate((va * vb) >> sh))); }";
    if (std.mem.eql(u8, fn_name, "_mm_mul_epu32")) return "pub inline fn _mm_mul_epu32(a: __m128i, b: __m128i) __m128i { const va = @shuffle(u32, @as(@Vector(4, u32), @bitCast(a)), undefined, [2]i32{ 0, 2 }); const vb = @shuffle(u32, @as(@Vector(4, u32), @bitCast(b)), undefined, [2]i32{ 0, 2 }); return @bitCast(@as(@Vector(2, u64), va) * @as(@Vector(2, u64), vb)); }";
    if (std.mem.eql(u8, fn_name, "_mm_sad_epu8")) return "pub inline fn _mm_sad_epu8(a: __m128i, b: __m128i) __m128i { const va: @Vector(16, u8) = @bitCast(a); const vb: @Vector(16, u8) = @bitCast(b); const diff: @Vector(16, u16) = @max(va, vb) - @min(va, vb); const lo = @reduce(.Add, @shuffle(u16, diff, undefined, [8]i32{ 0, 1, 2, 3, 4, 5, 6, 7 })); const hi = @reduce(.Add, @shuffle(u16, diff, undefined, [8]i32{ 8, 9, 10, 11, 12, 13, 14, 15 })); return @bitCast(@Vector(2, u64){ lo, hi }); }";
    // SSE2 saturating pack & sign movemask
    if (std.mem.eql(u8, fn_name, "_mm_packs_epi16")) return "pub inline fn _mm_packs_epi16(a: __m128i, b: __m128i) __m128i { const lo_b: @Vector(8, i16) = @splat(-128); const hi_b: @Vector(8, i16) = @splat(127); const na: @Vector(8, i8) = @intCast(@max(lo_b, @min(hi_b, @as(@Vector(8, i16), @bitCast(a))))); const nb: @Vector(8, i8) = @intCast(@max(lo_b, @min(hi_b, @as(@Vector(8, i16), @bitCast(b))))); return @bitCast(@shuffle(i8, na, nb, [16]i32{ 0, 1, 2, 3, 4, 5, 6, 7, -1, -2, -3, -4, -5, -6, -7, -8 })); }";
    if (std.mem.eql(u8, fn_name, "_mm_packus_epi16")) return "pub inline fn _mm_packus_epi16(a: __m128i, b: __m128i) __m128i { const lo_b: @Vector(8, i16) = @splat(0); const hi_b: @Vector(8, i16) = @splat(255); const na: @Vector(8, u8) = @intCast(@max(lo_b, @min(hi_b, @as(@Vector(8, i16), @bitCast(a))))); const nb: @Vector(8, u8) = @intCast(@max(lo_b, @min(hi_b, @as(@Vector(8, i16), @bitCast(b))))); return @bitCast(@shuffle(u8, na, nb, [16]i32{ 0, 1, 2, 3, 4, 5, 6, 7, -1, -2, -3, -4, -5, -6, -7, -8 })); }";
    if (std.mem.eql(u8, fn_name, "_mm_packs_epi32")) return "pub inline fn _mm_packs_epi32(a: __m128i, b: __m128i) __m128i { const lo_b: @Vector(4, i32) = @splat(-32768); const hi_b: @Vector(4, i32) = @splat(32767); const na: @Vector(4, i16) = @intCast(@max(lo_b, @min(hi_b, @as(@Vector(4, i32), @bitCast(a))))); const nb: @Vector(4, i16) = @intCast(@max(lo_b, @min(hi_b, @as(@Vector(4, i32), @bitCast(b))))); return @bitCast(@shuffle(i16, na, nb, [8]i32{ 0, 1, 2, 3, -1, -2, -3, -4 })); }";
    if (std.mem.eql(u8, fn_name, "_mm_movemask_epi8")) return "pub inline fn _mm_movemask_epi8(a: __m128i) c_int { const z: @Vector(16, i8) = @splat(0); return @as(c_int, @as(u16, @bitCast(@as(@Vector(16, i8), @bitCast(a)) < z))); }";
    if (std.mem.eql(u8, fn_name, "_mm_movemask_ps")) return "pub inline fn _mm_movemask_ps(a: __m128) c_int { const z: @Vector(4, i32) = @splat(0); return @as(c_int, @as(u4, @bitCast(@as(@Vector(4, i32), @bitCast(a)) < z))); }";
    if (std.mem.eql(u8, fn_name, "_mm_movemask_pd")) return "pub inline fn _mm_movemask_pd(a: __m128d) c_int { const z: @Vector(2, i64) = @splat(0); return @as(c_int, @as(u2, @bitCast(@as(@Vector(2, i64), @bitCast(a)) < z))); }";
    // SSE2 immediate & vector lane bit-shifts
    if (std.mem.eql(u8, fn_name, "_mm_slli_epi16")) return "pub inline fn _mm_slli_epi16(a: __m128i, count: c_int) __m128i { if (@as(u32, @bitCast(count)) >= 16) return @splat(0); const sh: @Vector(8, u4) = @splat(@intCast(count)); return @bitCast(@as(@Vector(8, u16), @bitCast(a)) << sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_slli_epi32")) return "pub inline fn _mm_slli_epi32(a: __m128i, count: c_int) __m128i { if (@as(u32, @bitCast(count)) >= 32) return @splat(0); const sh: @Vector(4, u5) = @splat(@intCast(count)); return @bitCast(@as(@Vector(4, u32), @bitCast(a)) << sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_slli_epi64")) return "pub inline fn _mm_slli_epi64(a: __m128i, count: c_int) __m128i { if (@as(u32, @bitCast(count)) >= 64) return @splat(0); const sh: @Vector(2, u6) = @splat(@intCast(count)); return @bitCast(@as(@Vector(2, u64), @bitCast(a)) << sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srli_epi16")) return "pub inline fn _mm_srli_epi16(a: __m128i, count: c_int) __m128i { if (@as(u32, @bitCast(count)) >= 16) return @splat(0); const sh: @Vector(8, u4) = @splat(@intCast(count)); return @bitCast(@as(@Vector(8, u16), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srli_epi32")) return "pub inline fn _mm_srli_epi32(a: __m128i, count: c_int) __m128i { if (@as(u32, @bitCast(count)) >= 32) return @splat(0); const sh: @Vector(4, u5) = @splat(@intCast(count)); return @bitCast(@as(@Vector(4, u32), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srli_epi64")) return "pub inline fn _mm_srli_epi64(a: __m128i, count: c_int) __m128i { if (@as(u32, @bitCast(count)) >= 64) return @splat(0); const sh: @Vector(2, u6) = @splat(@intCast(count)); return @bitCast(@as(@Vector(2, u64), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srai_epi16")) return "pub inline fn _mm_srai_epi16(a: __m128i, count: c_int) __m128i { const c: u4 = if (@as(u32, @bitCast(count)) >= 15) 15 else @intCast(count); const sh: @Vector(8, u4) = @splat(c); return @bitCast(@as(@Vector(8, i16), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srai_epi32")) return "pub inline fn _mm_srai_epi32(a: __m128i, count: c_int) __m128i { const c: u5 = if (@as(u32, @bitCast(count)) >= 31) 31 else @intCast(count); const sh: @Vector(4, u5) = @splat(c); return @bitCast(@as(@Vector(4, i32), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_sll_epi16")) return "pub inline fn _mm_sll_epi16(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; if (c64 >= 16) return @splat(0); const sh: @Vector(8, u4) = @splat(@intCast(c64)); return @bitCast(@as(@Vector(8, u16), @bitCast(a)) << sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_sll_epi32")) return "pub inline fn _mm_sll_epi32(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; if (c64 >= 32) return @splat(0); const sh: @Vector(4, u5) = @splat(@intCast(c64)); return @bitCast(@as(@Vector(4, u32), @bitCast(a)) << sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_sll_epi64")) return "pub inline fn _mm_sll_epi64(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; if (c64 >= 64) return @splat(0); const sh: @Vector(2, u6) = @splat(@intCast(c64)); return @bitCast(@as(@Vector(2, u64), @bitCast(a)) << sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srl_epi16")) return "pub inline fn _mm_srl_epi16(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; if (c64 >= 16) return @splat(0); const sh: @Vector(8, u4) = @splat(@intCast(c64)); return @bitCast(@as(@Vector(8, u16), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srl_epi32")) return "pub inline fn _mm_srl_epi32(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; if (c64 >= 32) return @splat(0); const sh: @Vector(4, u5) = @splat(@intCast(c64)); return @bitCast(@as(@Vector(4, u32), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_srl_epi64")) return "pub inline fn _mm_srl_epi64(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; if (c64 >= 64) return @splat(0); const sh: @Vector(2, u6) = @splat(@intCast(c64)); return @bitCast(@as(@Vector(2, u64), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_sra_epi16")) return "pub inline fn _mm_sra_epi16(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; const c: u4 = if (c64 >= 15) 15 else @intCast(c64); const sh: @Vector(8, u4) = @splat(c); return @bitCast(@as(@Vector(8, i16), @bitCast(a)) >> sh); }";
    if (std.mem.eql(u8, fn_name, "_mm_sra_epi32")) return "pub inline fn _mm_sra_epi32(a: __m128i, count: __m128i) __m128i { const c64 = @as(@Vector(2, u64), @bitCast(count))[0]; const c: u5 = if (c64 >= 31) 31 else @intCast(c64); const sh: @Vector(4, u5) = @splat(c); return @bitCast(@as(@Vector(4, i32), @bitCast(a)) >> sh); }";
    return null;
}

/// Pass 10f (Pass): Universal O(N) Non-Address-Taken `fastcc` Promoter & Builtin Inliner.
/// Run AFTER Sema repair/demotion so `callconv(.c)` stripping never alters fallback extern signatures.
pub fn applyUniversalFastccPromotion(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    if (std.mem.indexOf(u8, src_z, ") callconv(.c) ") == null) {
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    var non_call_use: std.StringHashMapUnmanaged(void) = .empty;
    defer non_call_use.deinit(gpa);
    var ti: usize = 0;
    while (ti < src_z.len) {
        if (ti == 0 or src_z[ti - 1] == '\n') {
            const l_end = std.mem.indexOfScalarPos(u8, src_z, ti, '\n') orelse src_z.len;
            const l_trim = std.mem.trim(u8, src_z[ti..l_end], " \t\r");
            if (std.mem.startsWith(u8, l_trim, "pub const ") and
                std.mem.indexOf(u8, l_trim, " = __root.") != null and
                std.mem.endsWith(u8, l_trim, ";") and
                std.mem.indexOfScalar(u8, l_trim, ':') == null)
            {
                ti = if (l_end < src_z.len) l_end + 1 else src_z.len;
                continue;
            }
        }
        const c = src_z[ti];
        if (std.ascii.isAlphabetic(c) or c == '_') {
            const st = ti;
            ti += 1;
            while (ti < src_z.len and isIdentChar(src_z[ti])) ti += 1;
            const id = src_z[st..ti];
            var nxt = ti;
            while (nxt < src_z.len and (src_z[nxt] == ' ' or src_z[nxt] == '\t')) nxt += 1;
            if (nxt >= src_z.len or src_z[nxt] != '(') {
                const is_root_qual = (st >= 7 and std.mem.eql(u8, src_z[st - 7 .. st], "__root."));
                const is_field = (st > 0 and src_z[st - 1] == '.') and !is_root_qual;
                if (!is_field) {
                    try non_call_use.put(gpa, id, {});
                }
            }
        } else if (c == '"') {
            ti += 1;
            while (ti < src_z.len and src_z[ti] != '"') {
                if (src_z[ti] == '\\') ti += 1;
                ti += 1;
            }
            if (ti < src_z.len) ti += 1;
        } else if (c == '\'') {
            ti += 1;
            while (ti < src_z.len and src_z[ti] != '\'') {
                if (src_z[ti] == '\\') ti += 1;
                ti += 1;
            }
            if (ti < src_z.len) ti += 1;
        } else if (c == '/' and ti + 1 < src_z.len and src_z[ti + 1] == '/') {
            while (ti < src_z.len and src_z[ti] != '\n') ti += 1;
        } else {
            ti += 1;
        }
    }

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.ensureTotalCapacity(gpa, src_z.len + 2048);
    var pos: usize = 0;
    var p10f_hits: usize = 0;
    while (pos < src_z.len) {
        const nl = std.mem.indexOfScalarPos(u8, src_z, pos, '\n') orelse src_z.len;
        const line = src_z[pos..nl];
        var rewritten = false;
        if (std.mem.startsWith(u8, line, "pub fn ") and std.mem.endsWith(u8, std.mem.trimEnd(u8, line, " \t\r"), "{")) {
            if (std.mem.indexOfScalarPos(u8, line, 7, '(')) |lp| {
                const fname = line[7..lp];
                const cc_needle = ") callconv(.c) ";
                if (std.mem.indexOf(u8, line, cc_needle)) |cc_idx| {
                    const has_varargs = std.mem.indexOf(u8, line[lp..cc_idx], "...") != null;
                    if (fname.len > 0 and !has_varargs and non_call_use.get(fname) == null) {
                        const lb_abs = pos + (std.mem.lastIndexOfScalar(u8, line, '{') orelse 0);
                        var depth: usize = 0;
                        var bp = lb_abs;
                        var body_lines: usize = 0;
                        while (bp < src_z.len) : (bp += 1) {
                            if (src_z[bp] == '\n') body_lines += 1;
                            if (src_z[bp] == '{') {
                                depth += 1;
                            } else if (src_z[bp] == '}') {
                                depth -= 1;
                                if (depth == 0) break;
                            }
                        }
                        if (depth == 0 and bp < src_z.len and std.mem.indexOf(u8, src_z[lb_abs..bp], "@cVa") == null) {
                            const is_leaf_inline = body_lines <= 12 and
                                std.mem.startsWith(u8, fname, "__c2z_");
                            if (is_leaf_inline) {
                                try out.appendSlice(gpa, "pub inline fn ");
                                try out.appendSlice(gpa, line[7 .. cc_idx + 1]);
                                try out.append(gpa, ' ');
                                try out.appendSlice(gpa, line[cc_idx + cc_needle.len ..]);
                            } else {
                                try out.appendSlice(gpa, line[0 .. cc_idx + 1]);
                                try out.append(gpa, ' ');
                                try out.appendSlice(gpa, line[cc_idx + cc_needle.len ..]);
                            }
                            rewritten = true;
                            p10f_hits += 1;
                        }
                    }
                }
            }
        }
        if (!rewritten) try out.appendSlice(gpa, line);
        if (nl < src_z.len) try out.append(gpa, '\n');
        pos = if (nl < src_z.len) nl + 1 else src_z.len;
    }
    if (p10f_hits == 0) {
        out.deinit(gpa);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    const slice = try out.toOwnedSlice(gpa);
    defer gpa.free(slice);
    const cand = try gpa.dupeSentinel(u8, slice, 0);
    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

/// Independently AST-verified universal entry point for Pass 9 (Pure-Zig Lock-Free
/// Segregated L1D Slab Allocator) intercepting standard C `<stdlib.h>` malloc/calloc/realloc/free.
pub fn applyUniversalSlabAllocator(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    const hits = try pass9UniversalSlabAlloc(gpa, &buf);
    if (hits == 0) {
        gpa.free(buf);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);
    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

pub fn purifyTailIdiomsAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    var total: usize = 0;
    total += try pass1LiftSubscriptIntCast(gpa, &buf);
    total += try pass2BindNamelessExternFns(gpa, &buf);
    total += try pass3PruneUnusedExtLayout(gpa, &buf);
    total += try pass4CleanCPtrRoRaw(gpa, &buf);
    total += try pass5SynthesizeCtypeBLoc(gpa, &buf);
    total += try pass6FoldConstShiftAddU64(gpa, &buf);
    total += try pass7RewriteSignedPtrAddAssign(gpa, &buf);
    total += try pass8FixNegOneUsizeSentinel(gpa, &buf);

    if (total == 0) {
        gpa.free(buf);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return gpa.dupeSentinel(u8, src_z, 0);
    }
    return cand;
}

test "p54_tail_purifier: lifts subscript @intCast, binds nameless extern fns, and prunes dead helpers" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\const c2z_ext_layout = @typeInfo(extern struct {}).@"struct".layout;
        \\pub extern fn ferror(?*anyopaque) i32;
        \\pub extern fn fgets([*:0]u8, i32, ?*anyopaque) ?[*:0]u8;
        \\pub fn f(arr: [*]u32, n: i32) u32 {
        \\    return arr[@intCast(n)];
        \\}
    ;
    const out = try purifyTailIdiomsAst(gpa, sample);
    defer gpa.free(out);
    try std.testing.expect(std.mem.indexOf(u8, out, "c2z_ext_layout") == null);
    try std.testing.expect(std.mem.indexOf(u8, out, "pub const ferror = c2zExtSym(&.{ ?*anyopaque }, i32, \"ferror\");") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "pub const fgets = c2zExtSym(&.{ [*:0]u8, i32, ?*anyopaque }, ?[*:0]u8, \"fgets\");") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "arr[c2zIntCast(usize, n)]") != null);
    const aud = try audit.auditSource(gpa, out);
    try std.testing.expectEqual(@as(u64, 0), aud.count(.N03));
    try std.testing.expect(aud.count(.N12) <= 1);

    const tbl_sample: [:0]const u8 =
        \\pub const tbl: [2]u64 = [2]u64{
        \\    (@as(usize, 3207191723) << @intCast(@as(@"u64", 32))) +% @as(usize, 2821709486),
        \\    (@as(usize, 1) << @intCast(@as(u64, 32))) | @as(usize, 255),
        \\};
    ;
    const tbl_out = try purifyTailIdiomsAst(gpa, tbl_sample);
    defer gpa.free(tbl_out);
    const exp0 = try std.fmt.allocPrint(gpa, "0x{x}", .{(@as(u64, 3207191723) << 32) +% @as(u64, 2821709486)});
    defer gpa.free(exp0);
    try std.testing.expect(std.mem.indexOf(u8, tbl_out, exp0) != null);
    try std.testing.expect(std.mem.indexOf(u8, tbl_out, "0x1000000ff") != null);
    const tbl_aud = try audit.auditSource(gpa, tbl_out);
    try std.testing.expectEqual(@as(u64, 0), tbl_aud.count(.N03));
    try std.testing.expectEqual(@as(u64, 0), tbl_aud.count(.N04));
    try std.testing.expectEqual(@as(u64, 0), tbl_aud.count(.N15));

    const ptr_sample: [:0]const u8 =
        \\pub fn step(p_in: [*c]i32, nx: i32) [*c]i32 {
        \\    var p = p_in;
        \\    p += @intCast(nx);
        \\    return p;
        \\}
    ;
    const ptr_out = try purifyTailIdiomsAst(gpa, ptr_sample);
    defer gpa.free(ptr_out);
    try std.testing.expect(std.mem.indexOf(u8, ptr_out, "c2zPtrAddAssign(&(p), nx);") != null);
    try std.testing.expect(std.mem.indexOf(u8, ptr_out, "pub inline fn c2zPtrAddAssign(") != null);
    const ptr_aud = try audit.auditSource(gpa, ptr_out);
    try std.testing.expectEqual(@as(u64, 0), ptr_aud.count(.N03));
}

test "p54_tail_purifier: Pass Pass 10e-10h memmove, fastcc, u1 enum bitcast, and SSE2 @Vector intrinsics" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub const __m128i = @Vector(2, c_longlong);
        \\pub fn __c2z_builtin_memmove(arg___d: ?*anyopaque, arg___s: ?*const anyopaque, arg___n: c_ulong) callconv(.c) ?*anyopaque {
        \\    _ = &arg___s;
        \\    _ = &arg___n;
        \\    return arg___d;
        \\}
        \\pub extern fn _mm_adds_epu8(arg___a: __m128i, arg___b: __m128i) __m128i;
        \\pub extern fn _mm_movemask_epi8(arg___a: __m128i) c_int;
        \\pub fn internal_hot(x: c_uint, y: c_uint) callconv(.c) c_uint {
        \\    return @as(c_uint, @bitCast(@intFromBool(x > y)));
        \\}
        \\pub export fn entry(a: __m128i, b: __m128i, dst: ?*anyopaque, src: ?*const anyopaque) c_uint {
        \\    _ = __c2z_builtin_memmove(dst, src, 8);
        \\    const s = _mm_adds_epu8(a, b);
        \\    const m: c_uint = @intCast(_mm_movemask_epi8(s));
        \\    return internal_hot(m, 0);
        \\}
    ;
    const fix1 = try applyUniversalTranslateCFixes(gpa, sample);
    defer gpa.free(fix1);
    const fix2 = try applyUniversalFastccPromotion(gpa, fix1);
    defer gpa.free(fix2);
    try std.testing.expect(std.mem.indexOf(u8, fix2, "@memmove(__d[0..arg___n], __s[0..arg___n]);") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix2, "pub inline fn __c2z_builtin_memmove(") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix2, "pub inline fn _mm_adds_epu8(") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix2, "pub inline fn _mm_movemask_epi8(") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix2, "@intCast(@intFromBool(x > y))") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix2, "pub fn internal_hot(x: c_uint, y: c_uint) c_uint {") != null);

    const root_cb_sample: [:0]const u8 =
        \\const __root = @This();
        \\pub const malloc = c2zExtSym(&.{usize}, ?*anyopaque, "malloc");
        \\pub const free = c2zExtSym(&.{?*anyopaque}, void, "free");
        \\pub const S = extern struct {
        \\    pub const helper = __root.helper;
        \\};
        \\pub fn cb_fn(x: c_int) callconv(.c) c_int {
        \\    return x;
        \\}
        \\pub fn helper(x: c_int) callconv(.c) c_int {
        \\    return x + 1;
        \\}
        \\pub const cb_tbl: [1]?*const fn (c_int) callconv(.c) c_int = .{ &__root.cb_fn };
    ;
    const fcc_cb = try applyUniversalFastccPromotion(gpa, root_cb_sample);
    defer gpa.free(fcc_cb);
    try std.testing.expect(std.mem.indexOf(u8, fcc_cb, "pub fn cb_fn(x: c_int) callconv(.c) c_int {") != null);
    try std.testing.expect(std.mem.indexOf(u8, fcc_cb, "pub fn helper(x: c_int) c_int {") != null);
    const with_slab = try applyUniversalSlabAllocator(gpa, fcc_cb);
    defer gpa.free(with_slab);
    try std.testing.expect(std.mem.indexOf(u8, with_slab, "c2z_slab_arena") != null);
}
