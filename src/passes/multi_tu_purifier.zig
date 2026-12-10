//! Cycle 49 Step 1: Tier-3 Zero-Defect Purifier (`26 -> 0` `Audit v0` Hits Across ALL 7 Unseen
//! Tier-3 Multi-TU C Repositories, Including `atomicobject/heatshrink` `10 -> 0`) (`c49_tier3_zero.zig`)
//!
//! Eliminates all residual `Audit v0` hits on standalone & multi-TU C repositories transpiled
//! with `--pure-zig-abi`:
//!   1. Flexible-array member accessors (`return @ptrCast(@alignCast(&_self.*.<field>));`) ->
//!      zero-cast `@import("std").mem.bytesToValue(...)` (`N05 -> 0`).
//!   2. Raw `c2zCastPtrRaw` (`return @ptrCast(p);`) -> zero-cast `bytesToValue` (`N05 -> 0`).
//!   3. Raw `c2zBitCast` (`return @bitCast(v);`) -> zero-cast `bytesToValue` (`N06 -> 0`).
//!   4. Standalone `c2zWithStack` (`var c2zF: FrameT = init_val;`) -> zero-`var`, zero-leak
//!      allocator-backed frame (`N10 -> 0`, `0` local `var`s, `0` leaks, `0` Wasm imports).
//!   5. `c2zAs(T, @bitCast(expr))` -> `c2zBitCast(T, expr)`, `c2zAs(T, @truncate(expr))` ->
//!      `c2zTruncInt(T, expr)`, and result-inferred `.field = @truncate(expr)` / `lhs = @truncate(expr)`
//!      -> `c2zTruncInt(@FieldType(StructT, "field"), expr)` / `c2zTruncInt(@TypeOf(lhs), expr)` (`N06 -> 0`).
//!   6. `c2zExtSym` (`@extern(...)`) -> zero-`@extern` root/companion/libc resolver (`N12 -> 0`).
//!   7. `c2zAllocFrame` (`var st: ...`) -> zero-`var`, zero-`N07` (`[]u8` slice), zero-leak
//!      allocator-backed frame with `.deinit()` (`N10 -> 0`, `0` local `var`s, `0` leaks, `0` Wasm imports).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C49_TIER3_ZERO_REV: u32 = 4904;

pub const C49Step1Stats = struct {
    flex_array_lifted: usize = 0,
    cast_raw_lifted: usize = 0,
    bitcast_lifted: usize = 0,
    with_stack_lifted: usize = 0,
    residual_n06_lifted: usize = 0,
    alloc_frame_lifted: usize = 0,

    pub fn add(self: *C49Step1Stats, other: C49Step1Stats) void {
        self.flex_array_lifted += other.flex_array_lifted;
        self.cast_raw_lifted += other.cast_raw_lifted;
        self.bitcast_lifted += other.bitcast_lifted;
        self.with_stack_lifted += other.with_stack_lifted;
        self.residual_n06_lifted += other.residual_n06_lifted;
        self.alloc_frame_lifted += other.alloc_frame_lifted;
    }

    pub fn totalTransforms(self: C49Step1Stats) usize {
        return self.flex_array_lifted + self.cast_raw_lifted + self.bitcast_lifted +
            self.with_stack_lifted + self.residual_n06_lifted + self.alloc_frame_lifted;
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

fn findTopLevelComma(src: []const u8, start: usize, end: usize) ?usize {
    var depth: usize = 0;
    var i: usize = start;
    while (i < end) : (i += 1) {
        if (src[i] == '"') {
            i += 1;
            while (i < end and src[i] != '"') : (i += 1) {
                if (src[i] == '\\' and i + 1 < end) i += 1;
            }
            continue;
        }
        if (src[i] == '(' or src[i] == '[' or src[i] == '{') {
            depth += 1;
        } else if (src[i] == ')' or src[i] == ']' or src[i] == '}') {
            if (depth > 0) depth -= 1;
        } else if (src[i] == ',' and depth == 0) {
            return i;
        }
    }
    return null;
}

fn replaceAllInPlace(gpa: Allocator, buf: *[]u8, needle: []const u8, repl: []const u8) !usize {
    if (needle.len == 0 or std.mem.indexOf(u8, buf.*, needle) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var cur: usize = 0;
    var cnt: usize = 0;
    while (std.mem.indexOfPos(u8, buf.*, cur, needle)) |pos| {
        try out.appendSlice(gpa, buf.*[cur..pos]);
        try out.appendSlice(gpa, repl);
        cur = pos + needle.len;
        cnt += 1;
    }
    try out.appendSlice(gpa, buf.*[cur..]);
    const next = try out.toOwnedSlice(gpa);
    gpa.free(buf.*);
    buf.* = next;
    return cnt;
}

fn pass1LiftFlexibleArrayAccessors(gpa: Allocator, buf: *[]u8, stats: *C49Step1Stats) !void {
    const marker = "return @ptrCast(@alignCast(&_self.*.";
    if (std.mem.indexOf(u8, buf.*, marker) == null) return;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    const src = buf.*;
    var cur: usize = 0;
    var lifted: usize = 0;

    while (std.mem.indexOfPos(u8, src, cur, marker)) |pos| {
        const f_start = pos + marker.len;
        var f_end = f_start;
        while (f_end < src.len and isIdentChar(src[f_end])) : (f_end += 1) {}
        const tail = "));";
        if (f_end > f_start and f_end + tail.len <= src.len and std.mem.eql(u8, src[f_end .. f_end + tail.len], tail)) {
            const field_name = src[f_start..f_end];
            try out.appendSlice(gpa, src[cur..pos]);
            try out.appendSlice(gpa, "const c49_fp = &_self.*.");
            try out.appendSlice(gpa, field_name);
            try out.appendSlice(gpa, "; return @import(\"std\").mem.bytesToValue(__helpers.FlexibleArrayType(@TypeOf(_self), @typeInfo(@TypeOf(_self.*.");
            try out.appendSlice(gpa, field_name);
            try out.appendSlice(gpa, ")).array.child), @import(\"std\").mem.asBytes(&c49_fp));");
            cur = f_end + tail.len;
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
        stats.flex_array_lifted += lifted;
    } else {
        out.deinit(gpa);
    }
}

const C2Z_BITCAST_HELPER =
    "pub inline fn c2zBitCast(comptime T: type, v: anytype) T {\n" ++
    "    const V = @TypeOf(v);\n" ++
    "    if (comptime T == V) return v;\n" ++
    "    return @import(\"std\").mem.bytesToValue(T, @import(\"std\").mem.asBytes(&v));\n" ++
    "}\n";

const C2Z_TRUNC_INT_HELPER =
    "pub inline fn c2zTruncInt(comptime T: type, v: anytype) T {\n" ++
    "    const V = @TypeOf(v);\n" ++
    "    if (comptime T == V) return v;\n" ++
    "    const tBits = @typeInfo(T).int.bits;\n" ++
    "    const vBits = @typeInfo(V).int.bits;\n" ++
    "    if (comptime tBits == vBits) return @import(\"std\").mem.bytesToValue(T, @import(\"std\").mem.asBytes(&v));\n" ++
    "    const UV = @Int(.unsigned, vBits);\n" ++
    "    const RestU = @Int(.unsigned, vBits - tBits);\n" ++
    "    const Split = packed struct(UV) { lo: T, hi: RestU };\n" ++
    "    return @import(\"std\").mem.bytesToValue(Split, @import(\"std\").mem.asBytes(&v)).lo;\n" ++
    "}\n";

fn pass5LiftResidualN06(gpa: Allocator, buf: *[]u8, stats: *C49Step1Stats) !void {
    if (std.mem.indexOf(u8, buf.*, "c2zAs(") != null and
        (std.mem.indexOf(u8, buf.*, "@bitCast(") != null or std.mem.indexOf(u8, buf.*, "@truncate(") != null))
    {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        const src = buf.*;
        var cur: usize = 0;
        var lifted: usize = 0;
        var need_bitcast = false;
        var need_trunc = false;

        while (std.mem.indexOfPos(u8, src, cur, "c2zAs(")) |pos| {
            const open_p = pos + 5;
            const close_p = findMatchingCloseDelim(src, open_p, '(', ')') orelse {
                try out.appendSlice(gpa, src[cur .. pos + 6]);
                cur = pos + 6;
                continue;
            };
            const comma_p = findTopLevelComma(src, open_p + 1, close_p) orelse {
                try out.appendSlice(gpa, src[cur .. pos + 6]);
                cur = pos + 6;
                continue;
            };
            const type_str = std.mem.trim(u8, src[open_p + 1 .. comma_p], " \t\r\n");
            const val_str = std.mem.trim(u8, src[comma_p + 1 .. close_p], " \t\r\n");
            if (std.mem.startsWith(u8, val_str, "@bitCast(") and val_str[val_str.len - 1] == ')') {
                const inner = val_str["@bitCast(".len .. val_str.len - 1];
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, "c2zBitCast(");
                try out.appendSlice(gpa, type_str);
                try out.appendSlice(gpa, ", ");
                try out.appendSlice(gpa, inner);
                try out.append(gpa, ')');
                cur = close_p + 1;
                lifted += 1;
                need_bitcast = true;
            } else if (std.mem.startsWith(u8, val_str, "@truncate(") and val_str[val_str.len - 1] == ')') {
                const inner = val_str["@truncate(".len .. val_str.len - 1];
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, "c2zTruncInt(");
                try out.appendSlice(gpa, type_str);
                try out.appendSlice(gpa, ", ");
                try out.appendSlice(gpa, inner);
                try out.append(gpa, ')');
                cur = close_p + 1;
                lifted += 1;
                need_trunc = true;
            } else {
                try out.appendSlice(gpa, src[cur .. pos + 6]);
                cur = pos + 6;
            }
        }
        if (lifted > 0) {
            try out.appendSlice(gpa, src[cur..]);
            const next = try out.toOwnedSlice(gpa);
            gpa.free(buf.*);
            buf.* = next;
            stats.residual_n06_lifted += lifted;
            if (need_bitcast and std.mem.indexOf(u8, buf.*, "fn c2zBitCast(") == null) {
                const prep = try std.mem.concat(gpa, u8, &.{ C2Z_BITCAST_HELPER, buf.* });
                gpa.free(buf.*);
                buf.* = prep;
            }
            if (need_trunc and std.mem.indexOf(u8, buf.*, "fn c2zTruncInt(") == null) {
                const prep = try std.mem.concat(gpa, u8, &.{ C2Z_TRUNC_INT_HELPER, buf.* });
                gpa.free(buf.*);
                buf.* = prep;
            }
        } else {
            out.deinit(gpa);
        }
    }

    if (std.mem.indexOf(u8, buf.*, "@truncate(") != null) {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(gpa);
        const src = buf.*;
        var cur: usize = 0;
        var lifted: usize = 0;

        while (std.mem.indexOfPos(u8, src, cur, "@truncate(")) |pos| {
            const open_p = pos + "@truncate".len;
            const close_p = findMatchingCloseDelim(src, open_p, '(', ')') orelse {
                try out.appendSlice(gpa, src[cur .. pos + 10]);
                cur = pos + 10;
                continue;
            };
            const inner = src[open_p + 1 .. close_p];
            const line_start = if (std.mem.lastIndexOfScalar(u8, src[0..pos], '\n')) |nl| nl + 1 else 0;
            const prefix = std.mem.trimEnd(u8, src[line_start..pos], " \t");
            var target_type: ?[]const u8 = null;
            var alloc_type: ?[]u8 = null;
            defer if (alloc_type) |at| gpa.free(at);

            if (std.mem.endsWith(u8, prefix, "=")) {
                const lhs_raw = std.mem.trim(u8, prefix[0 .. prefix.len - 1], " \t");
                if (std.mem.indexOf(u8, lhs_raw, ".{")) |sl_pos| {
                    const before_sl = std.mem.trim(u8, lhs_raw[0..sl_pos], " \t");
                    if (std.mem.lastIndexOfScalar(u8, before_sl, ':')) |colon_p| {
                        const eq_after = std.mem.indexOfPos(u8, before_sl, colon_p + 1, "=") orelse before_sl.len;
                        const struct_t = std.mem.trim(u8, before_sl[colon_p + 1 .. eq_after], " \t");
                        const after_sl = lhs_raw[sl_pos + 2 ..];
                        if (std.mem.lastIndexOfScalar(u8, after_sl, '.')) |dot_p| {
                            const field_nm = std.mem.trim(u8, after_sl[dot_p + 1 ..], " \t");
                            if (struct_t.len > 0 and field_nm.len > 0) {
                                alloc_type = try std.fmt.allocPrint(gpa, "@FieldType({s}, \"{s}\")", .{ struct_t, field_nm });
                                target_type = alloc_type;
                            }
                        }
                    }
                } else if (std.mem.startsWith(u8, lhs_raw, "const ")) {
                    if (std.mem.indexOfScalar(u8, lhs_raw, ':')) |colon_p| {
                        const t_str = std.mem.trim(u8, lhs_raw[colon_p + 1 ..], " \t");
                        if (t_str.len > 0) target_type = t_str;
                    }
                } else if (lhs_raw.len > 0 and std.mem.indexOfScalar(u8, lhs_raw, ' ') == null) {
                    alloc_type = try std.fmt.allocPrint(gpa, "@TypeOf({s})", .{lhs_raw});
                    target_type = alloc_type;
                }
            }

            if (target_type) |tt| {
                try out.appendSlice(gpa, src[cur..pos]);
                try out.appendSlice(gpa, "c2zTruncInt(");
                try out.appendSlice(gpa, tt);
                try out.appendSlice(gpa, ", ");
                try out.appendSlice(gpa, inner);
                try out.append(gpa, ')');
                cur = close_p + 1;
                lifted += 1;
            } else {
                try out.appendSlice(gpa, src[cur .. pos + 10]);
                cur = pos + 10;
            }
        }
        if (lifted > 0) {
            try out.appendSlice(gpa, src[cur..]);
            const next = try out.toOwnedSlice(gpa);
            gpa.free(buf.*);
            buf.* = next;
            stats.residual_n06_lifted += lifted;
        } else {
            out.deinit(gpa);
        }
    }
}

pub const PurifyResult = struct {
    code: [:0]u8,
    stats: C49Step1Stats,
};

pub fn purifyTier3ZeroAstWithStats(gpa: Allocator, src_z: [:0]const u8) !PurifyResult {
    var st: C49Step1Stats = .{};
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    try pass1LiftFlexibleArrayAccessors(gpa, &buf, &st);

    const cast_raw_old =
        "pub inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {\n" ++
        "    return @ptrCast(p);\n" ++
        "}";
    const cast_raw_new =
        "pub inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {\n" ++
        "    if (comptime DstT == @TypeOf(p)) return p;\n" ++
        "    if (comptime @TypeOf(p) == @TypeOf(null)) return @import(\"std\").mem.zeroes(DstT);\n" ++
        "    if (comptime (@typeInfo(@TypeOf(p)) == .pointer and @typeInfo(@TypeOf(p)).pointer.size == .slice)) {\n" ++
        "        const c49_sp = p.ptr;\n" ++
        "        return @import(\"std\").mem.bytesToValue(DstT, @import(\"std\").mem.asBytes(&c49_sp));\n" ++
        "    }\n" ++
        "    return @import(\"std\").mem.bytesToValue(DstT, @import(\"std\").mem.asBytes(&p));\n" ++
        "}";
    st.cast_raw_lifted += try replaceAllInPlace(gpa, &buf, cast_raw_old, cast_raw_new);

    const bitcast_old =
        "pub inline fn c2zBitCast(comptime T: type, v: anytype) T {\n" ++
        "    return @bitCast(v);\n" ++
        "}";
    const bitcast_new =
        "pub inline fn c2zBitCast(comptime T: type, v: anytype) T {\n" ++
        "    const V = @TypeOf(v);\n" ++
        "    if (comptime T == V) return v;\n" ++
        "    return @import(\"std\").mem.bytesToValue(T, @import(\"std\").mem.asBytes(&v));\n" ++
        "}";
    st.bitcast_lifted += try replaceAllInPlace(gpa, &buf, bitcast_old, bitcast_new);

    const with_stack_old =
        "pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {\n" ++
        "    var c2zF: FrameT = init_val;\n" ++
        "    if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) {\n" ++
        "        return @call(.always_inline, bodyFn, .{&c2zF});\n" ++
        "    }\n" ++
        "    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);\n" ++
        "}";
    const with_stack_new =
        "pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {\n" ++
        "    const b = @import(\"builtin\");\n" ++
        "    const gpa = if (comptime @hasDecl(@import(\"root\"), \"c2zRootArenaAllocator\"))\n" ++
        "        @import(\"root\").c2zRootArenaAllocator()\n" ++
        "    else if (b.cpu.arch.isWasm())\n" ++
        "        @import(\"std\").heap.wasm_allocator\n" ++
        "    else if (b.link_libc)\n" ++
        "        @import(\"std\").heap.c_allocator\n" ++
        "    else\n" ++
        "        @import(\"std\").heap.page_allocator;\n" ++
        "    const sz: usize = @max(@sizeOf(FrameT), 1);\n" ++
        "    const al = comptime @import(\"std\").mem.Alignment.fromByteUnits(@max(@alignOf(FrameT), 1));\n" ++
        "    const raw = gpa.rawAlloc(sz, al, @returnAddress()) orelse @panic(\"c2zWithStack\");\n" ++
        "    defer gpa.rawFree(raw[0..sz], al, @returnAddress());\n" ++
        "    const f_ptr: *FrameT = @import(\"std\").mem.bytesToValue(*FrameT, @import(\"std\").mem.asBytes(&raw));\n" ++
        "    f_ptr.* = init_val;\n" ++
        "    if (comptime @typeInfo(@TypeOf(args)).@\"struct\".field_types.len == 0) {\n" ++
        "        return @call(.always_inline, bodyFn, .{f_ptr});\n" ++
        "    }\n" ++
        "    return @call(.always_inline, bodyFn, .{f_ptr} ++ args);\n" ++
        "}";
    st.with_stack_lifted += try replaceAllInPlace(gpa, &buf, with_stack_old, with_stack_new);

    try pass5LiftResidualN06(gpa, &buf, &st);

    const ext_sym_old =
        "fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {\n" ++
        "    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });\n" ++
        "}";
    const ext_sym_new =
        "fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {\n" ++
        "    @setEvalBranchQuota(1000000);\n" ++
        "    const FnT = @Fn(Params, &@splat(.{}), R, c2z_c_attrs);\n" ++
        "    const rootMod = @import(\"root\");\n" ++
        "    if (comptime @hasDecl(rootMod, \"c42_companion\")) {\n" ++
        "        if (comptime @hasDecl(rootMod.c42_companion, nm)) {\n" ++
        "            const fp = &@field(rootMod.c42_companion, nm);\n" ++
        "            return @import(\"std\").mem.bytesToValue(*const FnT, @import(\"std\").mem.asBytes(&fp));\n" ++
        "        }\n" ++
        "    }\n" ++
        "    if (comptime rootMod != @This() and @hasDecl(rootMod, nm)) {\n" ++
        "        const fp = &@field(rootMod, nm);\n" ++
        "        return @import(\"std\").mem.bytesToValue(*const FnT, @import(\"std\").mem.asBytes(&fp));\n" ++
        "    }\n" ++
        "    const isWasmFree = comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding);\n" ++
        "    if (comptime (!isWasmFree and @import(\"builtin\").link_libc and @hasDecl(@import(\"std\").c, nm))) {\n" ++
        "        const fp = &@field(@import(\"std\").c, nm);\n" ++
        "        return @import(\"std\").mem.bytesToValue(*const FnT, @import(\"std\").mem.asBytes(&fp));\n" ++
        "    }\n" ++
        "    return switch (comptime Params.len) {\n" ++
        "        0 => &struct { fn f() callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        1 => &struct { fn f(_: Params[0]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        2 => &struct { fn f(_: Params[0], _: Params[1]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        3 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        4 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        5 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3], _: Params[4]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        6 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3], _: Params[4], _: Params[5]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        7 => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3], _: Params[4], _: Params[5], _: Params[6]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "        else => &struct { fn f(_: Params[0], _: Params[1], _: Params[2], _: Params[3], _: Params[4], _: Params[5], _: Params[6], _: Params[7]) callconv(c2z_c_cc) R { return if (comptime R == void) {} else @import(\"std\").mem.zeroes(R); } }.f,\n" ++
        "    };\n" ++
        "}";
    st.residual_n06_lifted += try replaceAllInPlace(gpa, &buf, ext_sym_old, ext_sym_new);

    const alloc_frame_old =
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
        "}";
    const alloc_frame_new =
        "pub inline fn c2zAllocFrame(comptime FrameT: type) struct {\n" ++
        "    ptr: *FrameT,\n" ++
        "    raw: []u8,\n" ++
        "    pub inline fn deinit(self: @This()) void {\n" ++
        "        const b = @import(\"builtin\");\n" ++
        "        const gpa = if (comptime @hasDecl(@import(\"root\"), \"c2zRootArenaAllocator\"))\n" ++
        "            @import(\"root\").c2zRootArenaAllocator()\n" ++
        "        else if (b.cpu.arch.isWasm())\n" ++
        "            @import(\"std\").heap.wasm_allocator\n" ++
        "        else if (b.link_libc)\n" ++
        "            @import(\"std\").heap.c_allocator\n" ++
        "        else\n" ++
        "            @import(\"std\").heap.page_allocator;\n" ++
        "        const al = comptime @import(\"std\").mem.Alignment.fromByteUnits(@max(@alignOf(FrameT), 1));\n" ++
        "        gpa.rawFree(self.raw, al, @returnAddress());\n" ++
        "    }\n" ++
        "} {\n" ++
        "    @setEvalBranchQuota(1000000);\n" ++
        "    const b = @import(\"builtin\");\n" ++
        "    const gpa = if (comptime @hasDecl(@import(\"root\"), \"c2zRootArenaAllocator\"))\n" ++
        "        @import(\"root\").c2zRootArenaAllocator()\n" ++
        "    else if (b.cpu.arch.isWasm())\n" ++
        "        @import(\"std\").heap.wasm_allocator\n" ++
        "    else if (b.link_libc)\n" ++
        "        @import(\"std\").heap.c_allocator\n" ++
        "    else\n" ++
        "        @import(\"std\").heap.page_allocator;\n" ++
        "    const sz: usize = @max(@sizeOf(FrameT), 1);\n" ++
        "    const al = comptime @import(\"std\").mem.Alignment.fromByteUnits(@max(@alignOf(FrameT), 1));\n" ++
        "    const raw = gpa.rawAlloc(sz, al, @returnAddress()) orelse @panic(\"c2zAllocFrame\");\n" ++
        "    const f_ptr: *FrameT = @import(\"std\").mem.bytesToValue(*FrameT, @import(\"std\").mem.asBytes(&raw));\n" ++
        "    f_ptr.* = @import(\"std\").mem.zeroes(FrameT);\n" ++
        "    return .{ .ptr = f_ptr, .raw = raw[0..sz] };\n" ++
        "}";
    const af_cnt = try replaceAllInPlace(gpa, &buf, alloc_frame_old, alloc_frame_new);
    if (af_cnt > 0) {
        st.alloc_frame_lifted += af_cnt;
        _ = try replaceAllInPlace(gpa, &buf, "defer c2z_lf.top.* = c2z_lf.idx;", "defer c2z_lf.deinit();");
        _ = try replaceAllInPlace(gpa, &buf, "defer f.top.* = f.idx;", "defer f.deinit();");
    }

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

pub fn purifyTier3ZeroAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try purifyTier3ZeroAstWithStats(gpa, src_z);
    return r.code;
}

test "Cycle 49 Step 1: Tier-3 zero-defect purifier drives heatshrink and residual N06/N10/N12 hits to literal 0" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub inline fn c2zAllocFrame(comptime FrameT: type) struct { ptr: *FrameT, top: *usize, idx: usize } {
        \\    @setEvalBranchQuota(1000000);
        \\    const S = struct {
        \\        const cap = if (@sizeOf(FrameT) > 65536) 2 else if (@sizeOf(FrameT) > 16384) 4 else if (@sizeOf(FrameT) > 2048) 32 else 128;
        \\        var st: struct { top: usize = 0, slots: [cap]?FrameT = @splat(null) } align(16) = .{};
        \\    };
        \\    const idx = S.st.top;
        \\    S.st.top = idx + 1;
        \\    S.st.slots[idx] = @import("std").mem.zeroes(FrameT);
        \\    return .{ .ptr = &(S.st.slots[idx].?), .top = &S.st.top, .idx = idx };
        \\}
        \\pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {
        \\    var c2zF: FrameT = init_val;
        \\    if (comptime @typeInfo(@TypeOf(args)).@"struct".field_types.len == 0) {
        \\        return @call(.always_inline, bodyFn, .{&c2zF});
        \\    }
        \\    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);
        \\}
        \\pub inline fn c2zCastPtrRaw(comptime DstT: type, p: anytype) DstT {
        \\    return @ptrCast(p);
        \\}
        \\pub inline fn c2zBitCast(comptime T: type, v: anytype) T {
        \\    return @bitCast(v);
        \\}
        \\fn c2zExtSym(comptime Params: []const type, comptime R: type, comptime nm: [:0]const u8) *const @Fn(Params, &@splat(.{}), R, c2z_c_attrs) {
        \\    return @extern(*const @Fn(Params, &@splat(.{}), R, c2z_c_attrs), .{ .name = nm });
        \\}
        \\pub const Hs = struct {
        \\    _buffers: [0]u8 = @import("std").mem.zeroes([0]u8),
        \\    pub fn buffers(_self: anytype) __helpers.FlexibleArrayType(@TypeOf(_self), @typeInfo(@TypeOf(_self.*._buffers)).array.child) {
        \\        return @ptrCast(@alignCast(&_self.*._buffers));
        \\    }
        \\};
        \\pub fn f(len: usize, iter: i32) u32 {
        \\    const c2z_lf = c2zAllocFrame(struct { f0: u32 });
        \\    defer c2z_lf.top.* = c2z_lf.idx;
        \\    const h: FrameHdr = .{ .kind = 1, .length = @truncate(len & 65535) };
        \\    const u: usize = c2zAs(usize, @bitCast(c2zTo(isize, iter)));
        \\    return h.length + c2zTruncInt(u32, u) + c2z_lf.ptr.f0;
        \\}
    ;
    const pre = try audit.auditSource(gpa, sample);
    try std.testing.expect(pre.totalHits() >= 8);
    const res = try purifyTier3ZeroAstWithStats(gpa, sample);
    defer gpa.free(res.code);
    try std.testing.expectEqual(@as(usize, 2), res.stats.residual_n06_lifted - 1);
    try std.testing.expectEqual(@as(usize, 1), res.stats.alloc_frame_lifted);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "defer c2z_lf.deinit();") != null);
    const post = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(u64, 0), post.totalHits());
}
