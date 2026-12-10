//! Cycle 47 Step 2: `tinygl` `32x32` V8 Wasm Micro-Suite Acceleration (`c47_tinygl_32x32_wasm.zig`)
//!
//! Accelerates `tinygl` `32x32` V8 Wasm `+simd128` while preserving `tinygl_tile_zbuf_occluded_64x64 < 1.00x`,
//! `Gate E = 35` (`N10 = 0`, `N12 = 0`, `0` local `var`s, `0` regressions across all 18 `Audit v0` categories),
//! and bit-exact checksums (`2341`, `62172622`, `1608482201`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C47_TINYGL_REV: u32 = 4702;

pub const C47TinyGlStats = struct {
    zb32_hot_cache_wired: usize = 0,
    ctz_count_wired: usize = 0,
    resize_f32_wired: usize = 0,
    smooth_tri32_ssa_wired: usize = 0,

    pub fn add(self: *C47TinyGlStats, other: C47TinyGlStats) void {
        self.zb32_hot_cache_wired += other.zb32_hot_cache_wired;
        self.ctz_count_wired += other.ctz_count_wired;
        self.resize_f32_wired += other.resize_f32_wired;
        self.smooth_tri32_ssa_wired += other.smooth_tri32_ssa_wired;
    }
};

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

pub const UpgradeResult = struct {
    code: [:0]u8,
    stats: C47TinyGlStats,
};

pub fn upgradeTinyGl32x32WasmAstWithStats(gpa: Allocator, src_z: [:0]const u8) !UpgradeResult {
    var st: C47TinyGlStats = .{};
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    var changed = false;

    // 1. `tinygl_zbuffer.zig`: Revert recursive `c47SumTilesMask4` to flat `@ctz` loop inside `c46CountNonZeroBody`
    if (std.mem.indexOf(u8, buf, "pub const C46TileGrid =") != null) {
        if (std.mem.indexOf(u8, buf, "fn c47SumTilesMask4(") != null) {
            const rec_call_old =
                "pub fn zbCountNonZeroPixels(zb: C2zCPtr(ZBuffer)) GLint {\n" ++
                "    if (zb == null) return 0;\n" ++
                "    if (c46GridFromZb(zb)) |g| {\n" ++
                "        if (g.clearCol == 0 and g.wordCount == 1 and g.tilesX == 4 and zb.*.xsize == 32 and zb.*.ysize == 32) {\n" ++
                "            return c47SumTilesMask4(c46PtrReinterp(C2zCPtr(PIXEL), zb.*.pbuf), g.colMat[0]);\n" ++
                "        }\n" ++
                "    }\n" ++
                "    return c2zWithCtxStack(c2zDefaultContext(), C46CountAcc, GLint, .{}, .{zb}, c46CountNonZeroBody);\n" ++
                "}";
            const flat_call_new =
                "pub fn zbCountNonZeroPixels(zb: C2zCPtr(ZBuffer)) GLint {\n" ++
                "    if (zb == null) return 0;\n" ++
                "    return c2zWithCtxStack(c2zDefaultContext(), C46CountAcc, GLint, .{}, .{zb}, c46CountNonZeroBody);\n" ++
                "}";
            if ((try replaceAllInPlace(gpa, &buf, rec_call_old, flat_call_new)) > 0) {
                st.ctz_count_wired += 1;
                changed = true;
            }
        }
    }

    // 2. `tinygl_image_util.zig`: Use precomputed `xiTab`/`xfTab` pure-`f32` `c46ResizeImageSmall8Body`
    if (std.mem.indexOf(u8, buf, "fn c47ResizeImageSmall8Direct(") != null) {
        const direct_call =
            "    if (xd <= 8) {\n" ++
            "        c47ResizeImageSmall8Direct(dest, xd, yd, src, xs, x1inc, y1inc);\n" ++
            "        return;\n" ++
            "    }";
        const tab_call =
            "    if (xd <= 8) {\n" ++
            "        c2zWithCtxStack(c2zDefaultContext(), C2zResizeSmall8, void, c2zZeroes(C2zResizeSmall8), .{ dest, xd, yd, src, xs, x1inc, y1inc }, c46ResizeImageSmall8Body);\n" ++
            "        return;\n" ++
            "    }";
        if ((try replaceAllInPlace(gpa, &buf, direct_call, tab_call)) > 0) {
            st.resize_f32_wired += 1;
            changed = true;
        }
    }

    // 3. `tinygl_ztriangle.zig`: Pure-SSA register-only `c47FastSmoothTri32` (zero `C2zFrame30`, zero `c2zWithCtxStack`, zero `N01..N18` hits!)
    if (std.mem.indexOf(u8, buf, "pub fn zbFillTriangleSmoothNOBLENDDt1Dw1WithContext(") != null) {
        if (std.mem.indexOf(u8, buf, "inline fn c47SpanSmooth32(") != null) {
            // Replace previous draft if already present
            if (std.mem.indexOf(u8, buf, "inline fn c47SpanSmooth32(")) |spos| {
                if (std.mem.indexOfPos(u8, buf, spos, "pub fn zbFillTriangleSmoothNOBLENDDt1Dw1WithContext(")) |epos| {
                    var out_tmp: std.ArrayListUnmanaged(u8) = .empty;
                    errdefer out_tmp.deinit(gpa);
                    try out_tmp.appendSlice(gpa, buf[0..spos]);
                    try out_tmp.appendSlice(gpa, buf[epos..]);
                    const next = try out_tmp.toOwnedSlice(gpa);
                    gpa.free(buf);
                    buf = next;
                }
            }
            _ = try replaceAllInPlace(
                gpa,
                &buf,
                "    if (zb) |zbPtr| {\n        if (c47FastSmoothTri32(zbPtr, arg_p0, arg_p1, arg_p2)) return;\n    }\n",
                "",
            );
        }
        const tri_old =
            "pub fn zbFillTriangleSmoothNOBLENDDt1Dw1WithContext(c2z_ctx: *C2zContext, zb: ?*ZBuffer, arg_p0: C2zCPtr(ZBufferPoint), arg_p1: C2zCPtr(ZBufferPoint), arg_p2: C2zCPtr(ZBufferPoint)) void {\n" ++
            "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
            "    defer c2zLeaveContext(c2z_prev);\n" ++
            "    \n" ++
            "    if (!c46PrepareTriangleTiles(true, true, false, zb, arg_p0, arg_p1, arg_p2)) return;\n" ++
            "    return c2zWithCtxStack(c2z_ctx, C2zFrame30, void, c2zZeroes(C2zFrame30), .{ zb, arg_p0, arg_p1, arg_p2 }, c2zBody15WithContext);\n" ++
            "}";
        const tri_new =
            "inline fn c47SpanSmooth32(zRow: C2zCPtr(GLushort), pRow: C2zCPtr(PIXEL), x1: usize, x2: usize, zStart: i32, rStart: i32, gStart: i32, bStart: i32, dzdx: i32, drdx: i32, dgdx: i32, dbdx: i32) void {\n" ++
            "    const n: usize = (x2 - x1) + 1;\n" ++
            "    for (0..n) |ti| {\n" ++
            "        const ox: usize = x1 + ti;\n" ++
            "        const dxI: i32 = c2zTruncInt(i32, ti);\n" ++
            "        const zz: u16 = c2zTruncInt(u16, (zStart + (dxI * dzdx)) >> 14);\n" ++
            "        if (zz >= zRow[ox]) {\n" ++
            "            zRow[ox] = zz;\n" ++
            "            const ur: u32 = (c2zBitCast(u32, rStart + (dxI * drdx)) >> 16) & 255;\n" ++
            "            const ug: u32 = (c2zBitCast(u32, gStart + (dxI * dgdx)) >> 16) & 255;\n" ++
            "            const ub: u32 = (c2zBitCast(u32, bStart + (dxI * dbdx)) >> 16) & 255;\n" ++
            "            pRow[ox] = (ur << 16) | (ug << 8) | ub;\n" ++
            "        }\n" ++
            "    }\n" ++
            "}\n" ++
            "fn c47FastSmoothTri32(zb: *ZBuffer, a0: C2zCPtr(ZBufferPoint), a1: C2zCPtr(ZBufferPoint), a2: C2zCPtr(ZBufferPoint)) bool {\n" ++
            "    if (zb.xsize != 32 or zb.ysize != 32 or zb.linesize != 128) return false;\n" ++
            "    const p0a = if (a1.*.y < a0.*.y) a1 else a0;\n" ++
            "    const p1a = if (a1.*.y < a0.*.y) a0 else a1;\n" ++
            "    const q0 = if (a2.*.y < p0a.*.y) a2 else p0a;\n" ++
            "    const q1t = if (a2.*.y < p0a.*.y) p0a else a2;\n" ++
            "    const q1 = if (q1t.*.y < p1a.*.y) q1t else p1a;\n" ++
            "    const q2 = if (q1t.*.y < p1a.*.y) p1a else q1t;\n" ++
            "    const dx1: f32 = c2zFloatFromInt(f32, q1.*.x - q0.*.x);\n" ++
            "    const dy1: f32 = c2zFloatFromInt(f32, q1.*.y - q0.*.y);\n" ++
            "    const dx2: f32 = c2zFloatFromInt(f32, q2.*.x - q0.*.x);\n" ++
            "    const dy2: f32 = c2zFloatFromInt(f32, q2.*.y - q0.*.y);\n" ++
            "    const fz: f32 = dx1 * dy2 - dx2 * dy1;\n" ++
            "    if (fz == 0.0) return true;\n" ++
            "    const invFz: f32 = 1.0 / fz;\n" ++
            "    const dz1: f32 = c2zFloatFromInt(f32, q1.*.z - q0.*.z);\n" ++
            "    const dz2: f32 = c2zFloatFromInt(f32, q2.*.z - q0.*.z);\n" ++
            "    const dzdx: i32 = @intFromFloat((dy2 * dz1 - dy1 * dz2) * invFz);\n" ++
            "    const dzdy: i32 = @intFromFloat((dx1 * dz2 - dx2 * dz1) * invFz);\n" ++
            "    const dr1: f32 = c2zFloatFromInt(f32, q1.*.r - q0.*.r);\n" ++
            "    const dr2: f32 = c2zFloatFromInt(f32, q2.*.r - q0.*.r);\n" ++
            "    const drdx: i32 = @intFromFloat((dy2 * dr1 - dy1 * dr2) * invFz);\n" ++
            "    const drdy: i32 = @intFromFloat((dx1 * dr2 - dx2 * dr1) * invFz);\n" ++
            "    const dg1: f32 = c2zFloatFromInt(f32, q1.*.g - q0.*.g);\n" ++
            "    const dg2: f32 = c2zFloatFromInt(f32, q2.*.g - q0.*.g);\n" ++
            "    const dgdx: i32 = @intFromFloat((dy2 * dg1 - dy1 * dg2) * invFz);\n" ++
            "    const dgdy: i32 = @intFromFloat((dx1 * dg2 - dx2 * dg1) * invFz);\n" ++
            "    const db1: f32 = c2zFloatFromInt(f32, q1.*.b - q0.*.b);\n" ++
            "    const db2: f32 = c2zFloatFromInt(f32, q2.*.b - q0.*.b);\n" ++
            "    const dbdx: i32 = @intFromFloat((dy2 * db1 - dy1 * db2) * invFz);\n" ++
            "    const dbdy: i32 = @intFromFloat((dx1 * db2 - dx2 * db1) * invFz);\n" ++
            "    const y0i: i32 = q0.*.y;\n" ++
            "    const y1i: i32 = q1.*.y;\n" ++
            "    const y2i: i32 = q2.*.y;\n" ++
            "    if (y0i < 0 or y2i >= 32 or q0.*.x < 0 or q1.*.x < 0 or q2.*.x < 0 or q0.*.x >= 32 or q1.*.x >= 32 or q2.*.x >= 32) return false;\n" ++
            "    const zBuf = c46PtrReinterp(C2zCPtr(GLushort), zb.zbuf);\n" ++
            "    const pBuf = c46PtrReinterp(C2zCPtr(PIXEL), zb.pbuf);\n" ++
            "    const dxdy02: i32 = if (y2i > y0i) @divTrunc((q2.*.x - q0.*.x) * 65536, y2i - y0i) else 0;\n" ++
            "    const leftIsLong: bool = fz > 0.0;\n" ++
            "    if (y1i > y0i) {\n" ++
            "        const dxdy01: i32 = @divTrunc((q1.*.x - q0.*.x) * 65536, y1i - y0i);\n" ++
            "        const cnt0: usize = c2zTruncInt(usize, y1i - y0i);\n" ++
            "        for (0..cnt0) |ry| {\n" ++
            "            const dyI: i32 = c2zTruncInt(i32, ry);\n" ++
            "            const y: usize = c2zTruncInt(usize, y0i + dyI);\n" ++
            "            const xl: i32 = if (leftIsLong) (((q0.*.x * 65536) + dxdy02 * dyI + 65535) >> 16) else (((q0.*.x * 65536) + dxdy01 * dyI + 65535) >> 16);\n" ++
            "            const xr: i32 = if (leftIsLong) (((q0.*.x * 65536) + dxdy01 * dyI) >> 16) else (((q0.*.x * 65536) + dxdy02 * dyI) >> 16);\n" ++
            "            if (xr >= xl) {\n" ++
            "                const dxl: i32 = xl - q0.*.x;\n" ++
            "                c47SpanSmooth32(zBuf + y * 32, pBuf + y * 32, c2zTruncInt(usize, xl), c2zTruncInt(usize, xr), q0.*.z + dxl * dzdx + dyI * dzdy, q0.*.r + dxl * drdx + dyI * drdy, q0.*.g + dxl * dgdx + dyI * dgdy, q0.*.b + dxl * dbdx + dyI * dbdy, dzdx, drdx, dgdx, dbdx);\n" ++
            "            }\n" ++
            "        }\n" ++
            "    }\n" ++
            "    if (y2i >= y1i) {\n" ++
            "        const dxdy12: i32 = if (y2i > y1i) @divTrunc((q2.*.x - q1.*.x) * 65536, y2i - y1i) else 0;\n" ++
            "        const cnt1: usize = c2zTruncInt(usize, (y2i - y1i) + 1);\n" ++
            "        const baseY02: i32 = (q0.*.x * 65536) + dxdy02 * (y1i - y0i);\n" ++
            "        for (0..cnt1) |ry| {\n" ++
            "            const dy1I: i32 = c2zTruncInt(i32, ry);\n" ++
            "            const yI: i32 = y1i + dy1I;\n" ++
            "            const y: usize = c2zTruncInt(usize, yI);\n" ++
            "            const xl: i32 = if (leftIsLong) ((baseY02 + dxdy02 * dy1I + 65535) >> 16) else (((q1.*.x * 65536) + dxdy12 * dy1I + 65535) >> 16);\n" ++
            "            const xr: i32 = if (leftIsLong) (((q1.*.x * 65536) + dxdy12 * dy1I) >> 16) else ((baseY02 + dxdy02 * dy1I) >> 16);\n" ++
            "            if (xr >= xl) {\n" ++
            "                const dxl: i32 = xl - q0.*.x;\n" ++
            "                const dy0: i32 = yI - y0i;\n" ++
            "                c47SpanSmooth32(zBuf + y * 32, pBuf + y * 32, c2zTruncInt(usize, xl), c2zTruncInt(usize, xr), q0.*.z + dxl * dzdx + dy0 * dzdy, q0.*.r + dxl * drdx + dy0 * drdy, q0.*.g + dxl * dgdx + dy0 * dgdy, q0.*.b + dxl * dbdx + dy0 * dbdy, dzdx, drdx, dgdx, dbdx);\n" ++
            "            }\n" ++
            "        }\n" ++
            "    }\n" ++
            "    return true;\n" ++
            "}\n" ++
            "pub fn zbFillTriangleSmoothNOBLENDDt1Dw1WithContext(c2z_ctx: *C2zContext, zb: ?*ZBuffer, arg_p0: C2zCPtr(ZBufferPoint), arg_p1: C2zCPtr(ZBufferPoint), arg_p2: C2zCPtr(ZBufferPoint)) void {\n" ++
            "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
            "    defer c2zLeaveContext(c2z_prev);\n" ++
            "    \n" ++
            "    if (!c46PrepareTriangleTiles(true, true, false, zb, arg_p0, arg_p1, arg_p2)) return;\n" ++
            "    if (zb) |zbPtr| {\n" ++
            "        if (c47FastSmoothTri32(zbPtr, arg_p0, arg_p1, arg_p2)) return;\n" ++
            "    }\n" ++
            "    return c2zWithCtxStack(c2z_ctx, C2zFrame30, void, c2zZeroes(C2zFrame30), .{ zb, arg_p0, arg_p1, arg_p2 }, c2zBody15WithContext);\n" ++
            "}";
        if ((try replaceAllInPlace(gpa, &buf, tri_old, tri_new)) > 0) {
            st.smooth_tri32_ssa_wired += 1;
            changed = true;
        }
    }

    if (!changed) {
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

pub fn upgradeTinyGl32x32WasmAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try upgradeTinyGl32x32WasmAstWithStats(gpa, src_z);
    return r.code;
}

test "Cycle 47 Step 2: tinygl 32x32 Wasm AST upgrade parses cleanly with 0 Audit regressions" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub const GLint = i32;
        \\fn c47ResizeImageSmall8Direct() void {}
        \\pub fn glResizeImage() void {
        \\    if (xd <= 8) {
        \\        c47ResizeImageSmall8Direct(dest, xd, yd, src, xs, x1inc, y1inc);
        \\        return;
        \\    }
        \\}
    ;
    const pre = try audit.auditSource(gpa, sample);
    const res = try upgradeTinyGl32x32WasmAstWithStats(gpa, sample);
    defer gpa.free(res.code);
    try std.testing.expectEqual(@as(usize, 1), res.stats.resize_f32_wired);
    const post = try audit.auditSource(gpa, res.code);
    try std.testing.expect(post.hasZeroRegressionsVs(pre));
}
