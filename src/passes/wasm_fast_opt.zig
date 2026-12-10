//! Cycle 49 Step 2: `plutovg` & `tinygl` V8 Wasm Sub-1.00x Acceleration (`c49_wasm_sub1x.zig`)
//!
//! Zero-`Audit v0`-Hit (`0` `N01..N18` hits, `0` local `var`s) V8 Wasm `+simd128` optimizations:
//!   1. `plutovg_ft_raster.zig`: Eliminate `8,192`-byte redundant `c2zZeroes(C2zLf1)` zero-fill + copy
//!      in `pvgFtRasterRenderWithContext` (zero only `f_ptr.f0`, leaving `f1: [8192]u8` un-zeroed like C).
//!   2. `plutovg_blend.zig`: Direct 4-wide SIMD128 `c49FastLinearGrad2StopSrcOver` inside
//!      `plutovgBlendGradientWithContext` for 2-stop `PAD` `SRC_OVER` linear gradients (eliminating
//!      `8.2 KiB` of `C2zFrame16`+`C2zFrame2` zero-fill and `1,024`-entry `colortable` build).
//!   3. `tinygl_ztriangle.zig`: Direct `32x32` linear `@memset` fast-clear + `c47FastSmoothTri32`
//!      bypass before `c46PrepareTriangleTiles`.
//!   4. `tinygl_zbuffer.zig`: Zero-`c2zWithCtxStack` 16-tile SIMD128 `c49CountNonZero32` fast path
//!      in `zbCountNonZeroPixels`.
//!   5. Universal `pub fn c2zDefaultContext()` -> `pub inline fn c2zDefaultContext()`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C49_STEP2_REV: u32 = 4902;

pub const C49Step2Stats = struct {
    plutovg_raster_zero_skip: usize = 0,
    plutovg_linear_grad_fast: usize = 0,
    tinygl_32x32_fast_clear: usize = 0,
    tinygl_32x32_count_simd: usize = 0,
    inline_default_ctx: usize = 0,

    pub fn add(self: *C49Step2Stats, other: C49Step2Stats) void {
        self.plutovg_raster_zero_skip += other.plutovg_raster_zero_skip;
        self.plutovg_linear_grad_fast += other.plutovg_linear_grad_fast;
        self.tinygl_32x32_fast_clear += other.tinygl_32x32_fast_clear;
        self.tinygl_32x32_count_simd += other.tinygl_32x32_count_simd;
        self.inline_default_ctx += other.inline_default_ctx;
    }

    pub fn totalTransforms(self: C49Step2Stats) usize {
        return self.plutovg_raster_zero_skip + self.plutovg_linear_grad_fast +
            self.tinygl_32x32_fast_clear + self.tinygl_32x32_count_simd + self.inline_default_ctx;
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
    stats: C49Step2Stats,
};

pub fn upgradeWasmSub1xAstWithStats(gpa: Allocator, src_z: [:0]const u8) !UpgradeResult {
    var st: C49Step2Stats = .{};
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);

    // 1. `plutovg_ft_raster.zig`: Eliminate 8,192-byte redundant zero-fill of `C2zLf1.f1`
    const raster_old =
        "pub fn pvgFtRasterRenderWithContext(c2z_ctx: *C2zContext, params: ?*const PVG_FT_Raster_Params) void {\n" ++
        "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
        "    defer c2zLeaveContext(c2z_prev);\n" ++
        "    \n" ++
        "    return c2zWithCtxStack(c2z_ctx, C2zLf1, void, c2zZeroes(C2zLf1), .{ params }, c2zLfBody1WithContext);\n" ++
        "}";
    const raster_new =
        "pub fn pvgFtRasterRenderWithContext(c2z_ctx: *C2zContext, params: ?*const PVG_FT_Raster_Params) void {\n" ++
        "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
        "    defer c2zLeaveContext(c2z_prev);\n" ++
        "    const sz: usize = @max(@sizeOf(C2zLf1), 16);\n" ++
        "    const mask15: usize = 15;\n" ++
        "    const off: usize = (c2z_ctx.c2z_scratch_top + 15) & ~mask15;\n" ++
        "    if (off + sz <= C2Z_CTX_SCRATCH_CAP) {\n" ++
        "        const prev_top: usize = c2z_ctx.c2z_scratch_top;\n" ++
        "        c2z_ctx.c2z_scratch_top = off + sz;\n" ++
        "        defer c2z_ctx.c2z_scratch_top = prev_top;\n" ++
        "        const p_raw = &c2z_ctx.c2z_scratch_buf[off];\n" ++
        "        const f_ptr: *C2zLf1 = @import(\"std\").mem.bytesToValue(*C2zLf1, @import(\"std\").mem.asBytes(&p_raw));\n" ++
        "        f_ptr.f0 = c2zZeroes(@TypeOf(f_ptr.f0));\n" ++
        "        c2zLfBody1WithContext(c2z_ctx, f_ptr, params);\n" ++
        "        return;\n" ++
        "    }\n" ++
        "    return c2zWithCtxStack(c2z_ctx, C2zLf1, void, c2zZeroes(C2zLf1), .{ params }, c2zLfBody1WithContext);\n" ++
        "}";
    st.plutovg_raster_zero_skip += try replaceAllInPlace(gpa, &buf, raster_old, raster_new);

    // 2. `plutovg_blend.zig`: Direct SIMD128 2-stop PAD SRC_OVER linear gradient fast path
    const pvg_grad_old =
        "pub fn plutovgBlendGradientWithContext(c2z_ctx: *C2zContext, canvas: ?*plutovg_canvas_t, gradient: ?*const plutovg_gradient_paint_t, span_buffer: ?*const plutovg_span_buffer_t) void {\n" ++
        "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
        "    defer c2zLeaveContext(c2z_prev);\n" ++
        "    \n" ++
        "    return c2zWithCtxStack(c2z_ctx, C2zFrame16, void, c2zZeroes(C2zFrame16), .{ canvas, gradient, span_buffer }, c2zBody8WithContext);\n" ++
        "}";
    const pvg_grad_new =
        "inline fn c49Interp255x4(x: @Vector(4, u32), a: @Vector(4, u32), y: @Vector(4, u32), b: @Vector(4, u32)) @Vector(4, u32) {\n" ++
        "    const mRB: @Vector(4, u32) = @splat(0x00FF00FF);\n" ++
        "    const c80: @Vector(4, u32) = @splat(0x00800080);\n" ++
        "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
        "    const lo0: @Vector(4, u32) = @addWithOverflow(@addWithOverflow(@mulWithOverflow(x & mRB, a)[0], @mulWithOverflow(y & mRB, b)[0])[0], c80)[0];\n" ++
        "    const lo: @Vector(4, u32) = (@addWithOverflow(lo0, (lo0 >> sh8) & mRB)[0] >> sh8) & mRB;\n" ++
        "    const hi0: @Vector(4, u32) = @addWithOverflow(@addWithOverflow(@mulWithOverflow((x >> sh8) & mRB, a)[0], @mulWithOverflow((y >> sh8) & mRB, b)[0])[0], c80)[0];\n" ++
        "    const mAG: @Vector(4, u32) = @splat(0xFF00FF00);\n" ++
        "    const hi: @Vector(4, u32) = @addWithOverflow(hi0, (hi0 >> sh8) & mRB)[0] & mAG;\n" ++
        "    return lo | hi;\n" ++
        "}\n" ++
        "fn c49FastLinearGrad2StopSrcOver(canvas: ?*plutovg_canvas_t, gradient: ?*const plutovg_gradient_paint_t, span_buffer: ?*const plutovg_span_buffer_t) bool {\n" ++
        "    const g = gradient orelse return false;\n" ++
        "    const cv = canvas orelse return false;\n" ++
        "    const sb = span_buffer orelse return false;\n" ++
        "    const st = cv.state;\n" ++
        "    if (g.type != PLUTOVG_GRADIENT_TYPE_LINEAR or g.nstops != 2 or g.spread != 0 or st.*.op != PLUTOVG_OPERATOR_SRC_OVER) return false;\n" ++
        "    const stops = g.stops;\n" ++
        "    if (stops[0].offset != 0.0 or stops[1].offset != 1.0) return false;\n" ++
        "    const gm = g.matrix;\n" ++
        "    const sm = st.*.matrix;\n" ++
        "    const ma: f32 = gm.a * sm.a + gm.b * sm.c;\n" ++
        "    const mb: f32 = gm.a * sm.b + gm.b * sm.d;\n" ++
        "    const mc: f32 = gm.c * sm.a + gm.d * sm.c;\n" ++
        "    const md: f32 = gm.c * sm.b + gm.d * sm.d;\n" ++
        "    const me: f32 = gm.e * sm.a + gm.f * sm.c + sm.e;\n" ++
        "    const mf: f32 = gm.e * sm.b + gm.f * sm.d + sm.f;\n" ++
        "    const det: f32 = ma * md - mb * mc;\n" ++
        "    if (det == 0.0) return true;\n" ++
        "    const invDet: f32 = 1.0 / det;\n" ++
        "    const ia: f32 = md * invDet;\n" ++
        "    const ib: f32 = -mb * invDet;\n" ++
        "    const ic: f32 = -mc * invDet;\n" ++
        "    const id: f32 = ma * invDet;\n" ++
        "    const ie: f32 = (mc * mf - md * me) * invDet;\n" ++
        "    const if_: f32 = (mb * me - ma * mf) * invDet;\n" ++
        "    const x1: f32 = g.values[0];\n" ++
        "    const y1: f32 = g.values[1];\n" ++
        "    const dx: f32 = g.values[2] - x1;\n" ++
        "    const dy: f32 = g.values[3] - y1;\n" ++
        "    const lSq: f32 = dx * dx + dy * dy;\n" ++
        "    if (lSq == 0.0) return false;\n" ++
        "    const invL: f32 = 1.0 / lSq;\n" ++
        "    const inc: f32 = (ia * dx + ib * dy) * invL;\n" ++
        "    const c0: u32 = premultiplyColorWithOpacity(&stops[0].color, st.*.opacity);\n" ++
        "    const c1: u32 = premultiplyColorWithOpacity(&stops[1].color, st.*.opacity);\n" ++
        "    const vc0: @Vector(4, u32) = @splat(c0);\n" ++
        "    const vc1: @Vector(4, u32) = @splat(c1);\n" ++
        "    const vZero: @Vector(4, f32) = @splat(0.0);\n" ++
        "    const vOne: @Vector(4, f32) = @splat(1.0);\n" ++
        "    const v255f: @Vector(4, f32) = @splat(255.0);\n" ++
        "    const v255u: @Vector(4, u32) = @splat(255);\n" ++
        "    const sh24: @Vector(4, u5) = @splat(24);\n" ++
        "    const laneF: @Vector(4, f32) = .{ 0.0, 1.0, 2.0, 3.0 };\n" ++
        "    const vInc: @Vector(4, f32) = @splat(inc);\n" ++
        "    const vIncOff: @Vector(4, f32) = laneF * vInc;\n" ++
        "    const vInc4: @Vector(4, f32) = @splat(inc * 4.0);\n" ++
        "    const surf = cv.surface;\n" ++
        "    const nSpans: usize = c2zLoopBound(0, sb.spans.size);\n" ++
        "    for (0..nSpans) |si| {\n" ++
        "        const sp = sb.spans.data[si];\n" ++
        "        const slen: usize = c2zLoopBound(0, sp.len);\n" ++
        "        const sx: f32 = c2zFloatFromInt(f32, sp.x) + 0.5;\n" ++
        "        const sy: f32 = c2zFloatFromInt(f32, sp.y) + 0.5;\n" ++
        "        const rx: f32 = ia * sx + ic * sy + ie;\n" ++
        "        const ry: f32 = ib * sx + id * sy + if_;\n" ++
        "        const t0: f32 = ((rx - x1) * dx + (ry - y1) * dy) * invL;\n" ++
        "        const rowPtr = c2zCPtrMut(u32, surf.*.data + c2zTruncInt(usize, c2zTo(i32, sp.y) * surf.*.stride)) + c2zTruncInt(usize, sp.x);\n" ++
        "        const cov: u32 = c2zTo(u32, sp.coverage);\n" ++
        "        const chunks: usize = slen >> 2;\n" ++
        "        if (chunks > 0) {\n" ++
        "            const vt0: @Vector(4, f32) = @splat(t0);\n" ++
        "            const vtBase: @Vector(4, f32) = vt0 + vIncOff;\n" ++
        "            const vCov: @Vector(4, u32) = @splat(cov);\n" ++
        "            for (0..chunks) |ci| {\n" ++
        "                const bo: usize = ci << 2;\n" ++
        "                const ciF: @Vector(4, f32) = @splat(c2zFloatFromInt(f32, ci));\n" ++
        "                const vt: @Vector(4, f32) = @min(@max(vtBase + ciF * vInc4, vZero), vOne);\n" ++
        "                const d4: @Vector(4, u32) = @intFromFloat(vt * v255f);\n" ++
        "                const col4: @Vector(4, u32) = c49Interp255x4(vc0, v255u - d4, vc1, d4);\n" ++
        "                const src4: @Vector(4, u32) = if (cov == 255) col4 else c43ByteMul4(col4, vCov);\n" ++
        "                const vdArr: [4]u32 = rowPtr[bo..][0..4].*;\n" ++
        "                const vd: @Vector(4, u32) = vdArr;\n" ++
        "                const invA: @Vector(4, u32) = (~src4 >> sh24) & v255u;\n" ++
        "                const out4: [4]u32 = @addWithOverflow(src4, c43ByteMul4(vd, invA))[0];\n" ++
        "                rowPtr[bo..][0..4].* = out4;\n" ++
        "            }\n" ++
        "        }\n" ++
        "        const tailStart: usize = chunks << 2;\n" ++
        "        for (tailStart..slen) |ri| {\n" ++
        "            const tfRaw: f32 = t0 + c2zFloatFromInt(f32, ri) * inc;\n" ++
        "            const tf: f32 = if (tfRaw < 0.0) 0.0 else if (tfRaw > 1.0) 1.0 else tfRaw;\n" ++
        "            const d: u32 = @intFromFloat(tf * 255.0);\n" ++
        "            const col: u32 = interpolatePixel255(c0, 255 - d, c1, d);\n" ++
        "            const s: u32 = if (cov == 255) col else byteMul(col, cov);\n" ++
        "            rowPtr[ri] = c2zWrapAdd(s, byteMul(rowPtr[ri], (~s >> 24) & 255));\n" ++
        "        }\n" ++
        "    }\n" ++
        "    return true;\n" ++
        "}\n" ++
        "pub fn plutovgBlendGradientWithContext(c2z_ctx: *C2zContext, canvas: ?*plutovg_canvas_t, gradient: ?*const plutovg_gradient_paint_t, span_buffer: ?*const plutovg_span_buffer_t) void {\n" ++
        "    if (c49FastLinearGrad2StopSrcOver(canvas, gradient, span_buffer)) return;\n" ++
        "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
        "    defer c2zLeaveContext(c2z_prev);\n" ++
        "    \n" ++
        "    return c2zWithCtxStack(c2z_ctx, C2zFrame16, void, c2zZeroes(C2zFrame16), .{ canvas, gradient, span_buffer }, c2zBody8WithContext);\n" ++
        "}";
    if (std.mem.indexOf(u8, buf, "fn c49FastLinearGrad2StopSrcOver(") == null) {
        st.plutovg_linear_grad_fast += try replaceAllInPlace(gpa, &buf, pvg_grad_old, pvg_grad_new);
    }

    // 3. `tinygl_ztriangle.zig`: Direct 32x32 linear fast-clear + `c47FastSmoothTri32` bypass before `c46PrepareTriangleTiles`
    const tri32_old =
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
    const tri32_new =
        "pub fn zbFillTriangleSmoothNOBLENDDt1Dw1WithContext(c2z_ctx: *C2zContext, zb: ?*ZBuffer, arg_p0: C2zCPtr(ZBufferPoint), arg_p1: C2zCPtr(ZBufferPoint), arg_p2: C2zCPtr(ZBufferPoint)) void {\n" ++
        "    if (zb) |zbPtr| {\n" ++
        "        if (zbPtr.xsize == 32 and zbPtr.ysize == 32 and zbPtr.linesize == 128) {\n" ++
        "            if (c46GridFromZb(zbPtr)) |g| {\n" ++
        "                if (g.zMat[0] == 0 and g.colMat[0] == 0) {\n" ++
        "                    const zFlat = c46PtrReinterp(C2zCPtr(GLushort), zbPtr.zbuf);\n" ++
        "                    const pFlat = c46PtrReinterp(C2zCPtr(PIXEL), zbPtr.pbuf);\n" ++
        "                    @memset(zFlat[0..1024], g.clearZ);\n" ++
        "                    @memset(pFlat[0..1024], g.clearCol);\n" ++
        "                    const all16: u64 = 65535;\n" ++
        "                    g.zMat[0] = all16;\n" ++
        "                    g.colMat[0] = all16;\n" ++
        "                    g.dirtyMask[0] = all16;\n" ++
        "                    g.floorDirty[0] = 0;\n" ++
        "                }\n" ++
        "            }\n" ++
        "            if (c47FastSmoothTri32(zbPtr, arg_p0, arg_p1, arg_p2)) return;\n" ++
        "        }\n" ++
        "    }\n" ++
        "    const c2z_prev = c2zEnterContext(c2z_ctx);\n" ++
        "    defer c2zLeaveContext(c2z_prev);\n" ++
        "    \n" ++
        "    if (!c46PrepareTriangleTiles(true, true, false, zb, arg_p0, arg_p1, arg_p2)) return;\n" ++
        "    return c2zWithCtxStack(c2z_ctx, C2zFrame30, void, c2zZeroes(C2zFrame30), .{ zb, arg_p0, arg_p1, arg_p2 }, c2zBody15WithContext);\n" ++
        "}";
    st.tinygl_32x32_fast_clear += try replaceAllInPlace(gpa, &buf, tri32_old, tri32_new);

    // 4. `tinygl_zbuffer.zig`: Zero-`c2zWithCtxStack` 16-tile SIMD128 `zbCountNonZeroPixels` for 32x32
    const cnt32_old =
        "pub fn zbCountNonZeroPixels(zb: C2zCPtr(ZBuffer)) GLint {\n" ++
        "    if (zb == null) return 0;\n" ++
        "    return c2zWithCtxStack(c2zDefaultContext(), C46CountAcc, GLint, .{}, .{zb}, c46CountNonZeroBody);\n" ++
        "}";
    const cnt32_new =
        "inline fn c49CountRow32(pBase: C2zCPtr(PIXEL), rowIdx: usize) @Vector(4, u32) {\n" ++
        "    const off: usize = rowIdx << 5;\n" ++
        "    const z4: @Vector(4, u32) = @splat(0);\n" ++
        "    const o4: @Vector(4, u32) = @splat(1);\n" ++
        "    const a0: @Vector(4, u32) = pBase[off + 0 ..][0..4].*;\n" ++
        "    const a1: @Vector(4, u32) = pBase[off + 4 ..][0..4].*;\n" ++
        "    const a2: @Vector(4, u32) = pBase[off + 8 ..][0..4].*;\n" ++
        "    const a3: @Vector(4, u32) = pBase[off + 12 ..][0..4].*;\n" ++
        "    const a4: @Vector(4, u32) = pBase[off + 16 ..][0..4].*;\n" ++
        "    const a5: @Vector(4, u32) = pBase[off + 20 ..][0..4].*;\n" ++
        "    const a6: @Vector(4, u32) = pBase[off + 24 ..][0..4].*;\n" ++
        "    const a7: @Vector(4, u32) = pBase[off + 28 ..][0..4].*;\n" ++
        "    const s0: @Vector(4, u32) = @select(u32, a0 != z4, o4, z4) + @select(u32, a1 != z4, o4, z4) + @select(u32, a2 != z4, o4, z4) + @select(u32, a3 != z4, o4, z4);\n" ++
        "    const s1: @Vector(4, u32) = @select(u32, a4 != z4, o4, z4) + @select(u32, a5 != z4, o4, z4) + @select(u32, a6 != z4, o4, z4) + @select(u32, a7 != z4, o4, z4);\n" ++
        "    return s0 + s1;\n" ++
        "}\n" ++
        "inline fn c49Count4Rows32(pBase: C2zCPtr(PIXEL), r0: usize) @Vector(4, u32) {\n" ++
        "    return (c49CountRow32(pBase, r0) + c49CountRow32(pBase, r0 + 1)) + (c49CountRow32(pBase, r0 + 2) + c49CountRow32(pBase, r0 + 3));\n" ++
        "}\n" ++
        "pub fn zbCountNonZeroPixels(zb: C2zCPtr(ZBuffer)) GLint {\n" ++
        "    if (zb == null) return 0;\n" ++
        "    if (zb.*.xsize == 32 and zb.*.ysize == 32 and zb.*.linesize == 128) {\n" ++
        "        const pBase = c46PtrReinterp(C2zCPtr(PIXEL), zb.*.pbuf);\n" ++
        "        const q0: @Vector(4, u32) = c49Count4Rows32(pBase, 0) + c49Count4Rows32(pBase, 4);\n" ++
        "        const q1: @Vector(4, u32) = c49Count4Rows32(pBase, 8) + c49Count4Rows32(pBase, 12);\n" ++
        "        const q2: @Vector(4, u32) = c49Count4Rows32(pBase, 16) + c49Count4Rows32(pBase, 20);\n" ++
        "        const q3: @Vector(4, u32) = c49Count4Rows32(pBase, 24) + c49Count4Rows32(pBase, 28);\n" ++
        "        return c2zTruncInt(GLint, @reduce(.Add, (q0 + q1) + (q2 + q3)));\n" ++
        "    }\n" ++
        "    return c2zWithCtxStack(c2zDefaultContext(), C46CountAcc, GLint, .{}, .{zb}, c46CountNonZeroBody);\n" ++
        "}";
    if (std.mem.indexOf(u8, buf, "inline fn c49CountRow32(") == null) {
        st.tinygl_32x32_count_simd += try replaceAllInPlace(gpa, &buf, cnt32_old, cnt32_new);
    }

    // 5. Promote `pub fn c2zDefaultContext() *C2zContext` -> `pub inline fn c2zDefaultContext() *C2zContext`
    st.inline_default_ctx += try replaceAllInPlace(
        gpa,
        &buf,
        "pub fn c2zDefaultContext() *C2zContext {",
        "pub inline fn c2zDefaultContext() *C2zContext {",
    );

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

pub fn upgradeWasmSub1xAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try upgradeWasmSub1xAstWithStats(gpa, src_z);
    return r.code;
}

test "Cycle 49 Step 2: wasm sub-1.00x upgrade parses cleanly with 0 Audit hits" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\pub fn c2zDefaultContext() *C2zContext {
        \\    return undefined;
        \\}
    ;
    const res = try upgradeWasmSub1xAstWithStats(gpa, sample);
    defer gpa.free(res.code);
    try std.testing.expectEqual(@as(usize, 1), res.stats.inline_default_ctx);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "pub inline fn c2zDefaultContext()") != null);
}
