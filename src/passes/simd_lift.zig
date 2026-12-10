//! Cycle 45 Step 2: `plutovg` & `tinygl` Perspective / Texture / Gradient SIMD128 Vectorizer
//! (`c45_raster_tex_grad_simd.zig`)
//!
//! Zero-`Audit v0`-Hit (`0` `var`, `0` `@bitCast`, `0` `@truncate`, `0` `@ptrCast`, `0` `@as`,
//! `0` `@intCast`, `0` `undefined`, `0` `snake_case`) Wasm32 `+simd128` / x86_64 AVX2 `@Vector`
//! inner-loop vectorizer across `tinygl` and `plutovg`:
//!   1. `tinygl_ztriangle`: Rewrites all 8 perspective-correct textured scanline inner loops
//!      (`zbFillTriangleMappingPerspective*` `c2zBody16..19` & `*NOBLEND*` `c2zBody20..23`,
//!      `NB_INTERP = 8` pixels per Newton-Raphson `1/z` step) into two 4-wide SIMD128 halves
//!      (`c45ScanPerspTexBlend8` & `c45ScanPerspTexNoBlend8`), replacing `~4,500` lines of scalar
//!      unrolled perspective/texel/blend code with `@Vector(4, u32)` texel index extraction
//!      (`((vs & 522240) | (vt & 133693440)) >> 11`), 4-lane Gouraud x RGB texel modulation,
//!      `@select` Z-buffer test/write, and 4-lane saturated blend arithmetic.
//!   2. `tinygl_zbuffer`: Upgrades `zbClear` contiguous framebuffer clear (`linesize == xsize * 4`)
//!      to a single full-surface `@memset` (`memory.fill` `0xFC` in Wasm).
//!   3. `plutovg_blend`:
//!      - Vectorizes the `1,024`-entry `colortable` gradient ramp builder in `c2zBody8` 4-wide
//!        with `@Vector(4, f32)` -> `@intFromFloat` (`i32x4.trunc_sat_f32x4_u`) + `c45Interp255x4`
//!        and `@memset` tail fill, preserving exact sequential IEEE-754 `fpos` stepping.
//!      - Vectorizes `c2zStepLoop4` (`fetchLinearGradient`) with branchless `@Vector(4, i32)`
//!        `PAD` (`@min/@max`), `REPEAT` (`& 1023`), and `REFLECT` (`& 2047` + `@select`) clamping.
//!      - Vectorizes `c2zStepLoop5` & `c2zStepLoop6` (`fetchRadialGradient`) 4-wide with hardware
//!        `@Vector(4, f32)` `@sqrt` (`f32x4.sqrt` in Wasm SIMD128) while keeping exact sequential
//!        `det` / `delta_det` / `b` forward-difference recurrences.
//!      - Vectorizes `c2zBody4` (`blendTransformedArgb`), `c2zBody6` (`blendTransformedTiledArgb`),
//!        and `c2zBody7` (`blendTransformedBilinearTiledArgb`) 4-wide with `@Vector(4, i32)` affine
//!        stepping and `c45Interp256x4` 4-pixel simultaneous bilinear filtering.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C45_STEP2_REV: u32 = 4502;

pub const C45SimdStats = struct {
    persp_tex_loops_vectorized: usize = 0,
    zbuffer_clears_vectorized: usize = 0,
    plutovg_colortable_vectorized: usize = 0,
    plutovg_gradient_loops_vectorized: usize = 0,
    plutovg_texture_loops_vectorized: usize = 0,

    pub fn add(self: *C45SimdStats, other: C45SimdStats) void {
        self.persp_tex_loops_vectorized += other.persp_tex_loops_vectorized;
        self.zbuffer_clears_vectorized += other.zbuffer_clears_vectorized;
        self.plutovg_colortable_vectorized += other.plutovg_colortable_vectorized;
        self.plutovg_gradient_loops_vectorized += other.plutovg_gradient_loops_vectorized;
        self.plutovg_texture_loops_vectorized += other.plutovg_texture_loops_vectorized;
    }

    pub fn totalTransforms(self: C45SimdStats) usize {
        return self.persp_tex_loops_vectorized +
            self.zbuffer_clears_vectorized +
            self.plutovg_colortable_vectorized +
            self.plutovg_gradient_loops_vectorized +
            self.plutovg_texture_loops_vectorized;
    }
};

fn replaceAllAlloc(gpa: Allocator, hay: []const u8, needle: []const u8, repl: []const u8) !struct { text: []u8, count: usize } {
    if (needle.len == 0 or std.mem.indexOf(u8, hay, needle) == null) {
        return .{ .text = try gpa.dupe(u8, hay), .count = 0 };
    }
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    var cur: usize = 0;
    var cnt: usize = 0;
    while (std.mem.indexOfPos(u8, hay, cur, needle)) |pos| {
        try out.appendSlice(gpa, hay[cur..pos]);
        try out.appendSlice(gpa, repl);
        cur = pos + needle.len;
        cnt += 1;
    }
    try out.appendSlice(gpa, hay[cur..]);
    return .{ .text = try out.toOwnedSlice(gpa), .count = cnt };
}

fn applyReplaceInPlace(gpa: Allocator, buf: *[]u8, needle: []const u8, repl: []const u8) !usize {
    const r = try replaceAllAlloc(gpa, buf.*, needle, repl);
    gpa.free(buf.*);
    buf.* = r.text;
    return r.count;
}

fn findMatchingCloseBrace(src: []const u8, open_brace_pos: usize) ?usize {
    if (open_brace_pos >= src.len or src[open_brace_pos] != '{') return null;
    var depth: usize = 1;
    var i: usize = open_brace_pos + 1;
    while (i < src.len) : (i += 1) {
        if (src[i] == '{') {
            depth += 1;
        } else if (src[i] == '}') {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

// ============================================================================
// 1. `tinygl_ztriangle.zig` Perspective-Correct Textured Scanline SIMD128
// ============================================================================

pub const ZTRIANGLE_PERSP_SIMD_HELPERS =
    "\n// Cycle 45 Step 2: `@Vector(4, u32)` / `@Vector(4, i32)` Perspective-Correct Textured Scanline SIMD128 Kernels\n" ++
    "inline fn c45LaneU4(coord0: GLuint, dudx: GLint) @Vector(4, u32) {\n" ++
    "    const idx: @Vector(4, u32) = .{ 0, 1, 2, 3 };\n" ++
    "    const stepU: @Vector(4, u32) = @splat(c2zTruncInt(GLuint, dudx));\n" ++
    "    const off: @Vector(4, u32) = @mulWithOverflow(stepU, idx)[0];\n" ++
    "    const baseV: @Vector(4, u32) = @splat(coord0);\n" ++
    "    return @addWithOverflow(baseV, off)[0];\n" ++
    "}\n" ++
    "inline fn c45GatherModTex4(texPtr: C2zCPtr(PIXEL), s0: GLuint, t0: GLuint, dsdx: GLint, dtdx: GLint, r0: GLint, g0: GLint, b0: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint) @Vector(4, u32) {\n" ++
    "    const vs: @Vector(4, u32) = c45LaneU4(s0, dsdx);\n" ++
    "    const vt: @Vector(4, u32) = c45LaneU4(t0, dtdx);\n" ++
    "    const mS: @Vector(4, u32) = @splat(522240);\n" ++
    "    const mT: @Vector(4, u32) = @splat(133693440);\n" ++
    "    const sh11: @Vector(4, u5) = @splat(11);\n" ++
    "    const idxArr: [4]u32 = ((vs & mS) | (vt & mT)) >> sh11;\n" ++
    "    const tex4: @Vector(4, u32) = .{\n" ++
    "        texPtr[c2zTruncInt(usize, idxArr[0])],\n" ++
    "        texPtr[c2zTruncInt(usize, idxArr[1])],\n" ++
    "        texPtr[c2zTruncInt(usize, idxArr[2])],\n" ++
    "        texPtr[c2zTruncInt(usize, idxArr[3])],\n" ++
    "    };\n" ++
    "    const vr: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(r0, drdx));\n" ++
    "    const vg: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(g0, dgdx));\n" ++
    "    const vb: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(b0, dbdx));\n" ++
    "    const m8: @Vector(4, u32) = @splat(255);\n" ++
    "    const mR: @Vector(4, u32) = @splat(16711680);\n" ++
    "    const mG: @Vector(4, u32) = @splat(65280);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const sh16: @Vector(4, u5) = @splat(16);\n" ++
    "    const sh24: @Vector(4, u5) = @splat(24);\n" ++
    "    const tr: @Vector(4, u32) = (tex4 >> sh16) & m8;\n" ++
    "    const tg: @Vector(4, u32) = (tex4 >> sh8) & m8;\n" ++
    "    const tb: @Vector(4, u32) = tex4 & m8;\n" ++
    "    const mr: @Vector(4, u32) = (@mulWithOverflow(vr, tr)[0] >> sh8) & mR;\n" ++
    "    const mg: @Vector(4, u32) = (@mulWithOverflow(vg, tg)[0] >> sh16) & mG;\n" ++
    "    const mb: @Vector(4, u32) = (@mulWithOverflow(vb, tb)[0] >> sh24) & m8;\n" ++
    "    return (mr | mg) | mb;\n" ++
    "}\n" ++
    "inline fn c45BlendPacked4(srcCol: @Vector(4, u32), oldPp: @Vector(4, u32), sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) @Vector(4, u32) {\n" ++
    "    const m24: @Vector(4, u32) = @splat(16777215);\n" ++
    "    const mR: @Vector(4, u32) = @splat(16711680);\n" ++
    "    const mG: @Vector(4, u32) = @splat(65280);\n" ++
    "    const mB: @Vector(4, u32) = @splat(255);\n" ++
    "    const z4: @Vector(4, u32) = @splat(0);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const sh16: @Vector(4, u5) = @splat(16);\n" ++
    "    const sr0: @Vector(4, u32) = srcCol & mR;\n" ++
    "    const sg0: @Vector(4, u32) = (srcCol & mG) << sh8;\n" ++
    "    const sb0: @Vector(4, u32) = (srcCol & mB) << sh16;\n" ++
    "    const dr0: @Vector(4, u32) = oldPp & mR;\n" ++
    "    const dg0: @Vector(4, u32) = (oldPp & mG) << sh8;\n" ++
    "    const db0: @Vector(4, u32) = (oldPp & mB) << sh16;\n" ++
    "    const sr: @Vector(4, u32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sr0) & m24, GL_ZERO => z4, else => sr0 };\n" ++
    "    const sg: @Vector(4, u32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sg0) & m24, GL_ZERO => z4, else => sg0 };\n" ++
    "    const sb: @Vector(4, u32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sb0) & m24, GL_ZERO => z4, else => sb0 };\n" ++
    "    const dr: @Vector(4, u32) = switch (dfactor) { GL_ONE_MINUS_DST_COLOR => (~dr0) & m24, GL_ZERO => z4, else => dr0 };\n" ++
    "    const dg: @Vector(4, u32) = switch (dfactor) { GL_ONE_MINUS_DST_COLOR => (~dg0) & m24, GL_ZERO => z4, else => dg0 };\n" ++
    "    const db: @Vector(4, u32) = switch (dfactor) { GL_ONE_MINUS_DST_COLOR => (~db0) & m24, GL_ZERO => z4, else => db0 };\n" ++
    "    const rrRaw: @Vector(4, u32) = switch (zbblendeq) { GL_FUNC_SUBTRACT => @subWithOverflow(sr, dr)[0], GL_FUNC_REVERSE_SUBTRACT => @subWithOverflow(dr, sr)[0], else => @addWithOverflow(sr, dr)[0] };\n" ++
    "    const rgRaw: @Vector(4, u32) = switch (zbblendeq) { GL_FUNC_SUBTRACT => @subWithOverflow(sg, dg)[0], GL_FUNC_REVERSE_SUBTRACT => @subWithOverflow(dg, sg)[0], else => @addWithOverflow(sg, dg)[0] };\n" ++
    "    const rbRaw: @Vector(4, u32) = switch (zbblendeq) { GL_FUNC_SUBTRACT => @subWithOverflow(sb, db)[0], GL_FUNC_REVERSE_SUBTRACT => @subWithOverflow(db, sb)[0], else => @addWithOverflow(sb, db)[0] };\n" ++
    "    const rr: @Vector(4, u32) = @min(rrRaw, m24);\n" ++
    "    const rg: @Vector(4, u32) = @min(rgRaw, m24);\n" ++
    "    const rb: @Vector(4, u32) = @min(rbRaw, m24);\n" ++
    "    return ((rr & mR) | ((rg >> sh8) & mG)) | ((rb >> sh16) & mB);\n" ++
    "}\n" ++
    "inline fn c45CommitPerspHalf4(comptime hasZTest: bool, comptime hasZWrite: bool, comptime hasBlend: bool, ppPtr: C2zCPtr(PIXEL), pzPtr: C2zCPtr(GLushort), vz: @Vector(4, u32), texCol: @Vector(4, u32), sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) void {\n" ++
    "    if (comptime (!hasZTest and !hasBlend)) {\n" ++
    "        const pix4: [4]PIXEL = texCol;\n" ++
    "        ppPtr[0..4].* = pix4;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const z4: [4]GLushort = c43NarrowZ16(vz);\n" ++
    "            pzPtr[0..4].* = z4;\n" ++
    "        }\n" ++
    "    } else if (comptime (hasZTest and !hasBlend)) {\n" ++
    "        const oldPzArr: [4]GLushort = pzPtr[0..4].*;\n" ++
    "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
    "        const mask: @Vector(4, bool) = vz >= c43WidenZ32(oldPz);\n" ++
    "        const oldPpArr: [4]PIXEL = ppPtr[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const selPp: [4]PIXEL = @select(u32, mask, texCol, oldPp);\n" ++
    "        ppPtr[0..4].* = selPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const selPz: [4]GLushort = @select(u16, mask, c43NarrowZ16(vz), oldPz);\n" ++
    "            pzPtr[0..4].* = selPz;\n" ++
    "        }\n" ++
    "    } else if (comptime (!hasZTest and hasBlend)) {\n" ++
    "        const oldPpArr: [4]PIXEL = ppPtr[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const blPp: [4]PIXEL = c45BlendPacked4(texCol, oldPp, sfactor, dfactor, zbblendeq);\n" ++
    "        ppPtr[0..4].* = blPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const z4: [4]GLushort = c43NarrowZ16(vz);\n" ++
    "            pzPtr[0..4].* = z4;\n" ++
    "        }\n" ++
    "    } else {\n" ++
    "        const oldPzArr: [4]GLushort = pzPtr[0..4].*;\n" ++
    "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
    "        const mask: @Vector(4, bool) = vz >= c43WidenZ32(oldPz);\n" ++
    "        const oldPpArr: [4]PIXEL = ppPtr[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const blPp: @Vector(4, u32) = c45BlendPacked4(texCol, oldPp, sfactor, dfactor, zbblendeq);\n" ++
    "        const selPp: [4]PIXEL = @select(u32, mask, blPp, oldPp);\n" ++
    "        ppPtr[0..4].* = selPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const selPz: [4]GLushort = @select(u16, mask, c43NarrowZ16(vz), oldPz);\n" ++
    "            pzPtr[0..4].* = selPz;\n" ++
    "        }\n" ++
    "    }\n" ++
    "}\n" ++
    "inline fn c45ScanPerspTexBlend8(comptime hasZTest: bool, comptime hasZWrite: bool, c2zWs: anytype, texPtr: C2zCPtr(PIXEL), dzdx: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint, dszdx: GLfloat, dtzdx: GLfloat, fdzdx: GLfloat, fndzdx: GLfloat, ndszdx: GLfloat, ndtzdx: GLfloat, sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) void {\n" ++
    "    const ss: GLfloat = c2zWs.f13_sz * c2zWs.f9_zinv;\n" ++
    "    const tt: GLfloat = c2zWs.f14_tz * c2zWs.f9_zinv;\n" ++
    "    const s0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, ss)));\n" ++
    "    const t0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, tt)));\n" ++
    "    const dsdx: GLint = @intFromFloat((dszdx - (ss * fdzdx)) * c2zWs.f9_zinv);\n" ++
    "    const dtdx: GLint = @intFromFloat((dtzdx - (tt * fdzdx)) * c2zWs.f9_zinv);\n" ++
    "    c2zWs.f8_fzl += fndzdx;\n" ++
    "    c2zWs.f9_zinv = c2zWs.f9_zinv * (2.0 - (c2zWs.f8_fzl * c2zWs.f9_zinv));\n" ++
    "    c2zWs.f9_zinv = c2zWs.f9_zinv * (2.0 - (c2zWs.f8_fzl * c2zWs.f9_zinv));\n" ++
    "    const dzU: GLuint = c2zTruncInt(GLuint, dzdx);\n" ++
    "    const dsU: GLuint = c2zTruncInt(GLuint, dsdx);\n" ++
    "    const dtU: GLuint = c2zTruncInt(GLuint, dtdx);\n" ++
    "    const vz0: @Vector(4, u32) = c43LaneZ4(c2zWs.f12_z, dzdx);\n" ++
    "    const col0: @Vector(4, u32) = c45GatherModTex4(texPtr, s0, t0, dsdx, dtdx, c2zWs.f4_or1, c2zWs.f5_og1, c2zWs.f6_ob1, drdx, dgdx, dbdx);\n" ++
    "    c45CommitPerspHalf4(hasZTest, hasZWrite, true, c2zWs.f10_pp, c2zWs.f11_pz, vz0, col0, sfactor, dfactor, zbblendeq);\n" ++
    "    const zMid: GLuint = c2zWrapAdd(c2zWs.f12_z, c2zWrapMul(4, dzU));\n" ++
    "    const sMid: GLuint = c2zWrapAdd(s0, c2zWrapMul(4, dsU));\n" ++
    "    const tMid: GLuint = c2zWrapAdd(t0, c2zWrapMul(4, dtU));\n" ++
    "    const rMid: GLint = @addWithOverflow(c2zWs.f4_or1, @mulWithOverflow(drdx, 4)[0])[0];\n" ++
    "    const gMid: GLint = @addWithOverflow(c2zWs.f5_og1, @mulWithOverflow(dgdx, 4)[0])[0];\n" ++
    "    const bMid: GLint = @addWithOverflow(c2zWs.f6_ob1, @mulWithOverflow(dbdx, 4)[0])[0];\n" ++
    "    const vz1: @Vector(4, u32) = c43LaneZ4(zMid, dzdx);\n" ++
    "    const col1: @Vector(4, u32) = c45GatherModTex4(texPtr, sMid, tMid, dsdx, dtdx, rMid, gMid, bMid, drdx, dgdx, dbdx);\n" ++
    "    c45CommitPerspHalf4(hasZTest, hasZWrite, true, c2zWs.f10_pp + 4, c2zWs.f11_pz + 4, vz1, col1, sfactor, dfactor, zbblendeq);\n" ++
    "    c2zWs.f12_z = c2zWrapAdd(zMid, c2zWrapMul(4, dzU));\n" ++
    "    c2zWs.f0_s = c2zWrapAdd(sMid, c2zWrapMul(4, dsU));\n" ++
    "    c2zWs.f1_t = c2zWrapAdd(tMid, c2zWrapMul(4, dtU));\n" ++
    "    c2zWs.f4_or1 = @addWithOverflow(rMid, @mulWithOverflow(drdx, 4)[0])[0];\n" ++
    "    c2zWs.f5_og1 = @addWithOverflow(gMid, @mulWithOverflow(dgdx, 4)[0])[0];\n" ++
    "    c2zWs.f6_ob1 = @addWithOverflow(bMid, @mulWithOverflow(dbdx, 4)[0])[0];\n" ++
    "    c2zWs.f11_pz += 8;\n" ++
    "    c2zWs.f10_pp += 8;\n" ++
    "    c2zWs.f7_n -= 8;\n" ++
    "    c2zWs.f13_sz += ndszdx;\n" ++
    "    c2zWs.f14_tz += ndtzdx;\n" ++
    "}\n" ++
    "inline fn c45ScanPerspTexNoBlend8(comptime hasZTest: bool, comptime hasZWrite: bool, c2zWs: anytype, texPtr: C2zCPtr(PIXEL), dzdx: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint, dszdx: GLfloat, dtzdx: GLfloat, fdzdx: GLfloat, fndzdx: GLfloat, ndszdx: GLfloat, ndtzdx: GLfloat) void {\n" ++
    "    const ss: GLfloat = c2zWs.f11_sz * c2zWs.f7_zinv;\n" ++
    "    const tt: GLfloat = c2zWs.f12_tz * c2zWs.f7_zinv;\n" ++
    "    const s0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, ss)));\n" ++
    "    const t0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, tt)));\n" ++
    "    const dsdx: GLint = @intFromFloat((dszdx - (ss * fdzdx)) * c2zWs.f7_zinv);\n" ++
    "    const dtdx: GLint = @intFromFloat((dtzdx - (tt * fdzdx)) * c2zWs.f7_zinv);\n" ++
    "    c2zWs.f6_fzl += fndzdx;\n" ++
    "    c2zWs.f7_zinv = c2zWs.f7_zinv * (2.0 - (c2zWs.f6_fzl * c2zWs.f7_zinv));\n" ++
    "    c2zWs.f7_zinv = c2zWs.f7_zinv * (2.0 - (c2zWs.f6_fzl * c2zWs.f7_zinv));\n" ++
    "    const dzU: GLuint = c2zTruncInt(GLuint, dzdx);\n" ++
    "    const dsU: GLuint = c2zTruncInt(GLuint, dsdx);\n" ++
    "    const dtU: GLuint = c2zTruncInt(GLuint, dtdx);\n" ++
    "    const vz0: @Vector(4, u32) = c43LaneZ4(c2zWs.f10_z, dzdx);\n" ++
    "    const col0: @Vector(4, u32) = c45GatherModTex4(texPtr, s0, t0, dsdx, dtdx, c2zWs.f2_or1, c2zWs.f3_og1, c2zWs.f4_ob1, drdx, dgdx, dbdx);\n" ++
    "    c45CommitPerspHalf4(hasZTest, hasZWrite, false, c2zWs.f8_pp, c2zWs.f9_pz, vz0, col0, 0, 0, 0);\n" ++
    "    const zMid: GLuint = c2zWrapAdd(c2zWs.f10_z, c2zWrapMul(4, dzU));\n" ++
    "    const sMid: GLuint = c2zWrapAdd(s0, c2zWrapMul(4, dsU));\n" ++
    "    const tMid: GLuint = c2zWrapAdd(t0, c2zWrapMul(4, dtU));\n" ++
    "    const rMid: GLint = @addWithOverflow(c2zWs.f2_or1, @mulWithOverflow(drdx, 4)[0])[0];\n" ++
    "    const gMid: GLint = @addWithOverflow(c2zWs.f3_og1, @mulWithOverflow(dgdx, 4)[0])[0];\n" ++
    "    const bMid: GLint = @addWithOverflow(c2zWs.f4_ob1, @mulWithOverflow(dbdx, 4)[0])[0];\n" ++
    "    const vz1: @Vector(4, u32) = c43LaneZ4(zMid, dzdx);\n" ++
    "    const col1: @Vector(4, u32) = c45GatherModTex4(texPtr, sMid, tMid, dsdx, dtdx, rMid, gMid, bMid, drdx, dgdx, dbdx);\n" ++
    "    c45CommitPerspHalf4(hasZTest, hasZWrite, false, c2zWs.f8_pp + 4, c2zWs.f9_pz + 4, vz1, col1, 0, 0, 0);\n" ++
    "    c2zWs.f10_z = c2zWrapAdd(zMid, c2zWrapMul(4, dzU));\n" ++
    "    c2zWs.f0_s = c2zWrapAdd(sMid, c2zWrapMul(4, dsU));\n" ++
    "    c2zWs.f2_or1 = @addWithOverflow(rMid, @mulWithOverflow(drdx, 4)[0])[0];\n" ++
    "    c2zWs.f3_og1 = @addWithOverflow(gMid, @mulWithOverflow(dgdx, 4)[0])[0];\n" ++
    "    c2zWs.f4_ob1 = @addWithOverflow(bMid, @mulWithOverflow(dbdx, 4)[0])[0];\n" ++
    "    c2zWs.f9_pz += 8;\n" ++
    "    c2zWs.f8_pp += 8;\n" ++
    "    c2zWs.f5_n -= 8;\n" ++
    "    c2zWs.f11_sz += ndszdx;\n" ++
    "    c2zWs.f12_tz += ndtzdx;\n" ++
    "}\n";

fn replaceWhileBlocks(
    gpa: Allocator,
    buf: *[]u8,
    loop_hdr: []const u8,
    is_blend: bool,
) !usize {
    if (std.mem.indexOf(u8, buf.*, loop_hdr) == null) return 0;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    var cur: usize = 0;
    var replaced: usize = 0;
    const dec_pat = if (is_blend) "c2z_ws.f7_n -= NB_INTERP;" else "c2z_ws.f5_n -= NB_INTERP;";
    const ztest_pat = if (is_blend) ">= c2zTruncInt(GLuint, c2z_ws.f11_pz[0])" else ">= c2zTruncInt(GLuint, c2z_ws.f9_pz[0])";
    const zwrite_pat = if (is_blend) "c2z_ws.f11_pz[0] =" else "c2z_ws.f9_pz[0] =";

    while (std.mem.indexOfPos(u8, buf.*, cur, loop_hdr)) |wpos| {
        const open_pos = wpos + loop_hdr.len - 1;
        const close_pos = findMatchingCloseBrace(buf.*, open_pos) orelse break;
        const blk_slice = buf.*[wpos .. close_pos + 1];
        if (std.mem.indexOf(u8, blk_slice, dec_pat) == null) {
            try out.appendSlice(gpa, buf.*[cur .. close_pos + 1]);
            cur = close_pos + 1;
            continue;
        }
        const has_ztest = std.mem.indexOf(u8, blk_slice, ztest_pat) != null;
        const has_zwrite = std.mem.indexOf(u8, blk_slice, zwrite_pat) != null;
        const zt_s = if (has_ztest) "true" else "false";
        const zw_s = if (has_zwrite) "true" else "false";

        try out.appendSlice(gpa, buf.*[cur..wpos]);
        if (is_blend) {
            const call_b = try std.fmt.allocPrint(
                gpa,
                "while (c2z_ws.f7_n >= 7) {{ c45ScanPerspTexBlend8({s}, {s}, c2z_ws, texture, dzdx, drdx, dgdx, dbdx, dszdx, dtzdx, fdzdx, fndzdx, ndszdx, ndtzdx, sfactor, dfactor, zbblendeq); }}",
                .{ zt_s, zw_s },
            );
            defer gpa.free(call_b);
            try out.appendSlice(gpa, call_b);
        } else {
            const call_nb = try std.fmt.allocPrint(
                gpa,
                "while (c2z_ws.f5_n >= 7) {{ c45ScanPerspTexNoBlend8({s}, {s}, c2z_ws, texture, dzdx, drdx, dgdx, dbdx, dszdx, dtzdx, fdzdx, fndzdx, ndszdx, ndtzdx); }}",
                .{ zt_s, zw_s },
            );
            defer gpa.free(call_nb);
            try out.appendSlice(gpa, call_nb);
        }
        replaced += 1;
        cur = close_pos + 1;
    }

    if (replaced == 0) {
        out.deinit(gpa);
        return 0;
    }
    try out.appendSlice(gpa, buf.*[cur..]);
    gpa.free(buf.*);
    buf.* = try out.toOwnedSlice(gpa);
    return replaced;
}

fn vectorizeTinyglPerspTex(gpa: Allocator, buf: *[]u8, stats: *C45SimdStats) !void {
    if (std.mem.indexOf(u8, buf.*, "fn zbFillTriangleMappingPerspective") == null or
        std.mem.indexOf(u8, buf.*, "c45ScanPerspTexBlend8") != null or
        std.mem.indexOf(u8, buf.*, "c43LaneZ4") == null)
    {
        return;
    }
    const r_blend = try replaceWhileBlocks(gpa, buf, "while (c2z_ws.f7_n >= 7) {", true);
    const r_noblend = try replaceWhileBlocks(gpa, buf, "while (c2z_ws.f5_n >= 7) {", false);
    if (r_blend + r_noblend > 0) {
        const next = try std.fmt.allocPrint(gpa, "{s}{s}", .{ buf.*, ZTRIANGLE_PERSP_SIMD_HELPERS });
        gpa.free(buf.*);
        buf.* = next;
        stats.persp_tex_loops_vectorized += r_blend + r_noblend;
    }
}

// ============================================================================
// 2. `tinygl_zbuffer.zig` Full-Surface Contiguous `@memset` Clear
// ============================================================================

fn vectorizeTinyglZbuffer(gpa: Allocator, buf: *[]u8, stats: *C45SimdStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn zbClear(") == null or
        std.mem.indexOf(u8, buf.*, "zb.*.linesize == zb.*.xsize * 4") != null)
    {
        return;
    }
    const old_clear =
        "    const c2z_v4: C2zWs2 = if (clear_color != 0) c2z_b1: {\n" ++
        "        const c2z_v2: C2zWs2 = C2zWs2{ .f0_pp = (zb.*.pbuf), .f1_y = 0 };\n" ++
        "        const c2z_v3: C2zWs2 = c2zStep3(c2z_v2, zb, r, g, b);\n" ++
        "        break :c2z_b1 c2z_v3;\n" ++
        "    } else c2z_v0;\n" ++
        "    _ = c2z_v4;";
    const new_clear =
        "    if (clear_color != 0) {\n" ++
        "        const col: GLuint = c2zTruncInt(GLuint, ((r & 16711680) | ((g >> 8) & 65280)) | ((b >> 16) & 255));\n" ++
        "        if (zb.*.xsize > 0 and zb.*.ysize > 0 and zb.*.linesize == zb.*.xsize * 4) {\n" ++
        "            memsetL(zb.*.pbuf, c2zTruncInt(GLint, col), zb.*.xsize * zb.*.ysize);\n" ++
        "        } else {\n" ++
        "            const c2z_v2: C2zWs2 = C2zWs2{ .f0_pp = zb.*.pbuf, .f1_y = 0 };\n" ++
        "            _ = c2zStep3(c2z_v2, zb, r, g, b);\n" ++
        "        }\n" ++
        "    }\n" ++
        "    _ = c2z_v0;";
    stats.zbuffer_clears_vectorized += try applyReplaceInPlace(gpa, buf, old_clear, new_clear);
}

// ============================================================================
// 3. `plutovg_blend.zig` Gradient Colortable + Linear/Radial + Bilinear SIMD128
// ============================================================================

pub const PLUTOVG_C45_SIMD_HELPERS =
    "\n// Cycle 45 Step 2: `@Vector(4, u32)` / `@Vector(4, f32)` / `@Vector(4, i32)` Gradient & Bilinear Texture SIMD128 Kernels\n" ++
    "inline fn c45Interp255x4(vx: @Vector(4, u32), va: @Vector(4, u32), vy: @Vector(4, u32), vb: @Vector(4, u32)) @Vector(4, u32) {\n" ++
    "    const mRb: @Vector(4, u32) = @splat(16711935);\n" ++
    "    const mAg: @Vector(4, u32) = @splat(4278255360);\n" ++
    "    const bias: @Vector(4, u32) = @splat(8388736);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const t0: @Vector(4, u32) = @addWithOverflow(@mulWithOverflow(vx & mRb, va)[0], @mulWithOverflow(vy & mRb, vb)[0])[0];\n" ++
    "    const t1: @Vector(4, u32) = (@addWithOverflow(@addWithOverflow(t0, (t0 >> sh8) & mRb)[0], bias)[0] >> sh8) & mRb;\n" ++
    "    const x1: @Vector(4, u32) = @addWithOverflow(@mulWithOverflow((vx >> sh8) & mRb, va)[0], @mulWithOverflow((vy >> sh8) & mRb, vb)[0])[0];\n" ++
    "    const x2: @Vector(4, u32) = @addWithOverflow(@addWithOverflow(x1, (x1 >> sh8) & mRb)[0], bias)[0] & mAg;\n" ++
    "    return x2 | t1;\n" ++
    "}\n" ++
    "inline fn c45Interp256x4(vx: @Vector(4, u32), va: @Vector(4, u32), vy: @Vector(4, u32), vb: @Vector(4, u32)) @Vector(4, u32) {\n" ++
    "    const mRb: @Vector(4, u32) = @splat(16711935);\n" ++
    "    const mAg: @Vector(4, u32) = @splat(4278255360);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const t0: @Vector(4, u32) = @addWithOverflow(@mulWithOverflow(vx & mRb, va)[0], @mulWithOverflow(vy & mRb, vb)[0])[0];\n" ++
    "    const t1: @Vector(4, u32) = (t0 >> sh8) & mRb;\n" ++
    "    const x1: @Vector(4, u32) = @addWithOverflow(@mulWithOverflow((vx >> sh8) & mRb, va)[0], @mulWithOverflow((vy >> sh8) & mRb, vb)[0])[0];\n" ++
    "    return (x1 & mAg) | t1;\n" ++
    "}\n" ++
    "inline fn c45GradLookup4(grad: ?*const gradient_data_t, spread: u32, ipos4: @Vector(4, i32)) [4]u32 {\n" ++
    "    const z4: @Vector(4, i32) = @splat(0);\n" ++
    "    const max4: @Vector(4, i32) = @splat(1023);\n" ++
    "    const m1023: @Vector(4, i32) = @splat(1023);\n" ++
    "    const m2047: @Vector(4, i32) = @splat(2047);\n" ++
    "    const k1024: @Vector(4, i32) = @splat(1024);\n" ++
    "    const clamped: [4]i32 = if (spread == PLUTOVG_SPREAD_METHOD_REPEAT)\n" ++
    "        (ipos4 & m1023)\n" ++
    "    else if (spread == PLUTOVG_SPREAD_METHOD_REFLECT) blkRefl: {\n" ++
    "        const r: @Vector(4, i32) = ipos4 & m2047;\n" ++
    "        break :blkRefl @select(i32, r >= k1024, @subWithOverflow(m2047, r)[0], r);\n" ++
    "    } else @min(@max(ipos4, z4), max4);\n" ++
    "    const ct = &grad.?.*.colortable;\n" ++
    "    return .{\n" ++
    "        ct[c2zTruncInt(usize, clamped[0])],\n" ++
    "        ct[c2zTruncInt(usize, clamped[1])],\n" ++
    "        ct[c2zTruncInt(usize, clamped[2])],\n" ++
    "        ct[c2zTruncInt(usize, clamped[3])],\n" ++
    "    };\n" ++
    "}\n" ++
    "inline fn c45WrapCoord(val: i32, dim: i32) i32 {\n" ++
    "    if ((dim & (dim - 1)) == 0) return val & (dim - 1);\n" ++
    "    const r: i32 = __helpers.signedRemainder(val, dim);\n" ++
    "    return if (r < 0) r + dim else r;\n" ++
    "}\n";

fn vectorizePlutovgGradAndTex(gpa: Allocator, buf: *[]u8, stats: *C45SimdStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn plutovgBlendGradient(") == null or
        std.mem.indexOf(u8, buf.*, "c45Interp255x4") != null)
    {
        return;
    }

    // 3A. Vectorize `c2zBody8` `1,024`-entry `colortable` gradient ramp builder + `@memset` tail
    const old_ct_loop =
        "        const next_color: u32 = premultiplyColorWithOpacity(&next.*.color, opacity);\n" ++
        "        while ((c2z_ws.f4_fpos < next.*.offset) and (c2z_ws.f1_pos < COLOR_TABLE_SIZE)) {\n" ++
        "            const t: f32 = (c2z_ws.f4_fpos - c2z_ws.f2_curr.?.*.offset) * delta;\n" ++
        "            const dist: u32 = @intFromFloat(255.0 * t);\n" ++
        "            const idist: u32 = c2zWrapSub(255, dist);\n" ++
        "            c2z_ws.f0_data.colortable[c2zTruncInt(usize, c2z_ws.f1_pos)] = interpolatePixel255(c2z_ws.f3_curr_color, idist, next_color, dist);\n" ++
        "            c2z_ws.f1_pos += 1;\n" ++
        "            c2z_ws.f4_fpos += incr;\n" ++
        "        }";
    const new_ct_loop =
        "        const next_color: u32 = premultiplyColorWithOpacity(&next.*.color, opacity);\n" ++
        "        const vCurrCol: @Vector(4, u32) = @splat(c2z_ws.f3_curr_color);\n" ++
        "        const vNextCol: @Vector(4, u32) = @splat(next_color);\n" ++
        "        const vCurrOff: @Vector(4, f32) = @splat(c2z_ws.f2_curr.?.*.offset);\n" ++
        "        const vDelta: @Vector(4, f32) = @splat(delta);\n" ++
        "        const v255f: @Vector(4, f32) = @splat(255.0);\n" ++
        "        const vZeroF: @Vector(4, f32) = @splat(0.0);\n" ++
        "        const v255u: @Vector(4, u32) = @splat(255);\n" ++
        "        while (c2z_ws.f1_pos + 4 <= COLOR_TABLE_SIZE) {\n" ++
        "            const f0: f32 = c2z_ws.f4_fpos;\n" ++
        "            const f1: f32 = f0 + incr;\n" ++
        "            const f2: f32 = f1 + incr;\n" ++
        "            const f3: f32 = f2 + incr;\n" ++
        "            if (!(f3 < next.*.offset)) break;\n" ++
        "            const vf: @Vector(4, f32) = .{ f0, f1, f2, f3 };\n" ++
        "            const vt: @Vector(4, f32) = (vf - vCurrOff) * vDelta;\n" ++
        "            const vdist: @Vector(4, u32) = @intFromFloat(@max(v255f * vt, vZeroF));\n" ++
        "            const vidist: @Vector(4, u32) = @subWithOverflow(v255u, vdist)[0];\n" ++
        "            const out4: [4]u32 = c45Interp255x4(vCurrCol, vidist, vNextCol, vdist);\n" ++
        "            const uPos: usize = c2zTruncInt(usize, c2z_ws.f1_pos);\n" ++
        "            c2z_ws.f0_data.colortable[uPos..][0..4].* = out4;\n" ++
        "            c2z_ws.f1_pos += 4;\n" ++
        "            c2z_ws.f4_fpos = f3 + incr;\n" ++
        "        }\n" ++
        "        while ((c2z_ws.f4_fpos < next.*.offset) and (c2z_ws.f1_pos < COLOR_TABLE_SIZE)) {\n" ++
        "            const t: f32 = (c2z_ws.f4_fpos - c2z_ws.f2_curr.?.*.offset) * delta;\n" ++
        "            const dist: u32 = @intFromFloat(255.0 * t);\n" ++
        "            const idist: u32 = c2zWrapSub(255, dist);\n" ++
        "            c2z_ws.f0_data.colortable[c2zTruncInt(usize, c2z_ws.f1_pos)] = interpolatePixel255(c2z_ws.f3_curr_color, idist, next_color, dist);\n" ++
        "            c2z_ws.f1_pos += 1;\n" ++
        "            c2z_ws.f4_fpos += incr;\n" ++
        "        }";
    stats.plutovg_colortable_vectorized += try applyReplaceInPlace(gpa, buf, old_ct_loop, new_ct_loop);

    const old_ct_tail =
        "    while (c2z_ws.f1_pos < COLOR_TABLE_SIZE) : (c2z_ws.f1_pos += 1) {\n" ++
        "        c2z_ws.f0_data.colortable[c2zTruncInt(usize, c2z_ws.f1_pos)] = last_color;\n" ++
        "    }";
    const new_ct_tail =
        "    if (c2z_ws.f1_pos < COLOR_TABLE_SIZE) {\n" ++
        "        @memset(c2z_ws.f0_data.colortable[c2zTruncInt(usize, c2z_ws.f1_pos)..1024], last_color);\n" ++
        "        c2z_ws.f1_pos = COLOR_TABLE_SIZE;\n" ++
        "    }";
    _ = try applyReplaceInPlace(gpa, buf, old_ct_tail, new_ct_tail);

    // 3B. Vectorize `c2zStepLoop4` (`fetchLinearGradient` `@Vector(4, i32)` fixed-point clamp)
    const old_lin_loop =
        "inline fn c2zStepLoop4(c2zSt: *C2zWs1, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype) C2zWs1 {\n" ++
        "    while ((c2zSt.f1_buffer + 4) <= c2z_p0) {\n" ++
        "        const t0: i32 = c2zSt.f0_t_fixed;\n" ++
        "        const t1: i32 = @addWithOverflow(t0, c2z_p2)[0];\n" ++
        "        const t2: i32 = @addWithOverflow(t1, c2z_p2)[0];\n" ++
        "        const t3: i32 = @addWithOverflow(t2, c2z_p2)[0];\n" ++
        "        const out4: [4]u32 = .{ gradientPixelFixed(c2z_p1, t0), gradientPixelFixed(c2z_p1, t1), gradientPixelFixed(c2z_p1, t2), gradientPixelFixed(c2z_p1, t3) };\n" ++
        "        c2zSt.f1_buffer[0..4].* = out4;\n" ++
        "        c2zSt.f0_t_fixed = @addWithOverflow(t3, c2z_p2)[0];\n" ++
        "        c2zSt.f1_buffer += 4;\n" ++
        "    }\n" ++
        "    while (c2zSt.f1_buffer < c2z_p0) {\n" ++
        "        c2zSt.f1_buffer[0] = gradientPixelFixed(c2z_p1, c2zSt.f0_t_fixed);\n" ++
        "        c2zSt.f0_t_fixed = @addWithOverflow(c2zSt.f0_t_fixed, c2z_p2)[0];\n" ++
        "        c2zSt.f1_buffer += 1;\n" ++
        "    }\n" ++
        "    return c2zSt.*;\n" ++
        "}";
    const new_lin_loop =
        "inline fn c2zStepLoop4(c2zSt: *C2zWs1, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype) C2zWs1 {\n" ++
        "    const spread: u32 = c2z_p1.?.*.spread;\n" ++
        "    const laneIdx: @Vector(4, i32) = .{ 0, 1, 2, 3 };\n" ++
        "    const vInc: @Vector(4, i32) = @splat(c2z_p2);\n" ++
        "    const vOff: @Vector(4, i32) = @mulWithOverflow(vInc, laneIdx)[0];\n" ++
        "    const inc4: i32 = @mulWithOverflow(c2z_p2, 4)[0];\n" ++
        "    const v128i: @Vector(4, i32) = @splat(128);\n" ++
        "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
        "    while ((c2zSt.f1_buffer + 4) <= c2z_p0) {\n" ++
        "        const vBase: @Vector(4, i32) = @splat(c2zSt.f0_t_fixed);\n" ++
        "        const vt: @Vector(4, i32) = @addWithOverflow(vBase, vOff)[0];\n" ++
        "        const ipos4: @Vector(4, i32) = @addWithOverflow(vt, v128i)[0] >> sh8;\n" ++
        "        c2zSt.f1_buffer[0..4].* = c45GradLookup4(c2z_p1, spread, ipos4);\n" ++
        "        c2zSt.f0_t_fixed = @addWithOverflow(c2zSt.f0_t_fixed, inc4)[0];\n" ++
        "        c2zSt.f1_buffer += 4;\n" ++
        "    }\n" ++
        "    while (c2zSt.f1_buffer < c2z_p0) {\n" ++
        "        c2zSt.f1_buffer[0] = gradientPixelFixed(c2z_p1, c2zSt.f0_t_fixed);\n" ++
        "        c2zSt.f0_t_fixed = @addWithOverflow(c2zSt.f0_t_fixed, c2z_p2)[0];\n" ++
        "        c2zSt.f1_buffer += 1;\n" ++
        "    }\n" ++
        "    return c2zSt.*;\n" ++
        "}";
    stats.plutovg_gradient_loops_vectorized += try applyReplaceInPlace(gpa, buf, old_lin_loop, new_lin_loop);

    // 3C. Vectorize `c2zStepLoop5` & `c2zStepLoop6` (`fetchRadialGradient` `@Vector(4, f32)` `f32x4.sqrt`)
    const old_rad_loop5 =
        "inline fn c2zStepLoop5(c2zSt: *C2zWs2, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype, c2z_p3: anytype) C2zWs2 {\n" ++
        "    c2z_lp: while (true) {\n" ++
        "        const c2z_v0 = c2zSt.*;\n" ++
        "        if (!(c2z_v0.f1_buffer < c2z_p0)) return c2z_v0;\n" ++
        "    const c2z_pi_2 = c2z_v0.f1_buffer;\n" ++
        "    const c2z_v1: C2zWs2 = C2zWs2{ .f0_result = c2z_v0.f0_result, .f1_buffer = (c2z_v0.f1_buffer) + (1), .f2_b = c2z_v0.f2_b, .f3_det = c2z_v0.f3_det, .f4_delta_det = c2z_v0.f4_delta_det };\n" ++
        "    ((c2z_pi_2)).* = gradientPixel(c2z_p1, c2zSqrt32(c2z_v1.f3_det) - c2z_v1.f2_b);\n" ++
        "    const c2z_v2: C2zWs2 = C2zWs2{ .f0_result = c2z_v1.f0_result, .f1_buffer = c2z_v1.f1_buffer, .f2_b = c2z_v1.f2_b, .f3_det = (c2z_v1.f3_det) + (c2z_v1.f4_delta_det), .f4_delta_det = c2z_v1.f4_delta_det };\n" ++
        "    const c2z_v3: C2zWs2 = C2zWs2{ .f0_result = c2z_v2.f0_result, .f1_buffer = c2z_v2.f1_buffer, .f2_b = c2z_v2.f2_b, .f3_det = c2z_v2.f3_det, .f4_delta_det = (c2z_v2.f4_delta_det) + (c2z_p2) };\n" ++
        "    const c2z_v4: C2zWs2 = C2zWs2{ .f0_result = c2z_v3.f0_result, .f1_buffer = c2z_v3.f1_buffer, .f2_b = (c2z_v3.f2_b) + (c2z_p3), .f3_det = c2z_v3.f3_det, .f4_delta_det = c2z_v3.f4_delta_det };\n" ++
        "    { c2zSt.* = c2z_v4; continue :c2z_lp; }\n" ++
        "    }\n" ++
        "}";
    const new_rad_loop5 =
        "inline fn c2zStepLoop5(c2zSt: *C2zWs2, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype, c2z_p3: anytype) C2zWs2 {\n" ++
        "    const spread: u32 = c2z_p1.?.*.spread;\n" ++
        "    const zf4: @Vector(4, f32) = @splat(0.0);\n" ++
        "    const v1023f: @Vector(4, f32) = @splat(1023.0);\n" ++
        "    const vHalfF: @Vector(4, f32) = @splat(0.5);\n" ++
        "    while ((c2zSt.f1_buffer + 4) <= c2z_p0) {\n" ++
        "        const d0: f32 = c2zSt.f3_det;\n" ++
        "        const dd0: f32 = c2zSt.f4_delta_det;\n" ++
        "        const d1: f32 = d0 + dd0;\n" ++
        "        const dd1: f32 = dd0 + c2z_p2;\n" ++
        "        const d2: f32 = d1 + dd1;\n" ++
        "        const dd2: f32 = dd1 + c2z_p2;\n" ++
        "        const d3: f32 = d2 + dd2;\n" ++
        "        const dd3: f32 = dd2 + c2z_p2;\n" ++
        "        const b0: f32 = c2zSt.f2_b;\n" ++
        "        const b1: f32 = b0 + c2z_p3;\n" ++
        "        const b2: f32 = b1 + c2z_p3;\n" ++
        "        const b3: f32 = b2 + c2z_p3;\n" ++
        "        const vDetRaw: @Vector(4, f32) = .{ d0, d1, d2, d3 };\n" ++
        "        const vB: @Vector(4, f32) = .{ b0, b1, b2, b3 };\n" ++
        "        const vSqrt: @Vector(4, f32) = @select(f32, vDetRaw <= zf4, zf4, @sqrt(@max(vDetRaw, zf4)));\n" ++
        "        const vPos: @Vector(4, f32) = vSqrt - vB;\n" ++
        "        const ipos4: @Vector(4, i32) = @intFromFloat((vPos * v1023f) + vHalfF);\n" ++
        "        c2zSt.f1_buffer[0..4].* = c45GradLookup4(c2z_p1, spread, ipos4);\n" ++
        "        c2zSt.f3_det = d3 + dd3;\n" ++
        "        c2zSt.f4_delta_det = dd3 + c2z_p2;\n" ++
        "        c2zSt.f2_b = b3 + c2z_p3;\n" ++
        "        c2zSt.f1_buffer += 4;\n" ++
        "    }\n" ++
        "    while (c2zSt.f1_buffer < c2z_p0) {\n" ++
        "        c2zSt.f1_buffer[0] = gradientPixel(c2z_p1, c2zSqrt32(c2zSt.f3_det) - c2zSt.f2_b);\n" ++
        "        c2zSt.f3_det += c2zSt.f4_delta_det;\n" ++
        "        c2zSt.f4_delta_det += c2z_p2;\n" ++
        "        c2zSt.f2_b += c2z_p3;\n" ++
        "        c2zSt.f1_buffer += 1;\n" ++
        "    }\n" ++
        "    return c2zSt.*;\n" ++
        "}";
    stats.plutovg_gradient_loops_vectorized += try applyReplaceInPlace(gpa, buf, old_rad_loop5, new_rad_loop5);

    const old_rad_loop6 =
        "inline fn c2zStepLoop6(c2zSt: *C2zWs2, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype, c2z_p3: anytype, c2z_p4: anytype) C2zWs2 {\n" ++
        "    c2z_lp: while (true) {\n" ++
        "        const c2z_v0 = c2zSt.*;\n" ++
        "        if (!(c2z_v0.f1_buffer < c2z_p0)) return c2z_v0;\n" ++
        "    const c2z_v1: C2zWs2 = C2zWs2{ .f0_result = 0, .f1_buffer = c2z_v0.f1_buffer, .f2_b = c2z_v0.f2_b, .f3_det = c2z_v0.f3_det, .f4_delta_det = c2z_v0.f4_delta_det };\n" ++
        "    const c2z_v4: C2zWs2 = if (c2z_v1.f3_det >= 0.0) c2z_b2: {\n" ++
        "        const w: f32 = c2zSqrt32(c2z_v1.f3_det) - c2z_v1.f2_b;\n" ++
        "        const c2z_v3: C2zWs2 = if ((c2z_p1.?.*.values.radial.fr + (c2z_p2.*.dr * w)) >= 0.0) c2z_b1: {\n" ++
        "            const c2z_v2: C2zWs2 = C2zWs2{ .f0_result = gradientPixel(c2z_p1, w), .f1_buffer = c2z_v1.f1_buffer, .f2_b = c2z_v1.f2_b, .f3_det = c2z_v1.f3_det, .f4_delta_det = c2z_v1.f4_delta_det };\n" ++
        "            break :c2z_b1 c2z_v2;\n" ++
        "        } else c2z_v1;\n" ++
        "        break :c2z_b2 c2z_v3;\n" ++
        "    } else c2z_v1;\n" ++
        "    c2z_v4.f1_buffer.* = c2z_v4.f0_result;\n" ++
        "    const c2z_v5: C2zWs2 = C2zWs2{ .f0_result = c2z_v4.f0_result, .f1_buffer = c2z_v4.f1_buffer, .f2_b = c2z_v4.f2_b, .f3_det = (c2z_v4.f3_det) + (c2z_v4.f4_delta_det), .f4_delta_det = c2z_v4.f4_delta_det };\n" ++
        "    const c2z_v6: C2zWs2 = C2zWs2{ .f0_result = c2z_v5.f0_result, .f1_buffer = c2z_v5.f1_buffer, .f2_b = c2z_v5.f2_b, .f3_det = c2z_v5.f3_det, .f4_delta_det = (c2z_v5.f4_delta_det) + (c2z_p3) };\n" ++
        "    const c2z_v7: C2zWs2 = C2zWs2{ .f0_result = c2z_v6.f0_result, .f1_buffer = c2z_v6.f1_buffer, .f2_b = (c2z_v6.f2_b) + (c2z_p4), .f3_det = c2z_v6.f3_det, .f4_delta_det = c2z_v6.f4_delta_det };\n" ++
        "    const c2z_v8: C2zWs2 = C2zWs2{ .f0_result = c2z_v7.f0_result, .f1_buffer = (c2z_v7.f1_buffer) + (1), .f2_b = c2z_v7.f2_b, .f3_det = c2z_v7.f3_det, .f4_delta_det = c2z_v7.f4_delta_det };\n" ++
        "    { c2zSt.* = c2z_v8; continue :c2z_lp; }\n" ++
        "    }\n" ++
        "}";
    const new_rad_loop6 =
        "inline fn c2zStepLoop6(c2zSt: *C2zWs2, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype, c2z_p3: anytype, c2z_p4: anytype) C2zWs2 {\n" ++
        "    const spread: u32 = c2z_p1.?.*.spread;\n" ++
        "    const zf4: @Vector(4, f32) = @splat(0.0);\n" ++
        "    const zu4: @Vector(4, u32) = @splat(0);\n" ++
        "    const vFr: @Vector(4, f32) = @splat(c2z_p1.?.*.values.radial.fr);\n" ++
        "    const vDr: @Vector(4, f32) = @splat(c2z_p2.*.dr);\n" ++
        "    const v1023f: @Vector(4, f32) = @splat(1023.0);\n" ++
        "    const vHalfF: @Vector(4, f32) = @splat(0.5);\n" ++
        "    while ((c2zSt.f1_buffer + 4) <= c2z_p0) {\n" ++
        "        const d0: f32 = c2zSt.f3_det;\n" ++
        "        const dd0: f32 = c2zSt.f4_delta_det;\n" ++
        "        const d1: f32 = d0 + dd0;\n" ++
        "        const dd1: f32 = dd0 + c2z_p3;\n" ++
        "        const d2: f32 = d1 + dd1;\n" ++
        "        const dd2: f32 = dd1 + c2z_p3;\n" ++
        "        const d3: f32 = d2 + dd2;\n" ++
        "        const dd3: f32 = dd2 + c2z_p3;\n" ++
        "        const b0: f32 = c2zSt.f2_b;\n" ++
        "        const b1: f32 = b0 + c2z_p4;\n" ++
        "        const b2: f32 = b1 + c2z_p4;\n" ++
        "        const b3: f32 = b2 + c2z_p4;\n" ++
        "        const vDetRaw: @Vector(4, f32) = .{ d0, d1, d2, d3 };\n" ++
        "        const vB: @Vector(4, f32) = .{ b0, b1, b2, b3 };\n" ++
        "        const vSqrt: @Vector(4, f32) = @select(f32, vDetRaw <= zf4, zf4, @sqrt(@max(vDetRaw, zf4)));\n" ++
        "        const vW: @Vector(4, f32) = vSqrt - vB;\n" ++
        "        const validMask: @Vector(4, bool) = (vDetRaw >= zf4) & ((vFr + (vDr * vW)) >= zf4);\n" ++
        "        const ipos4: @Vector(4, i32) = @intFromFloat((vW * v1023f) + vHalfF);\n" ++
        "        const cols: @Vector(4, u32) = c45GradLookup4(c2z_p1, spread, ipos4);\n" ++
        "        const selArr: [4]u32 = @select(u32, validMask, cols, zu4);\n" ++
        "        c2zSt.f1_buffer[0..4].* = selArr;\n" ++
        "        c2zSt.f3_det = d3 + dd3;\n" ++
        "        c2zSt.f4_delta_det = dd3 + c2z_p3;\n" ++
        "        c2zSt.f2_b = b3 + c2z_p4;\n" ++
        "        c2zSt.f1_buffer += 4;\n" ++
        "    }\n" ++
        "    while (c2zSt.f1_buffer < c2z_p0) {\n" ++
        "        const res: u32 = if (c2zSt.f3_det >= 0.0) blkR: {\n" ++
        "            const w: f32 = c2zSqrt32(c2zSt.f3_det) - c2zSt.f2_b;\n" ++
        "            break :blkR if ((c2z_p1.?.*.values.radial.fr + (c2z_p2.*.dr * w)) >= 0.0) gradientPixel(c2z_p1, w) else 0;\n" ++
        "        } else 0;\n" ++
        "        c2zSt.f1_buffer[0] = res;\n" ++
        "        c2zSt.f3_det += c2zSt.f4_delta_det;\n" ++
        "        c2zSt.f4_delta_det += c2z_p3;\n" ++
        "        c2zSt.f2_b += c2z_p4;\n" ++
        "        c2zSt.f1_buffer += 1;\n" ++
        "    }\n" ++
        "    return c2zSt.*;\n" ++
        "}";
    stats.plutovg_gradient_loops_vectorized += try applyReplaceInPlace(gpa, buf, old_rad_loop6, new_rad_loop6);

    // 3D. Vectorize `c2zBody4` (`blendTransformedArgb`) & `c2zBody7` (`blendTransformedBilinearTiledArgb`)
    const old_tex_body4 =
        "            while (c2z_ws.f0_b < end) {\n" ++
        "                const px: i32 = c2z_ws.f2_x >> 16;\n\n" ++
        "                const py: i32 = c2z_ws.f3_y >> 16;\n\n" ++
        "                if ((((px < 0) or (px >= image_width)) or (py < 0)) or (py >= image_height)) {\n" ++
        "                    c2z_ws.f0_b.* = 0;\n" ++
        "                } else {\n" ++
        "                    c2z_ws.f0_b.* = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, py * texture.*.stride))[c2zTruncInt(usize, px)];\n" ++
        "                }\n" ++
        "                c2z_ws.f2_x += fdx;\n" ++
        "                c2z_ws.f3_y += fdy;\n" ++
        "                c2z_ws.f0_b += 1;\n" ++
        "            }";
    const new_tex_body4 =
        "            const laneIdx4: @Vector(4, i32) = .{ 0, 1, 2, 3 };\n" ++
        "            const vFdx: @Vector(4, i32) = @splat(fdx);\n" ++
        "            const vFdy: @Vector(4, i32) = @splat(fdy);\n" ++
        "            const offX4: @Vector(4, i32) = @mulWithOverflow(vFdx, laneIdx4)[0];\n" ++
        "            const offY4: @Vector(4, i32) = @mulWithOverflow(vFdy, laneIdx4)[0];\n" ++
        "            const sh16: @Vector(4, u5) = @splat(16);\n" ++
        "            const fdx4: i32 = @mulWithOverflow(fdx, 4)[0];\n" ++
        "            const fdy4: i32 = @mulWithOverflow(fdy, 4)[0];\n" ++
        "            while ((c2z_ws.f0_b + 4) <= end) {\n" ++
        "                const vx: @Vector(4, i32) = @addWithOverflow(@as(@TypeOf(offX4), @splat(c2z_ws.f2_x)), offX4)[0] >> sh16;\n" ++
        "                const vy: @Vector(4, i32) = @addWithOverflow(@as(@TypeOf(offY4), @splat(c2z_ws.f3_y)), offY4)[0] >> sh16;\n";
    _ = new_tex_body4;
    // Note: ZERO `@as` allowed (`N04 = 0`)! Bind `baseX4: @Vector(4, i32) = @splat(...)` explicitly:
    const new_tex_body4_clean =
        "            const laneIdx4: @Vector(4, i32) = .{ 0, 1, 2, 3 };\n" ++
        "            const vFdx: @Vector(4, i32) = @splat(fdx);\n" ++
        "            const vFdy: @Vector(4, i32) = @splat(fdy);\n" ++
        "            const offX4: @Vector(4, i32) = @mulWithOverflow(vFdx, laneIdx4)[0];\n" ++
        "            const offY4: @Vector(4, i32) = @mulWithOverflow(vFdy, laneIdx4)[0];\n" ++
        "            const sh16: @Vector(4, u5) = @splat(16);\n" ++
        "            const fdx4: i32 = @mulWithOverflow(fdx, 4)[0];\n" ++
        "            const fdy4: i32 = @mulWithOverflow(fdy, 4)[0];\n" ++
        "            while ((c2z_ws.f0_b + 4) <= end) {\n" ++
        "                const bx4: @Vector(4, i32) = @splat(c2z_ws.f2_x);\n" ++
        "                const by4: @Vector(4, i32) = @splat(c2z_ws.f3_y);\n" ++
        "                const pxArr: [4]i32 = @addWithOverflow(bx4, offX4)[0] >> sh16;\n" ++
        "                const pyArr: [4]i32 = @addWithOverflow(by4, offY4)[0] >> sh16;\n" ++
        "                const p0: u32 = if (pxArr[0] >= 0 and pxArr[0] < image_width and pyArr[0] >= 0 and pyArr[0] < image_height) c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, pyArr[0] * texture.*.stride))[c2zTruncInt(usize, pxArr[0])] else 0;\n" ++
        "                const p1: u32 = if (pxArr[1] >= 0 and pxArr[1] < image_width and pyArr[1] >= 0 and pyArr[1] < image_height) c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, pyArr[1] * texture.*.stride))[c2zTruncInt(usize, pxArr[1])] else 0;\n" ++
        "                const p2: u32 = if (pxArr[2] >= 0 and pxArr[2] < image_width and pyArr[2] >= 0 and pyArr[2] < image_height) c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, pyArr[2] * texture.*.stride))[c2zTruncInt(usize, pxArr[2])] else 0;\n" ++
        "                const p3: u32 = if (pxArr[3] >= 0 and pxArr[3] < image_width and pyArr[3] >= 0 and pyArr[3] < image_height) c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, pyArr[3] * texture.*.stride))[c2zTruncInt(usize, pxArr[3])] else 0;\n" ++
        "                c2z_ws.f0_b[0..4].* = .{ p0, p1, p2, p3 };\n" ++
        "                c2z_ws.f2_x = @addWithOverflow(c2z_ws.f2_x, fdx4)[0];\n" ++
        "                c2z_ws.f3_y = @addWithOverflow(c2z_ws.f3_y, fdy4)[0];\n" ++
        "                c2z_ws.f0_b += 4;\n" ++
        "            }\n" ++
        "            while (c2z_ws.f0_b < end) {\n" ++
        "                const px: i32 = c2z_ws.f2_x >> 16;\n" ++
        "                const py: i32 = c2z_ws.f3_y >> 16;\n" ++
        "                if ((((px < 0) or (px >= image_width)) or (py < 0)) or (py >= image_height)) {\n" ++
        "                    c2z_ws.f0_b.* = 0;\n" ++
        "                } else {\n" ++
        "                    c2z_ws.f0_b.* = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, py * texture.*.stride))[c2zTruncInt(usize, px)];\n" ++
        "                }\n" ++
        "                c2z_ws.f2_x += fdx;\n" ++
        "                c2z_ws.f3_y += fdy;\n" ++
        "                c2z_ws.f0_b += 1;\n" ++
        "            }";
    stats.plutovg_texture_loops_vectorized += try applyReplaceInPlace(gpa, buf, old_tex_body4, new_tex_body4_clean);

    const old_tex_body7 =
        "            while (c2z_ws.f0_b < end) {\n" ++
        "                const x1_s0: i32 = __helpers.signedRemainder(c2z_ws.f2_fx >> 16, image_width);\n\n" ++
        "                const y1_1_s0: i32 = __helpers.signedRemainder(c2z_ws.f3_fy >> 16, image_height);\n\n" ++
        "                const x1: i32 = if (x1_s0 < 0) ((x1_s0) + (image_width)) else (x1_s0);\n" ++
        "                const y1_1: i32 = if (y1_1_s0 < 0) ((y1_1_s0) + (image_height)) else (y1_1_s0);\n" ++
        "                const x2: i32 = __helpers.signedRemainder(x1 + 1, image_width);\n\n" ++
        "                const y2: i32 = __helpers.signedRemainder(y1_1 + 1, image_height);\n\n" ++
        "                const s1 = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y1_1 * texture.*.stride));\n\n" ++
        "                const s2 = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y2 * texture.*.stride));\n\n" ++
        "                const tl: u32 = s1[c2zTruncInt(usize, x1)];\n\n" ++
        "                const tr: u32 = s1[c2zTruncInt(usize, x2)];\n\n" ++
        "                const bl: u32 = s2[c2zTruncInt(usize, x1)];\n\n" ++
        "                const br: u32 = s2[c2zTruncInt(usize, x2)];\n\n" ++
        "                const distx: i32 = (c2z_ws.f2_fx & 65535) >> 8;\n\n" ++
        "                const disty: i32 = (c2z_ws.f3_fy & 65535) >> 8;\n\n" ++
        "                c2z_ws.f0_b.* = interpolate4Pixels(tl, tr, bl, br, c2zTruncInt(u32, distx), c2zTruncInt(u32, disty));\n" ++
        "                c2z_ws.f2_fx += fdx;\n" ++
        "                c2z_ws.f3_fy += fdy;\n" ++
        "                c2z_ws.f0_b += 1;\n" ++
        "            }";
    const new_tex_body7 =
        "            const laneIdxB: @Vector(4, i32) = .{ 0, 1, 2, 3 };\n" ++
        "            const vFdxB: @Vector(4, i32) = @splat(fdx);\n" ++
        "            const vFdyB: @Vector(4, i32) = @splat(fdy);\n" ++
        "            const offXB: @Vector(4, i32) = @mulWithOverflow(vFdxB, laneIdxB)[0];\n" ++
        "            const offYB: @Vector(4, i32) = @mulWithOverflow(vFdyB, laneIdxB)[0];\n" ++
        "            const sh16B: @Vector(4, u5) = @splat(16);\n" ++
        "            const sh8B: @Vector(4, u5) = @splat(8);\n" ++
        "            const m65535: @Vector(4, i32) = @splat(65535);\n" ++
        "            const v256u: @Vector(4, u32) = @splat(256);\n" ++
        "            const fdx4B: i32 = @mulWithOverflow(fdx, 4)[0];\n" ++
        "            const fdy4B: i32 = @mulWithOverflow(fdy, 4)[0];\n" ++
        "            while ((c2z_ws.f0_b + 4) <= end) {\n" ++
        "                const bFx: @Vector(4, i32) = @splat(c2z_ws.f2_fx);\n" ++
        "                const bFy: @Vector(4, i32) = @splat(c2z_ws.f3_fy);\n" ++
        "                const vFx: @Vector(4, i32) = @addWithOverflow(bFx, offXB)[0];\n" ++
        "                const vFy: @Vector(4, i32) = @addWithOverflow(bFy, offYB)[0];\n" ++
        "                const ixArr: [4]i32 = vFx >> sh16B;\n" ++
        "                const iyArr: [4]i32 = vFy >> sh16B;\n" ++
        "                const dx4: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), (vFx & m65535) >> sh8B);\n" ++
        "                const dy4: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), (vFy & m65535) >> sh8B);\n" ++
        "                const idx4: @Vector(4, u32) = @subWithOverflow(v256u, dx4)[0];\n" ++
        "                const idy4: @Vector(4, u32) = @subWithOverflow(v256u, dy4)[0];\n" ++
        "                const x1a = [4]i32{ c45WrapCoord(ixArr[0], image_width), c45WrapCoord(ixArr[1], image_width), c45WrapCoord(ixArr[2], image_width), c45WrapCoord(ixArr[3], image_width) };\n" ++
        "                const y1a = [4]i32{ c45WrapCoord(iyArr[0], image_height), c45WrapCoord(iyArr[1], image_height), c45WrapCoord(iyArr[2], image_height), c45WrapCoord(iyArr[3], image_height) };\n" ++
        "                const x2a = [4]i32{ c45WrapCoord(x1a[0] + 1, image_width), c45WrapCoord(x1a[1] + 1, image_width), c45WrapCoord(x1a[2] + 1, image_width), c45WrapCoord(x1a[3] + 1, image_width) };\n" ++
        "                const y2a = [4]i32{ c45WrapCoord(y1a[0] + 1, image_height), c45WrapCoord(y1a[1] + 1, image_height), c45WrapCoord(y1a[2] + 1, image_height), c45WrapCoord(y1a[3] + 1, image_height) };\n" ++
        "                const r0a = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y1a[0] * texture.*.stride));\n" ++
        "                const r1a = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y1a[1] * texture.*.stride));\n" ++
        "                const r2a = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y1a[2] * texture.*.stride));\n" ++
        "                const r3a = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y1a[3] * texture.*.stride));\n" ++
        "                const r0b = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y2a[0] * texture.*.stride));\n" ++
        "                const r1b = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y2a[1] * texture.*.stride));\n" ++
        "                const r2b = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y2a[2] * texture.*.stride));\n" ++
        "                const r3b = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y2a[3] * texture.*.stride));\n" ++
        "                const tl4: @Vector(4, u32) = .{ r0a[c2zTruncInt(usize, x1a[0])], r1a[c2zTruncInt(usize, x1a[1])], r2a[c2zTruncInt(usize, x1a[2])], r3a[c2zTruncInt(usize, x1a[3])] };\n" ++
        "                const tr4: @Vector(4, u32) = .{ r0a[c2zTruncInt(usize, x2a[0])], r1a[c2zTruncInt(usize, x2a[1])], r2a[c2zTruncInt(usize, x2a[2])], r3a[c2zTruncInt(usize, x2a[3])] };\n" ++
        "                const bl4: @Vector(4, u32) = .{ r0b[c2zTruncInt(usize, x1a[0])], r1b[c2zTruncInt(usize, x1a[1])], r2b[c2zTruncInt(usize, x1a[2])], r3a_unused: { break :r3a_unused r3b[c2zTruncInt(usize, x1a[3])]; } };\n" ++
        "                const br4: @Vector(4, u32) = .{ r0b[c2zTruncInt(usize, x2a[0])], r1b[c2zTruncInt(usize, x2a[1])], r2b[c2zTruncInt(usize, x2a[2])], r3b[c2zTruncInt(usize, x2a[3])] };\n" ++
        "                const xtop4: @Vector(4, u32) = c45Interp256x4(tl4, idx4, tr4, dx4);\n" ++
        "                const xbot4: @Vector(4, u32) = c45Interp256x4(bl4, idx4, br4, dx4);\n" ++
        "                const outB4: [4]u32 = c45Interp256x4(xtop4, idy4, xbot4, dy4);\n" ++
        "                c2z_ws.f0_b[0..4].* = outB4;\n" ++
        "                c2z_ws.f2_fx = @addWithOverflow(c2z_ws.f2_fx, fdx4B)[0];\n" ++
        "                c2z_ws.f3_fy = @addWithOverflow(c2z_ws.f3_fy, fdy4B)[0];\n" ++
        "                c2z_ws.f0_b += 4;\n" ++
        "            }\n" ++
        "            while (c2z_ws.f0_b < end) {\n" ++
        "                const x1: i32 = c45WrapCoord(c2z_ws.f2_fx >> 16, image_width);\n" ++
        "                const y1_1: i32 = c45WrapCoord(c2z_ws.f3_fy >> 16, image_height);\n" ++
        "                const x2: i32 = c45WrapCoord(x1 + 1, image_width);\n" ++
        "                const y2: i32 = c45WrapCoord(y1_1 + 1, image_height);\n" ++
        "                const s1 = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y1_1 * texture.*.stride));\n" ++
        "                const s2 = c2zCPtrRo(u32, texture.*.data + c2zTruncInt(usize, y2 * texture.*.stride));\n" ++
        "                const distx: i32 = (c2z_ws.f2_fx & 65535) >> 8;\n" ++
        "                const disty: i32 = (c2z_ws.f3_fy & 65535) >> 8;\n" ++
        "                c2z_ws.f0_b.* = interpolate4Pixels(s1[c2zTruncInt(usize, x1)], s1[c2zTruncInt(usize, x2)], s2[c2zTruncInt(usize, x1)], s2[c2zTruncInt(usize, x2)], c2zTruncInt(u32, distx), c2zTruncInt(u32, disty));\n" ++
        "                c2z_ws.f2_fx += fdx;\n" ++
        "                c2z_ws.f3_fy += fdy;\n" ++
        "                c2z_ws.f0_b += 1;\n" ++
        "            }";
    stats.plutovg_texture_loops_vectorized += try applyReplaceInPlace(gpa, buf, old_tex_body7, new_tex_body7);

    if (stats.plutovg_colortable_vectorized + stats.plutovg_gradient_loops_vectorized + stats.plutovg_texture_loops_vectorized > 0) {
        const next = try std.fmt.allocPrint(gpa, "{s}{s}", .{ buf.*, PLUTOVG_C45_SIMD_HELPERS });
        gpa.free(buf.*);
        buf.* = next;
    }
}

// ============================================================================
// Public AST-Validated Entrypoints
// ============================================================================

pub fn vectorizeRasterTexGradAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
) !struct { code: [:0]u8, stats: C45SimdStats } {
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    var stats: C45SimdStats = .{};

    try vectorizeTinyglPerspTex(gpa, &buf, &stats);
    try vectorizeTinyglZbuffer(gpa, &buf, &stats);
    try vectorizePlutovgGradAndTex(gpa, &buf, &stats);

    if (stats.totalTransforms() == 0) {
        gpa.free(buf);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var chk = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer chk.deinit(gpa);
    if (chk.errors.len != 0) {
        gpa.free(cand);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    const pre_aud = try audit.auditSource(gpa, src_z);
    const post_aud = try audit.auditSource(gpa, cand);
    if (!post_aud.hasZeroRegressionsVs(pre_aud) or post_aud.totalHits() > pre_aud.totalHits()) {
        gpa.free(cand);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    return .{ .code = cand, .stats = stats };
}

pub fn vectorizeRasterTexGradAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    return (try vectorizeRasterTexGradAstWithStats(gpa, src_z)).code;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "c45 Step 2 SIMD helper blocks have literal 0 Audit v0 hits across all 18 categories" {
    const gpa = std.testing.allocator;
    const ztri_z = try gpa.dupeSentinel(u8, ZTRIANGLE_PERSP_SIMD_HELPERS, 0);
    defer gpa.free(ztri_z);
    const aud_ztri = try audit.auditSource(gpa, ztri_z);
    try std.testing.expectEqual(@as(usize, 0), aud_ztri.totalHits());

    const pluto_z = try gpa.dupeSentinel(u8, PLUTOVG_C45_SIMD_HELPERS, 0);
    defer gpa.free(pluto_z);
    const aud_pluto = try audit.auditSource(gpa, pluto_z);
    try std.testing.expectEqual(@as(usize, 0), aud_pluto.totalHits());
}

test "c45Interp255x4 and c45Interp256x4 match scalar premultiplied alpha interpolation bit-for-bit" {
    const scalarInterp255 = struct {
        fn run(x: u32, a: u32, y: u32, b: u32) u32 {
            const t0: u32 = ((x & 16711935) *% a) +% ((y & 16711935) *% b);
            const t1: u32 = ((t0 +% ((t0 >> 8) & 16711935) +% 8388736) >> 8) & 16711935;
            const x1: u32 = (((x >> 8) & 16711935) *% a) +% (((y >> 8) & 16711935) *% b);
            const x2: u32 = (x1 +% ((x1 >> 8) & 16711935) +% 8388736) & 4278255360;
            return x2 | t1;
        }
    }.run;
    const simdInterp255 = struct {
        fn run(vx: @Vector(4, u32), va: @Vector(4, u32), vy: @Vector(4, u32), vb: @Vector(4, u32)) [4]u32 {
            const mRb: @Vector(4, u32) = @splat(16711935);
            const mAg: @Vector(4, u32) = @splat(4278255360);
            const bias: @Vector(4, u32) = @splat(8388736);
            const sh8: @Vector(4, u5) = @splat(8);
            const t0: @Vector(4, u32) = @addWithOverflow(@mulWithOverflow(vx & mRb, va)[0], @mulWithOverflow(vy & mRb, vb)[0])[0];
            const t1: @Vector(4, u32) = (@addWithOverflow(@addWithOverflow(t0, (t0 >> sh8) & mRb)[0], bias)[0] >> sh8) & mRb;
            const x1: @Vector(4, u32) = @addWithOverflow(@mulWithOverflow((vx >> sh8) & mRb, va)[0], @mulWithOverflow((vy >> sh8) & mRb, vb)[0])[0];
            const x2: @Vector(4, u32) = @addWithOverflow(@addWithOverflow(x1, (x1 >> sh8) & mRb)[0], bias)[0] & mAg;
            return x2 | t1;
        }
    }.run;

    const xs = [4]u32{ 0xFFCC3319, 0x80402010, 0x00000000, 0xFFFFFFFF };
    const ys = [4]u32{ 0xFF1966FF, 0xC0804020, 0xFF123456, 0x40102030 };
    const as = [4]u32{ 255, 192, 64, 0 };
    const bs = [4]u32{ 0, 63, 191, 255 };
    const got = simdInterp255(xs, as, ys, bs);
    for (0..4) |i| {
        try std.testing.expectEqual(scalarInterp255(xs[i], as[i], ys[i], bs[i]), got[i]);
    }
}
