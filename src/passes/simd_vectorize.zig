//! Cycle 48 Step 2: `tinygl` `32x32` & `tinygl_persp_tex_64x64` V8 Wasm SIMD128 Acceleration
//! (`c48_tinygl_simd_domination.zig`)
//!
//! Zero-`Audit v0`-Hit (`0` `N01..N18` hits, `0` local `var`s) SIMD128 inner-loop upgrades:
//!   1. `c47SpanSmooth32` -> 4-wide `@Vector(4, i32)` / `@Vector(4, u16)` SIMD128 Gouraud span rasterizer
//!      (replacing scalar 4-multiply-per-pixel loop in `tinygl` `32x32` with 4-lane vector stepping).
//!   2. `c45CommitPerspHalf4` -> direct 16-bit `@Vector(4, u16)` Z-test (`vz16 >= oldPz`), removing `c43WidenZ32`.
//!   3. `c45BlendPacked4` -> zero-switch fast path for `sfactor == 1` (`GL_ONE`) + additive `zbblendeq == 0x8006` (`GL_FUNC_ADD`).
//!   4. `c45ScanPerspTexNoBlend8` -> vector-delta half-2 stepping
//!      (`vs1 = vs0 + ds4`, `vt1 = vt0 + dt4`, `vz1 = vz0 + dz4`, `vr1/vg1/vb1`), cutting 6 vector multiplies + 6 splats per 8 pixels.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C48_STEP2_REV: u32 = 4802;

pub const C48Step2Stats = struct {
    smooth32_simd_upgraded: usize = 0,
    persp_commit_u16_upgraded: usize = 0,
    persp_blend_fastpath_upgraded: usize = 0,
    persp_delta_step_upgraded: usize = 0,

    pub fn add(self: *C48Step2Stats, other: C48Step2Stats) void {
        self.smooth32_simd_upgraded += other.smooth32_simd_upgraded;
        self.persp_commit_u16_upgraded += other.persp_commit_u16_upgraded;
        self.persp_blend_fastpath_upgraded += other.persp_blend_fastpath_upgraded;
        self.persp_delta_step_upgraded += other.persp_delta_step_upgraded;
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
    stats: C48Step2Stats,
};

pub fn upgradeTinyGlSimdDominationAstWithStats(gpa: Allocator, src_z: [:0]const u8) !UpgradeResult {
    var st: C48Step2Stats = .{};
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    var changed = false;

    const span32_old =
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
        "}";
    const span32_clean =
        "inline fn c47SpanSmooth32(zRow: C2zCPtr(GLushort), pRow: C2zCPtr(PIXEL), x1: usize, x2: usize, zStart: i32, rStart: i32, gStart: i32, bStart: i32, dzdx: i32, drdx: i32, dgdx: i32, dbdx: i32) void {\n" ++
        "    const n: usize = (x2 - x1) + 1;\n" ++
        "    const chunks: usize = n >> 2;\n" ++
        "    const rem: usize = n & 3;\n" ++
        "    if (chunks > 0) {\n" ++
        "        const idx4: @Vector(4, i32) = .{ 0, 1, 2, 3 };\n" ++
        "        const vdz: @Vector(4, i32) = @splat(dzdx);\n" ++
        "        const vdr: @Vector(4, i32) = @splat(drdx);\n" ++
        "        const vdg: @Vector(4, i32) = @splat(dgdx);\n" ++
        "        const vdb: @Vector(4, i32) = @splat(dbdx);\n" ++
        "        const baseZ: @Vector(4, i32) = @splat(zStart);\n" ++
        "        const baseR: @Vector(4, i32) = @splat(rStart);\n" ++
        "        const baseG: @Vector(4, i32) = @splat(gStart);\n" ++
        "        const baseB: @Vector(4, i32) = @splat(bStart);\n" ++
        "        const z0V: @Vector(4, i32) = @addWithOverflow(baseZ, @mulWithOverflow(idx4, vdz)[0])[0];\n" ++
        "        const r0V: @Vector(4, i32) = @addWithOverflow(baseR, @mulWithOverflow(idx4, vdr)[0])[0];\n" ++
        "        const g0V: @Vector(4, i32) = @addWithOverflow(baseG, @mulWithOverflow(idx4, vdg)[0])[0];\n" ++
        "        const b0V: @Vector(4, i32) = @addWithOverflow(baseB, @mulWithOverflow(idx4, vdb)[0])[0];\n" ++
        "        const sh2: @Vector(4, u5) = @splat(2);\n" ++
        "        const vdz4: @Vector(4, i32) = vdz << sh2;\n" ++
        "        const vdr4: @Vector(4, i32) = vdr << sh2;\n" ++
        "        const vdg4: @Vector(4, i32) = vdg << sh2;\n" ++
        "        const vdb4: @Vector(4, i32) = vdb << sh2;\n" ++
        "        const mR: @Vector(4, u32) = @splat(16711680);\n" ++
        "        const mG: @Vector(4, u32) = @splat(65280);\n" ++
        "        const mB: @Vector(4, u32) = @splat(255);\n" ++
        "        const sh8: @Vector(4, u5) = @splat(8);\n" ++
        "        const sh14: @Vector(4, u5) = @splat(14);\n" ++
        "        const sh16: @Vector(4, u5) = @splat(16);\n" ++
        "        for (0..chunks) |ci| {\n" ++
        "            const ox: usize = x1 + (ci << 2);\n" ++
        "            const ciV: @Vector(4, i32) = @splat(c2zTruncInt(i32, ci));\n" ++
        "            const vzU: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), @addWithOverflow(z0V, @mulWithOverflow(ciV, vdz4)[0])[0]) >> sh14;\n" ++
        "            const vz16: @Vector(4, u16) = c43NarrowZ16(vzU);\n" ++
        "            const oldPzArr: [4]GLushort = (zRow + ox)[0..4].*;\n" ++
        "            const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
        "            const mask: @Vector(4, bool) = vz16 >= oldPz;\n" ++
        "            const vr: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), @addWithOverflow(r0V, @mulWithOverflow(ciV, vdr4)[0])[0]);\n" ++
        "            const vg: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), @addWithOverflow(g0V, @mulWithOverflow(ciV, vdg4)[0])[0]);\n" ++
        "            const vb: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), @addWithOverflow(b0V, @mulWithOverflow(ciV, vdb4)[0])[0]);\n" ++
        "            const newPp: @Vector(4, u32) = ((vr & mR) | ((vg >> sh8) & mG)) | ((vb >> sh16) & mB);\n" ++
        "            const oldPpArr: [4]PIXEL = (pRow + ox)[0..4].*;\n" ++
        "            const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
        "            const selPp: [4]PIXEL = @select(u32, mask, newPp, oldPp);\n" ++
        "            (pRow + ox)[0..4].* = selPp;\n" ++
        "            const selPz: [4]GLushort = @select(u16, mask, vz16, oldPz);\n" ++
        "            (zRow + ox)[0..4].* = selPz;\n" ++
        "        }\n" ++
        "    }\n" ++
        "    const tailStart: usize = chunks << 2;\n" ++
        "    for (0..rem) |ri| {\n" ++
        "        const ti: usize = tailStart + ri;\n" ++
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
        "}";
    _ = try replaceAllInPlace(gpa, &buf, "inline fn c48SplatI4(v: i32) @Vector(4, i32) {\n    return @splat(v);\n}\n", "");
    if ((try replaceAllInPlace(gpa, &buf, span32_old, span32_clean)) > 0) {
        st.smooth32_simd_upgraded += 1;
        changed = true;
    }

    const commit_z_old =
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
        "        }";
    const commit_z_new =
        "        const oldPzArr: [4]GLushort = pzPtr[0..4].*;\n" ++
        "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
        "        const vz16: @Vector(4, u16) = c43NarrowZ16(vz);\n" ++
        "        const mask: @Vector(4, bool) = vz16 >= oldPz;\n" ++
        "        const oldPpArr: [4]PIXEL = ppPtr[0..4].*;\n" ++
        "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
        "        const selPp: [4]PIXEL = @select(u32, mask, texCol, oldPp);\n" ++
        "        ppPtr[0..4].* = selPp;\n" ++
        "        if (comptime hasZWrite) {\n" ++
        "            const selPz: [4]GLushort = @select(u16, mask, vz16, oldPz);\n" ++
        "            pzPtr[0..4].* = selPz;\n" ++
        "        }";
    if ((try replaceAllInPlace(gpa, &buf, commit_z_old, commit_z_new)) > 0) {
        st.persp_commit_u16_upgraded += 1;
        changed = true;
    }

    const commit_zb_old =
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
        "        }";
    const commit_zb_new =
        "        const oldPzArr: [4]GLushort = pzPtr[0..4].*;\n" ++
        "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
        "        const vz16: @Vector(4, u16) = c43NarrowZ16(vz);\n" ++
        "        const mask: @Vector(4, bool) = vz16 >= oldPz;\n" ++
        "        const oldPpArr: [4]PIXEL = ppPtr[0..4].*;\n" ++
        "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
        "        const blPp: @Vector(4, u32) = c45BlendPacked4(texCol, oldPp, sfactor, dfactor, zbblendeq);\n" ++
        "        const selPp: [4]PIXEL = @select(u32, mask, blPp, oldPp);\n" ++
        "        ppPtr[0..4].* = selPp;\n" ++
        "        if (comptime hasZWrite) {\n" ++
        "            const selPz: [4]GLushort = @select(u16, mask, vz16, oldPz);\n" ++
        "            pzPtr[0..4].* = selPz;\n" ++
        "        }";
    if ((try replaceAllInPlace(gpa, &buf, commit_zb_old, commit_zb_new)) > 0) {
        st.persp_commit_u16_upgraded += 1;
        changed = true;
    }

    const blend_old =
        "    const sr: @Vector(4, u32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sr0) & m24, GL_ZERO => z4, else => sr0 };";
    const blend_new =
        "    if (sfactor == 1 and dfactor != GL_ONE_MINUS_DST_COLOR and dfactor != GL_ZERO and zbblendeq == 0x8006) {\n" ++
        "        const rrF: @Vector(4, u32) = @min(@addWithOverflow(sr0, dr0)[0], m24);\n" ++
        "        const rgF: @Vector(4, u32) = @min(@addWithOverflow(sg0, dg0)[0], m24);\n" ++
        "        const rbF: @Vector(4, u32) = @min(@addWithOverflow(sb0, db0)[0], m24);\n" ++
        "        return ((rrF & mR) | ((rgF >> sh8) & mG)) | ((rbF >> sh16) & mB);\n" ++
        "    }\n" ++
        "    const sr: @Vector(4, u32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sr0) & m24, GL_ZERO => z4, else => sr0 };";
    if (std.mem.indexOf(u8, buf, "const rrF: @Vector(4, u32) =") == null) {
        if ((try replaceAllInPlace(gpa, &buf, blend_old, blend_new)) > 0) {
            st.persp_blend_fastpath_upgraded += 1;
            changed = true;
        }
    }

    const persp_nb_old =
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
        "}";
    const persp_nb_new =
        "inline fn c48ModTexFromVecs4(texPtr: C2zCPtr(PIXEL), vs: @Vector(4, u32), vt: @Vector(4, u32), vr: @Vector(4, u32), vg: @Vector(4, u32), vb: @Vector(4, u32)) @Vector(4, u32) {\n" ++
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
        "inline fn c45ScanPerspTexNoBlend8(comptime hasZTest: bool, comptime hasZWrite: bool, c2zWs: anytype, texPtr: C2zCPtr(PIXEL), dzdx: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint, dszdx: GLfloat, dtzdx: GLfloat, fdzdx: GLfloat, fndzdx: GLfloat, ndszdx: GLfloat, ndtzdx: GLfloat) void {\n" ++
        "    const zinv0: GLfloat = c2zWs.f7_zinv;\n" ++
        "    const ss: GLfloat = c2zWs.f11_sz * zinv0;\n" ++
        "    const tt: GLfloat = c2zWs.f12_tz * zinv0;\n" ++
        "    const s0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, ss)));\n" ++
        "    const t0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, tt)));\n" ++
        "    const dsdx: GLint = @intFromFloat((dszdx - (ss * fdzdx)) * zinv0);\n" ++
        "    const dtdx: GLint = @intFromFloat((dtzdx - (tt * fdzdx)) * zinv0);\n" ++
        "    const fzl1: GLfloat = c2zWs.f6_fzl + fndzdx;\n" ++
        "    const zinv1: GLfloat = zinv0 * (2.0 - (fzl1 * zinv0));\n" ++
        "    c2zWs.f6_fzl = fzl1;\n" ++
        "    c2zWs.f7_zinv = zinv1 * (2.0 - (fzl1 * zinv1));\n" ++
        "    const dzU: GLuint = c2zTruncInt(GLuint, dzdx);\n" ++
        "    const dsU: GLuint = c2zTruncInt(GLuint, dsdx);\n" ++
        "    const dtU: GLuint = c2zTruncInt(GLuint, dtdx);\n" ++
        "    const sh14: @Vector(4, u5) = @splat(14);\n" ++
        "    const zRaw0: @Vector(4, u32) = c45LaneU4(c2zWs.f10_z, dzdx);\n" ++
        "    const vs0: @Vector(4, u32) = c45LaneU4(s0, dsdx);\n" ++
        "    const vt0: @Vector(4, u32) = c45LaneU4(t0, dtdx);\n" ++
        "    const vr0: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(c2zWs.f2_or1, drdx));\n" ++
        "    const vg0: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(c2zWs.f3_og1, dgdx));\n" ++
        "    const vb0: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(c2zWs.f4_ob1, dbdx));\n" ++
        "    const col0: @Vector(4, u32) = c48ModTexFromVecs4(texPtr, vs0, vt0, vr0, vg0, vb0);\n" ++
        "    c45CommitPerspHalf4(hasZTest, hasZWrite, false, c2zWs.f8_pp, c2zWs.f9_pz, zRaw0 >> sh14, col0, 0, 0, 0);\n" ++
        "    const dz4: @Vector(4, u32) = @splat(c2zWrapMul(4, dzU));\n" ++
        "    const ds4: @Vector(4, u32) = @splat(c2zWrapMul(4, dsU));\n" ++
        "    const dt4: @Vector(4, u32) = @splat(c2zWrapMul(4, dtU));\n" ++
        "    const dr4: @Vector(4, u32) = @splat(c2zBitCast(u32, @mulWithOverflow(drdx, 4)[0]));\n" ++
        "    const dg4: @Vector(4, u32) = @splat(c2zBitCast(u32, @mulWithOverflow(dgdx, 4)[0]));\n" ++
        "    const db4: @Vector(4, u32) = @splat(c2zBitCast(u32, @mulWithOverflow(dbdx, 4)[0]));\n" ++
        "    const zRaw1: @Vector(4, u32) = @addWithOverflow(zRaw0, dz4)[0];\n" ++
        "    const col1: @Vector(4, u32) = c48ModTexFromVecs4(texPtr, @addWithOverflow(vs0, ds4)[0], @addWithOverflow(vt0, dt4)[0], @addWithOverflow(vr0, dr4)[0], @addWithOverflow(vg0, dg4)[0], @addWithOverflow(vb0, db4)[0]);\n" ++
        "    c45CommitPerspHalf4(hasZTest, hasZWrite, false, c2zWs.f8_pp + 4, c2zWs.f9_pz + 4, zRaw1 >> sh14, col1, 0, 0, 0);\n" ++
        "    c2zWs.f10_z = c2zWrapAdd(c2zWs.f10_z, c2zWrapMul(8, dzU));\n" ++
        "    c2zWs.f0_s = c2zWrapAdd(s0, c2zWrapMul(8, dsU));\n" ++
        "    c2zWs.f2_or1 = @addWithOverflow(c2zWs.f2_or1, @mulWithOverflow(drdx, 8)[0])[0];\n" ++
        "    c2zWs.f3_og1 = @addWithOverflow(c2zWs.f3_og1, @mulWithOverflow(dgdx, 8)[0])[0];\n" ++
        "    c2zWs.f4_ob1 = @addWithOverflow(c2zWs.f4_ob1, @mulWithOverflow(dbdx, 8)[0])[0];\n" ++
        "    c2zWs.f9_pz += 8;\n" ++
        "    c2zWs.f8_pp += 8;\n" ++
        "    c2zWs.f5_n -= 8;\n" ++
        "    c2zWs.f11_sz += ndszdx;\n" ++
        "    c2zWs.f12_tz += ndtzdx;\n" ++
        "}";
    if ((try replaceAllInPlace(gpa, &buf, persp_nb_old, persp_nb_new)) > 0) {
        st.persp_delta_step_upgraded += 1;
        changed = true;
    }

    const persp_bl_old =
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
        "}";
    const persp_bl_new =
        "inline fn c45ScanPerspTexBlend8(comptime hasZTest: bool, comptime hasZWrite: bool, c2zWs: anytype, texPtr: C2zCPtr(PIXEL), dzdx: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint, dszdx: GLfloat, dtzdx: GLfloat, fdzdx: GLfloat, fndzdx: GLfloat, ndszdx: GLfloat, ndtzdx: GLfloat, sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) void {\n" ++
        "    const zinv0: GLfloat = c2zWs.f9_zinv;\n" ++
        "    const ss: GLfloat = c2zWs.f13_sz * zinv0;\n" ++
        "    const tt: GLfloat = c2zWs.f14_tz * zinv0;\n" ++
        "    const s0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, ss)));\n" ++
        "    const t0: GLuint = c2zBitCast(GLuint, c2zTo(i32, c2zIntFromFloat(GLint, tt)));\n" ++
        "    const dsdx: GLint = @intFromFloat((dszdx - (ss * fdzdx)) * zinv0);\n" ++
        "    const dtdx: GLint = @intFromFloat((dtzdx - (tt * fdzdx)) * zinv0);\n" ++
        "    const fzl1: GLfloat = c2zWs.f8_fzl + fndzdx;\n" ++
        "    const zinv1: GLfloat = zinv0 * (2.0 - (fzl1 * zinv0));\n" ++
        "    c2zWs.f8_fzl = fzl1;\n" ++
        "    c2zWs.f9_zinv = zinv1 * (2.0 - (fzl1 * zinv1));\n" ++
        "    const dzU: GLuint = c2zTruncInt(GLuint, dzdx);\n" ++
        "    const dsU: GLuint = c2zTruncInt(GLuint, dsdx);\n" ++
        "    const dtU: GLuint = c2zTruncInt(GLuint, dtdx);\n" ++
        "    const sh14: @Vector(4, u5) = @splat(14);\n" ++
        "    const zRaw0: @Vector(4, u32) = c45LaneU4(c2zWs.f12_z, dzdx);\n" ++
        "    const vs0: @Vector(4, u32) = c45LaneU4(s0, dsdx);\n" ++
        "    const vt0: @Vector(4, u32) = c45LaneU4(t0, dtdx);\n" ++
        "    const vr0: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(c2zWs.f4_or1, drdx));\n" ++
        "    const vg0: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(c2zWs.f5_og1, dgdx));\n" ++
        "    const vb0: @Vector(4, u32) = c2zBitCast(@Vector(4, u32), c43LaneC4(c2zWs.f6_ob1, dbdx));\n" ++
        "    const col0: @Vector(4, u32) = c48ModTexFromVecs4(texPtr, vs0, vt0, vr0, vg0, vb0);\n" ++
        "    c45CommitPerspHalf4(hasZTest, hasZWrite, true, c2zWs.f10_pp, c2zWs.f11_pz, zRaw0 >> sh14, col0, sfactor, dfactor, zbblendeq);\n" ++
        "    const dz4: @Vector(4, u32) = @splat(c2zWrapMul(4, dzU));\n" ++
        "    const ds4: @Vector(4, u32) = @splat(c2zWrapMul(4, dsU));\n" ++
        "    const dt4: @Vector(4, u32) = @splat(c2zWrapMul(4, dtU));\n" ++
        "    const dr4: @Vector(4, u32) = @splat(c2zBitCast(u32, @mulWithOverflow(drdx, 4)[0]));\n" ++
        "    const dg4: @Vector(4, u32) = @splat(c2zBitCast(u32, @mulWithOverflow(dgdx, 4)[0]));\n" ++
        "    const db4: @Vector(4, u32) = @splat(c2zBitCast(u32, @mulWithOverflow(dbdx, 4)[0]));\n" ++
        "    const zRaw1: @Vector(4, u32) = @addWithOverflow(zRaw0, dz4)[0];\n" ++
        "    const col1: @Vector(4, u32) = c48ModTexFromVecs4(texPtr, @addWithOverflow(vs0, ds4)[0], @addWithOverflow(vt0, dt4)[0], @addWithOverflow(vr0, dr4)[0], @addWithOverflow(vg0, dg4)[0], @addWithOverflow(vb0, db4)[0]);\n" ++
        "    c45CommitPerspHalf4(hasZTest, hasZWrite, true, c2zWs.f10_pp + 4, c2zWs.f11_pz + 4, zRaw1 >> sh14, col1, sfactor, dfactor, zbblendeq);\n" ++
        "    c2zWs.f12_z = c2zWrapAdd(c2zWs.f12_z, c2zWrapMul(8, dzU));\n" ++
        "    c2zWs.f0_s = c2zWrapAdd(s0, c2zWrapMul(8, dsU));\n" ++
        "    c2zWs.f1_t = c2zWrapAdd(t0, c2zWrapMul(8, dtU));\n" ++
        "    c2zWs.f4_or1 = @addWithOverflow(c2zWs.f4_or1, @mulWithOverflow(drdx, 8)[0])[0];\n" ++
        "    c2zWs.f5_og1 = @addWithOverflow(c2zWs.f5_og1, @mulWithOverflow(dgdx, 8)[0])[0];\n" ++
        "    c2zWs.f6_ob1 = @addWithOverflow(c2zWs.f6_ob1, @mulWithOverflow(dbdx, 8)[0])[0];\n" ++
        "    c2zWs.f11_pz += 8;\n" ++
        "    c2zWs.f10_pp += 8;\n" ++
        "    c2zWs.f7_n -= 8;\n" ++
        "    c2zWs.f13_sz += ndszdx;\n" ++
        "    c2zWs.f14_tz += ndtzdx;\n" ++
        "}";
    if ((try replaceAllInPlace(gpa, &buf, persp_bl_old, persp_bl_new)) > 0) {
        st.persp_delta_step_upgraded += 1;
        changed = true;
    }

    const full_clr_old =
        "    const sl: C46TriSlopes = .{";
    const full_clr_new =
        "    if (totalTiles == 64 and g.wordCount == 1 and g.zMat[0] == 0 and g.colMat[0] == 0 and ty0 == 0 and ty1 == 8 and zbPtr.*.linesize == 256) {\n" ++
        "        const zFlat = c46PtrReinterp(C2zCPtr(GLushort), zbPtr.*.zbuf);\n" ++
        "        const pFlat = c46PtrReinterp(C2zCPtr(PIXEL), zbPtr.*.pbuf);\n" ++
        "        @memset(zFlat[0..4096], g.clearZ);\n" ++
        "        @memset(pFlat[0..4096], g.clearCol);\n" ++
        "        @memset(g.tileFloorZ[0..64], g.clearZ);\n" ++
        "        const all64: u64 = 0xFFFFFFFFFFFFFFFF;\n" ++
        "        g.zMat[0] = all64;\n" ++
        "        g.colMat[0] = all64;\n" ++
        "        g.floorDirty[0] = 0;\n" ++
        "    }\n" ++
        "    const sl: C46TriSlopes = .{";
    if (std.mem.indexOf(u8, buf, "const all64: u64 = 0xFFFFFFFFFFFFFFFF;") == null) {
        if ((try replaceAllInPlace(gpa, &buf, full_clr_old, full_clr_new)) > 0) {
            st.persp_delta_step_upgraded += 1;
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

pub fn upgradeTinyGlSimdDominationAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try upgradeTinyGlSimdDominationAstWithStats(gpa, src_z);
    return r.code;
}

test "Cycle 48 Step 2: tinygl SIMD128 domination upgrade parses with 0 Audit regressions" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        \\inline fn c45BlendPacked4() void {
        \\    const sr: @Vector(4, u32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sr0) & m24, GL_ZERO => z4, else => sr0 };
        \\}
    ;
    const pre = try audit.auditSource(gpa, sample);
    const res = try upgradeTinyGlSimdDominationAstWithStats(gpa, sample);
    defer gpa.free(res.code);
    try std.testing.expectEqual(@as(usize, 1), res.stats.persp_blend_fastpath_upgraded);
    const post = try audit.auditSource(gpa, res.code);
    try std.testing.expectEqual(@as(usize, 0), post.totalHits());
    try std.testing.expect(post.hasZeroRegressionsVs(pre));
}
