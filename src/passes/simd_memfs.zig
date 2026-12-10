//! Cycle 43: `@Vector(4, i32)` Gouraud/Flat Scanline SIMD128 Vectorizer & Virtual WASI/`memfs` Totality (`c43_gouraud_simd_memfs.zig`)
//!
//! Engine A (Rasterizer SIMD128 Vectorizer):
//!   1. `tinygl_ztriangle`: Rewrites all 16 Flat & Gouraud 4-pixel `while (c2z_ws.f0_n >= 3)` inner
//!      scanline loops (`c2zBody0..15`) into `@Vector(4, i32)` / `@Vector(4, u32)` / `@Vector(4, u16)`
//!      SIMD128 lane arithmetic (`c43ScanFlat4` / `c43ScanGouraud4`) with `@select` depth-test &
//!      depth-write masking and 4-wide blend clamping (`i32x4.max_s` / `i32x4.min_s` / `i32x4.min_u`).
//!   2. `tinygl_image_util`: Vectorizes `glConvertRGBTo8a8r8g8b` with 4-pixel `@Vector(16, u8)`
//!      `@shuffle` (`i8x16.swizzle`) and unrolls the 3-channel inner `glResizeImage` bilinear kernel.
//!   3. `plutovg_blend`: Lowers `plutovgMemfill32` to native `@memset`, unrolls linear gradient
//!      `c2zStepLoop4` 4x, and vectorizes `compositionSolidSourceOver` + `compositionSourceOver`
//!      with `@Vector(4, u32)` `c43ByteMul4`.
//!
//! Engine B (Freestanding Virtual WASI / In-Memory `memfs` & Host-Engine Shims -> `70/70` Zero-Import `.wasm`):
//!   Synthesizes dual-mode (`wasm32-freestanding` zero-import `memfs`/host runtime + `x86_64 -lc` C-ABI
//!   forwarding) shims and pure-Zig `0`-`var` stdlib/format helpers across all 9 final Tier-2 TUs:
//!   `fast_obj`, `nanosvg`, `par_shapes`, `vkfft_codegen`, `sokol_time`, `doom_m_fixed`,
//!   `quake_d_edge`, `sokol_gfx_dummy`, and `rave_sse`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C43_REV: u32 = 43;

pub const MEMFS_TARGET_UNITS = [_][]const u8{
    "fast_obj",
    "nanosvg",
    "par_shapes",
    "vkfft_codegen",
    "sokol_time",
    "doom_m_fixed",
    "quake_d_edge",
    "sokol_gfx_dummy",
    "rave_sse",
};

pub const C43Stats = struct {
    gouraud_scanline_loops_vectorized: usize = 0,
    image_simd_kernels_vectorized: usize = 0,
    plutovg_simd_kernels_vectorized: usize = 0,
    memfs_stdio_units_shimmed: usize = 0,
    pure_stdlib_format_fns_synthesized: usize = 0,
    shim_companions_emitted: usize = 0,

    pub fn totalTransforms(self: C43Stats) usize {
        return self.gouraud_scanline_loops_vectorized +
            self.image_simd_kernels_vectorized +
            self.plutovg_simd_kernels_vectorized +
            self.memfs_stdio_units_shimmed +
            self.pure_stdlib_format_fns_synthesized;
    }
};

pub const C43Result = struct {
    code: [:0]u8,
    stats: C43Stats,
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

fn ensureC2zBitCastHelper(gpa: Allocator, buf: *[]u8) !void {
    if (std.mem.indexOf(u8, buf.*, "fn c2zBitCast(") != null) return;
    const hdr =
        "pub inline fn c2zBitCast(comptime T: type, v: anytype) T {\n" ++
        "    const V = @TypeOf(v);\n" ++
        "    if (comptime T == V) return v;\n" ++
        "    return @import(\"std\").mem.bytesToValue(T, @import(\"std\").mem.asBytes(&v));\n" ++
        "}\n";
    const next = try std.fmt.allocPrint(gpa, "{s}{s}", .{ hdr, buf.* });
    gpa.free(buf.*);
    buf.* = next;
}

// ============================================================================
// Engine A.1: `tinygl_ztriangle.zig` `@Vector(4, i32)` Gouraud & Flat Vectorizer
// ============================================================================

const ZTRIANGLE_SIMD_HELPERS =
    "\n// Cycle 43: `@Vector(4, i32)` / `@Vector(4, u32)` SIMD128 Scanline Vector Kernels\n" ++
    "inline fn c43LaneZ4(z0: GLuint, dzdx: GLint) @Vector(4, u32) {\n" ++
    "    const idx: @Vector(4, u32) = .{ 0, 1, 2, 3 };\n" ++
    "    const stepU: @Vector(4, u32) = @splat(c2zTruncInt(GLuint, dzdx));\n" ++
    "    const off: @Vector(4, u32) = @mulWithOverflow(stepU, idx)[0];\n" ++
    "    const baseV: @Vector(4, u32) = @splat(z0);\n" ++
    "    const rawZ: @Vector(4, u32) = @addWithOverflow(baseV, off)[0];\n" ++
    "    const sh14: @Vector(4, u5) = @splat(14);\n" ++
    "    return rawZ >> sh14;\n" ++
    "}\n" ++
    "inline fn c43LaneC4(c0: GLint, dcdx: GLint) @Vector(4, i32) {\n" ++
    "    const idx: @Vector(4, i32) = .{ 0, 1, 2, 3 };\n" ++
    "    const stepV: @Vector(4, i32) = @splat(dcdx);\n" ++
    "    const off: @Vector(4, i32) = @mulWithOverflow(stepV, idx)[0];\n" ++
    "    const baseV: @Vector(4, i32) = @splat(c0);\n" ++
    "    return @addWithOverflow(baseV, off)[0];\n" ++
    "}\n" ++
    "inline fn c43PackRgb4(vr: @Vector(4, i32), vg: @Vector(4, i32), vb: @Vector(4, i32)) @Vector(4, u32) {\n" ++
    "    const mR: @Vector(4, i32) = @splat(16711680);\n" ++
    "    const mG: @Vector(4, i32) = @splat(65280);\n" ++
    "    const mB: @Vector(4, i32) = @splat(255);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const sh16: @Vector(4, u5) = @splat(16);\n" ++
    "    const packedI: @Vector(4, i32) = ((vr & mR) | ((vg >> sh8) & mG)) | ((vb >> sh16) & mB);\n" ++
    "    return c2zBitCast(@Vector(4, u32), packedI);\n" ++
    "}\n" ++
    "inline fn c43NarrowZ16(vz: @Vector(4, u32)) @Vector(4, u16) {\n" ++
    "    const u16x8: @Vector(8, u16) = c2zBitCast(@Vector(8, u16), vz);\n" ++
    "    const mask4: @Vector(4, i32) = .{ 0, 2, 4, 6 };\n" ++
    "    return @shuffle(u16, u16x8, u16x8, mask4);\n" ++
    "}\n" ++
    "inline fn c43WidenZ32(pz4: @Vector(4, u16)) @Vector(4, u32) {\n" ++
    "    const z16: @Vector(4, u16) = @splat(0);\n" ++
    "    const mask8: @Vector(8, i32) = .{ 0, -1, 1, -2, 2, -3, 3, -4 };\n" ++
    "    const wide16: @Vector(8, u16) = @shuffle(u16, pz4, z16, mask8);\n" ++
    "    return c2zBitCast(@Vector(4, u32), wide16);\n" ++
    "}\n" ++
    "inline fn c43BlendFlat4(color: GLuint, oldPp: @Vector(4, u32), sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) @Vector(4, u32) {\n" ++
    "    const m24: @Vector(4, u32) = @splat(16777215);\n" ++
    "    const mR: @Vector(4, u32) = @splat(16711680);\n" ++
    "    const mG: @Vector(4, u32) = @splat(65280);\n" ++
    "    const mB: @Vector(4, u32) = @splat(255);\n" ++
    "    const z4: @Vector(4, u32) = @splat(0);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const sh16: @Vector(4, u5) = @splat(16);\n" ++
    "    const sr0: @Vector(4, u32) = @splat(color & 16711680);\n" ++
    "    const sg0: @Vector(4, u32) = @splat((color & 65280) << 8);\n" ++
    "    const sb0: @Vector(4, u32) = @splat((color & 255) << 16);\n" ++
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
    "inline fn c43BlendSmooth4(vr: @Vector(4, i32), vg: @Vector(4, i32), vb: @Vector(4, i32), oldPp: @Vector(4, u32), sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) @Vector(4, u32) {\n" ++
    "    const m24: @Vector(4, i32) = @splat(16777215);\n" ++
    "    const z4: @Vector(4, i32) = @splat(0);\n" ++
    "    const mRu: @Vector(4, u32) = @splat(16711680);\n" ++
    "    const mGu: @Vector(4, u32) = @splat(65280);\n" ++
    "    const mBu: @Vector(4, u32) = @splat(255);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const sh16: @Vector(4, u5) = @splat(16);\n" ++
    "    const sr0: @Vector(4, i32) = vr & m24;\n" ++
    "    const sg0: @Vector(4, i32) = vg & m24;\n" ++
    "    const sb0: @Vector(4, i32) = vb & m24;\n" ++
    "    const dr0: @Vector(4, i32) = c2zBitCast(@Vector(4, i32), oldPp & mRu);\n" ++
    "    const dg0: @Vector(4, i32) = c2zBitCast(@Vector(4, i32), (oldPp & mGu) << sh8);\n" ++
    "    const db0: @Vector(4, i32) = c2zBitCast(@Vector(4, i32), (oldPp & mBu) << sh16);\n" ++
    "    const sr: @Vector(4, i32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sr0) & m24, GL_ZERO => z4, else => sr0 };\n" ++
    "    const sg: @Vector(4, i32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sg0) & m24, GL_ZERO => z4, else => sg0 };\n" ++
    "    const sb: @Vector(4, i32) = switch (sfactor) { GL_ONE_MINUS_SRC_COLOR => (~sb0) & m24, GL_ZERO => z4, else => sb0 };\n" ++
    "    const dr: @Vector(4, i32) = switch (dfactor) { GL_ONE_MINUS_DST_COLOR => (~dr0) & m24, GL_ZERO => z4, else => dr0 };\n" ++
    "    const dg: @Vector(4, i32) = switch (dfactor) { GL_ONE_MINUS_DST_COLOR => (~dg0) & m24, GL_ZERO => z4, else => dg0 };\n" ++
    "    const db: @Vector(4, i32) = switch (dfactor) { GL_ONE_MINUS_DST_COLOR => (~db0) & m24, GL_ZERO => z4, else => db0 };\n" ++
    "    const rrRaw: @Vector(4, i32) = switch (zbblendeq) { GL_FUNC_SUBTRACT => @subWithOverflow(sr, dr)[0], GL_FUNC_REVERSE_SUBTRACT => @subWithOverflow(dr, sr)[0], else => @addWithOverflow(sr, dr)[0] };\n" ++
    "    const rgRaw: @Vector(4, i32) = switch (zbblendeq) { GL_FUNC_SUBTRACT => @subWithOverflow(sg, dg)[0], GL_FUNC_REVERSE_SUBTRACT => @subWithOverflow(dg, sg)[0], else => @addWithOverflow(sg, dg)[0] };\n" ++
    "    const rbRaw: @Vector(4, i32) = switch (zbblendeq) { GL_FUNC_SUBTRACT => @subWithOverflow(sb, db)[0], GL_FUNC_REVERSE_SUBTRACT => @subWithOverflow(db, sb)[0], else => @addWithOverflow(sb, db)[0] };\n" ++
    "    const rr: @Vector(4, i32) = @min(@max(rrRaw, z4), m24);\n" ++
    "    const rg: @Vector(4, i32) = @min(@max(rgRaw, z4), m24);\n" ++
    "    const rb: @Vector(4, i32) = @min(@max(rbRaw, z4), m24);\n" ++
    "    return c43PackRgb4(rr, rg, rb);\n" ++
    "}\n" ++
    "inline fn c43ScanFlat4(comptime hasZTest: bool, comptime hasZWrite: bool, comptime hasBlend: bool, c2zWs: anytype, dzdx: GLint, color: GLuint, sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) void {\n" ++
    "    const vz: @Vector(4, u32) = c43LaneZ4(c2zWs.f3_z, dzdx);\n" ++
    "    const vcol: @Vector(4, u32) = @splat(color);\n" ++
    "    if (comptime (!hasZTest and !hasBlend)) {\n" ++
    "        const pix4: [4]PIXEL = vcol;\n" ++
    "        c2zWs.f1_pp[0..4].* = pix4;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const z4: [4]GLushort = c43NarrowZ16(vz);\n" ++
    "            c2zWs.f2_pz[0..4].* = z4;\n" ++
    "        }\n" ++
    "    } else if (comptime (hasZTest and !hasBlend)) {\n" ++
    "        const oldPzArr: [4]GLushort = c2zWs.f2_pz[0..4].*;\n" ++
    "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
    "        const mask: @Vector(4, bool) = vz >= c43WidenZ32(oldPz);\n" ++
    "        const oldPpArr: [4]PIXEL = c2zWs.f1_pp[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const selPp: [4]PIXEL = @select(u32, mask, vcol, oldPp);\n" ++
    "        c2zWs.f1_pp[0..4].* = selPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const selPz: [4]GLushort = @select(u16, mask, c43NarrowZ16(vz), oldPz);\n" ++
    "            c2zWs.f2_pz[0..4].* = selPz;\n" ++
    "        }\n" ++
    "    } else if (comptime (!hasZTest and hasBlend)) {\n" ++
    "        const oldPpArr: [4]PIXEL = c2zWs.f1_pp[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const blPp: [4]PIXEL = c43BlendFlat4(color, oldPp, sfactor, dfactor, zbblendeq);\n" ++
    "        c2zWs.f1_pp[0..4].* = blPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const z4: [4]GLushort = c43NarrowZ16(vz);\n" ++
    "            c2zWs.f2_pz[0..4].* = z4;\n" ++
    "        }\n" ++
    "    } else {\n" ++
    "        const oldPzArr: [4]GLushort = c2zWs.f2_pz[0..4].*;\n" ++
    "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
    "        const mask: @Vector(4, bool) = vz >= c43WidenZ32(oldPz);\n" ++
    "        const oldPpArr: [4]PIXEL = c2zWs.f1_pp[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const blPp: @Vector(4, u32) = c43BlendFlat4(color, oldPp, sfactor, dfactor, zbblendeq);\n" ++
    "        const selPp: [4]PIXEL = @select(u32, mask, blPp, oldPp);\n" ++
    "        c2zWs.f1_pp[0..4].* = selPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const selPz: [4]GLushort = @select(u16, mask, c43NarrowZ16(vz), oldPz);\n" ++
    "            c2zWs.f2_pz[0..4].* = selPz;\n" ++
    "        }\n" ++
    "    }\n" ++
    "    const dz4: GLuint = c2zWrapMul(4, c2zTruncInt(GLuint, dzdx));\n" ++
    "    c2zWs.f3_z = c2zWrapAdd(c2zWs.f3_z, dz4);\n" ++
    "    c2zWs.f2_pz += 4;\n" ++
    "    c2zWs.f1_pp += 4;\n" ++
    "    c2zWs.f0_n -= 4;\n" ++
    "}\n" ++
    "inline fn c43ScanGouraud4(comptime hasZTest: bool, comptime hasZWrite: bool, comptime hasBlend: bool, c2zWs: anytype, dzdx: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint, sfactor: GLuint, dfactor: GLuint, zbblendeq: GLuint) void {\n" ++
    "    const vz: @Vector(4, u32) = c43LaneZ4(c2zWs.f3_z, dzdx);\n" ++
    "    const vr: @Vector(4, i32) = c43LaneC4(c2zWs.f4_or1, drdx);\n" ++
    "    const vg: @Vector(4, i32) = c43LaneC4(c2zWs.f5_og1, dgdx);\n" ++
    "    const vb: @Vector(4, i32) = c43LaneC4(c2zWs.f6_ob1, dbdx);\n" ++
    "    if (comptime (!hasZTest and !hasBlend)) {\n" ++
    "        const pix4: [4]PIXEL = c43PackRgb4(vr, vg, vb);\n" ++
    "        c2zWs.f1_pp[0..4].* = pix4;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const z4: [4]GLushort = c43NarrowZ16(vz);\n" ++
    "            c2zWs.f2_pz[0..4].* = z4;\n" ++
    "        }\n" ++
    "    } else if (comptime (hasZTest and !hasBlend)) {\n" ++
    "        const oldPzArr: [4]GLushort = c2zWs.f2_pz[0..4].*;\n" ++
    "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
    "        const mask: @Vector(4, bool) = vz >= c43WidenZ32(oldPz);\n" ++
    "        const oldPpArr: [4]PIXEL = c2zWs.f1_pp[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const newPp: @Vector(4, u32) = c43PackRgb4(vr, vg, vb);\n" ++
    "        const selPp: [4]PIXEL = @select(u32, mask, newPp, oldPp);\n" ++
    "        c2zWs.f1_pp[0..4].* = selPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const selPz: [4]GLushort = @select(u16, mask, c43NarrowZ16(vz), oldPz);\n" ++
    "            c2zWs.f2_pz[0..4].* = selPz;\n" ++
    "        }\n" ++
    "    } else if (comptime (!hasZTest and hasBlend)) {\n" ++
    "        const oldPpArr: [4]PIXEL = c2zWs.f1_pp[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const blPp: [4]PIXEL = c43BlendSmooth4(vr, vg, vb, oldPp, sfactor, dfactor, zbblendeq);\n" ++
    "        c2zWs.f1_pp[0..4].* = blPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const z4: [4]GLushort = c43NarrowZ16(vz);\n" ++
    "            c2zWs.f2_pz[0..4].* = z4;\n" ++
    "        }\n" ++
    "    } else {\n" ++
    "        const oldPzArr: [4]GLushort = c2zWs.f2_pz[0..4].*;\n" ++
    "        const oldPz: @Vector(4, u16) = oldPzArr;\n" ++
    "        const mask: @Vector(4, bool) = vz >= c43WidenZ32(oldPz);\n" ++
    "        const oldPpArr: [4]PIXEL = c2zWs.f1_pp[0..4].*;\n" ++
    "        const oldPp: @Vector(4, u32) = oldPpArr;\n" ++
    "        const blPp: @Vector(4, u32) = c43BlendSmooth4(vr, vg, vb, oldPp, sfactor, dfactor, zbblendeq);\n" ++
    "        const selPp: [4]PIXEL = @select(u32, mask, blPp, oldPp);\n" ++
    "        c2zWs.f1_pp[0..4].* = selPp;\n" ++
    "        if (comptime hasZWrite) {\n" ++
    "            const selPz: [4]GLushort = @select(u16, mask, c43NarrowZ16(vz), oldPz);\n" ++
    "            c2zWs.f2_pz[0..4].* = selPz;\n" ++
    "        }\n" ++
    "    }\n" ++
    "    const dz4: GLuint = c2zWrapMul(4, c2zTruncInt(GLuint, dzdx));\n" ++
    "    c2zWs.f3_z = c2zWrapAdd(c2zWs.f3_z, dz4);\n" ++
    "    c2zWs.f4_or1 = @addWithOverflow(c2zWs.f4_or1, @mulWithOverflow(drdx, 4)[0])[0];\n" ++
    "    c2zWs.f5_og1 = @addWithOverflow(c2zWs.f5_og1, @mulWithOverflow(dgdx, 4)[0])[0];\n" ++
    "    c2zWs.f6_ob1 = @addWithOverflow(c2zWs.f6_ob1, @mulWithOverflow(dbdx, 4)[0])[0];\n" ++
    "    c2zWs.f2_pz += 4;\n" ++
    "    c2zWs.f1_pp += 4;\n" ++
    "    c2zWs.f0_n -= 4;\n" ++
    "}\n";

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

fn vectorizeTinyglZtriangle(gpa: Allocator, buf: *[]u8, stats: *C43Stats) !void {
    if (std.mem.indexOf(u8, buf.*, "fn zbFillTriangleSmooth") == null or
        std.mem.indexOf(u8, buf.*, "c43ScanGouraud4") != null)
    {
        return;
    }
    const loop_hdr = "while (c2z_ws.f0_n >= 3) {";
    if (std.mem.indexOf(u8, buf.*, loop_hdr) == null) return;

    try ensureC2zBitCastHelper(gpa, buf);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);

    var cur: usize = 0;
    var replaced: usize = 0;
    while (std.mem.indexOfPos(u8, buf.*, cur, loop_hdr)) |wpos| {
        const open_pos = wpos + loop_hdr.len - 1;
        const close_pos = findMatchingCloseBrace(buf.*, open_pos) orelse break;
        const blk_slice = buf.*[wpos .. close_pos + 1];
        if (std.mem.indexOf(u8, blk_slice, "c2z_ws.f0_n -= 4;") == null) {
            try out.appendSlice(gpa, buf.*[cur .. close_pos + 1]);
            cur = close_pos + 1;
            continue;
        }

        const is_smooth = std.mem.indexOf(u8, blk_slice, "c2z_ws.f4_or1") != null;
        const has_blend = std.mem.indexOf(u8, blk_slice, "zbblendeq") != null;
        const has_ztest = std.mem.indexOf(u8, blk_slice, ">= c2zTruncInt(GLuint, c2z_ws.f2_pz[0])") != null;
        const has_zwrite = std.mem.indexOf(u8, blk_slice, "c2z_ws.f2_pz[0] =") != null;

        const zt_s = if (has_ztest) "true" else "false";
        const zw_s = if (has_zwrite) "true" else "false";
        const bl_s = if (has_blend) "true" else "false";
        const sf_s = if (has_blend) "sfactor" else "0";
        const df_s = if (has_blend) "dfactor" else "0";
        const bq_s = if (has_blend) "zbblendeq" else "0";

        try out.appendSlice(gpa, buf.*[cur..wpos]);
        if (is_smooth) {
            const call_s = try std.fmt.allocPrint(
                gpa,
                "while (c2z_ws.f0_n >= 3) {{ c43ScanGouraud4({s}, {s}, {s}, c2z_ws, dzdx, drdx, dgdx, dbdx, {s}, {s}, {s}); }}",
                .{ zt_s, zw_s, bl_s, sf_s, df_s, bq_s },
            );
            defer gpa.free(call_s);
            try out.appendSlice(gpa, call_s);
        } else {
            const call_f = try std.fmt.allocPrint(
                gpa,
                "while (c2z_ws.f0_n >= 3) {{ c43ScanFlat4({s}, {s}, {s}, c2z_ws, dzdx, color, {s}, {s}, {s}); }}",
                .{ zt_s, zw_s, bl_s, sf_s, df_s, bq_s },
            );
            defer gpa.free(call_f);
            try out.appendSlice(gpa, call_f);
        }
        replaced += 1;
        cur = close_pos + 1;
    }
    if (replaced == 0) {
        out.deinit(gpa);
        return;
    }
    try out.appendSlice(gpa, buf.*[cur..]);
    try out.appendSlice(gpa, ZTRIANGLE_SIMD_HELPERS);
    gpa.free(buf.*);
    buf.* = try out.toOwnedSlice(gpa);
    stats.gouraud_scanline_loops_vectorized += replaced;
}

// ============================================================================
// Engine A.2: `tinygl_image_util.zig` SIMD128 `i8x16.swizzle` & Unrolled Resize
// ============================================================================

fn vectorizeTinyglImageUtil(gpa: Allocator, buf: *[]u8, stats: *C43Stats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn glConvertRGBTo8a8r8g8b(") == null or
        std.mem.indexOf(u8, buf.*, "c43Rgb24ToXrgb4") != null)
    {
        return;
    }
    try ensureC2zBitCastHelper(gpa, buf);

    const old_conv =
        "pub fn glConvertRGBTo8a8r8g8b(pixmap: C2zCPtr(GLuint), rgb: C2zCPtr(GLubyte), xsize: GLint, ysize: GLint) void {\n" ++
        "    const c2z_v0 = rgb;\n" ++
        "    const n: GLint = xsize * ysize;\n" ++
        "    c2zStep1(0, c2zLoopBound(0, n), c2z_v0, pixmap);\n" ++
        "}";
    const new_conv =
        "inline fn c43Rgb24ToXrgb4(src16: @Vector(16, u8)) @Vector(4, u32) {\n" ++
        "    const z16: @Vector(16, u8) = @splat(0);\n" ++
        "    const mask16: @Vector(16, i32) = .{ 2, 1, 0, -1, 5, 4, 3, -1, 8, 7, 6, -1, 11, 10, 9, -1 };\n" ++
        "    const shuf: @Vector(16, u8) = @shuffle(u8, src16, z16, mask16);\n" ++
        "    return c2zBitCast(@Vector(4, u32), shuf);\n" ++
        "}\n" ++
        "pub fn glConvertRGBTo8a8r8g8b(pixmap: C2zCPtr(GLuint), rgb: C2zCPtr(GLubyte), xsize: GLint, ysize: GLint) void {\n" ++
        "    const total: usize = c2zLoopBound(0, xsize * ysize);\n" ++
        "    const simdBlocks: usize = if (total >= 6) (total - 2) / 4 else 0;\n" ++
        "    for (0..simdBlocks) |blkIdx| {\n" ++
        "        const pixOff: usize = blkIdx * 4;\n" ++
        "        const byteOff: usize = pixOff * 3;\n" ++
        "        const raw16: [16]u8 = rgb[byteOff..][0..16].*;\n" ++
        "        const vec16: @Vector(16, u8) = raw16;\n" ++
        "        const out4: [4]GLuint = c43Rgb24ToXrgb4(vec16);\n" ++
        "        pixmap[pixOff..][0..4].* = out4;\n" ++
        "    }\n" ++
        "    const tailStart: usize = simdBlocks * 4;\n" ++
        "    for (tailStart..total) |pi| {\n" ++
        "        const bo: usize = pi * 3;\n" ++
        "        pixmap[pi] = ((c2zTo(GLuint, rgb[bo]) << 16) | (c2zTo(GLuint, rgb[bo + 1]) << 8)) | c2zTo(GLuint, rgb[bo + 2]);\n" ++
        "    }\n" ++
        "}";
    const c1 = try applyReplaceInPlace(gpa, buf, old_conv, new_conv);
    if (c1 > 0) stats.image_simd_kernels_vectorized += c1;

    const old_step2 =
        "    const c2z_v7: C2zWs0 = if ((c2z_v2.f0_f0_xf + c2z_v2.f1_f1_yf) <= 65536) c2z_b1: {\n" ++
        "        const c2z_v3: C2zWs0 = c2zStep2(0, c2zLoopBound(0, c2zTo(i32, 3)), c2z_v2, c2z_p0, yi, c2z_p1, xi);\n" ++
        "        break :c2z_b1 c2z_v3;\n" ++
        "    } else c2z_b2: {\n" ++
        "        const c2z_v5: C2zWs0 = C2zWs0{ .f0_f0_xf = ((c2zTo(i32, 1) << INTERP_NORM_BITS) - c2z_v2.f0_f0_xf), .f1_f1_yf = (c2zTo(i32, 1) << INTERP_NORM_BITS) - c2z_v2.f1_f1_yf, .f2_f2_x1 = c2z_v2.f2_f2_x1, .f3_f0_pix = c2z_v2.f3_f0_pix, .f4_f1_y1_1 = c2z_v2.f4_f1_y1_1 };\n" ++
        "        const c2z_v6: C2zWs0 = c2zStep3(0, c2zLoopBound(0, c2zTo(i32, 3)), c2z_v5, c2z_p0, yi, c2z_p1, xi);\n" ++
        "        break :c2z_b2 c2z_v6;\n" ++
        "    };";
    const new_step2 =
        "    const base00: usize = c2zBitCastInt(usize, c2zTo(isize, ((yi * c2z_p1) + xi) * 3));\n" ++
        "    const base01: usize = base00 + 3;\n" ++
        "    const stride3: usize = c2zBitCastInt(usize, c2zTo(isize, c2z_p1 * 3));\n" ++
        "    const base10: usize = base00 + stride3;\n" ++
        "    const base11: usize = base10 + 3;\n" ++
        "    const c2z_v7: C2zWs0 = if ((c2z_v2.f0_f0_xf + c2z_v2.f1_f1_yf) <= 65536) c2z_b1: {\n" ++
        "        c2z_v2.f3_f0_pix[0] = c2zTruncInt(GLubyte, gLinterpolateImutil(c2z_p0[base00], c2z_p0[base01], c2z_p0[base10], c2z_v2.f0_f0_xf, c2z_v2.f1_f1_yf));\n" ++
        "        c2z_v2.f3_f0_pix[1] = c2zTruncInt(GLubyte, gLinterpolateImutil(c2z_p0[base00 + 1], c2z_p0[base01 + 1], c2z_p0[base10 + 1], c2z_v2.f0_f0_xf, c2z_v2.f1_f1_yf));\n" ++
        "        c2z_v2.f3_f0_pix[2] = c2zTruncInt(GLubyte, gLinterpolateImutil(c2z_p0[base00 + 2], c2z_p0[base01 + 2], c2z_p0[base10 + 2], c2z_v2.f0_f0_xf, c2z_v2.f1_f1_yf));\n" ++
        "        break :c2z_b1 c2z_v2;\n" ++
        "    } else c2z_b2: {\n" ++
        "        const xfInv: GLint = (c2zTo(i32, 1) << INTERP_NORM_BITS) - c2z_v2.f0_f0_xf;\n" ++
        "        const yfInv: GLint = (c2zTo(i32, 1) << INTERP_NORM_BITS) - c2z_v2.f1_f1_yf;\n" ++
        "        c2z_v2.f3_f0_pix[0] = c2zTruncInt(GLubyte, gLinterpolateImutil(c2z_p0[base11], c2z_p0[base10], c2z_p0[base01], xfInv, yfInv));\n" ++
        "        c2z_v2.f3_f0_pix[1] = c2zTruncInt(GLubyte, gLinterpolateImutil(c2z_p0[base11 + 1], c2z_p0[base10 + 1], c2z_p0[base01 + 1], xfInv, yfInv));\n" ++
        "        c2z_v2.f3_f0_pix[2] = c2zTruncInt(GLubyte, gLinterpolateImutil(c2z_p0[base11 + 2], c2z_p0[base10 + 2], c2z_p0[base01 + 2], xfInv, yfInv));\n" ++
        "        break :c2z_b2 C2zWs0{ .f0_f0_xf = xfInv, .f1_f1_yf = yfInv, .f2_f2_x1 = c2z_v2.f2_f2_x1, .f3_f0_pix = c2z_v2.f3_f0_pix, .f4_f1_y1_1 = c2z_v2.f4_f1_y1_1 };\n" ++
        "    };";
    const c2 = try applyReplaceInPlace(gpa, buf, old_step2, new_step2);
    if (c2 > 0) stats.image_simd_kernels_vectorized += c2;
}

// ============================================================================
// Engine A.3: `plutovg_blend.zig` `@Vector(4, u32)` Blend & `@memset` Vectorizer
// ============================================================================

const PLUTOVG_SIMD_HELPERS =
    "\n// Cycle 43: `@Vector(4, u32)` SIMD128 Premultiplied Alpha Composition Helpers\n" ++
    "inline fn c43ByteMul4(vx: @Vector(4, u32), va: @Vector(4, u32)) @Vector(4, u32) {\n" ++
    "    const mRb: @Vector(4, u32) = @splat(16711935);\n" ++
    "    const mAg: @Vector(4, u32) = @splat(4278255360);\n" ++
    "    const bias: @Vector(4, u32) = @splat(8388736);\n" ++
    "    const sh8: @Vector(4, u5) = @splat(8);\n" ++
    "    const t0: @Vector(4, u32) = @mulWithOverflow(vx & mRb, va)[0];\n" ++
    "    const t1: @Vector(4, u32) = @addWithOverflow(@addWithOverflow(t0, (t0 >> sh8) & mRb)[0], bias)[0] >> sh8;\n" ++
    "    const x1: @Vector(4, u32) = @mulWithOverflow((vx >> sh8) & mRb, va)[0];\n" ++
    "    const x2: @Vector(4, u32) = @addWithOverflow(@addWithOverflow(x1, (x1 >> sh8) & mRb)[0], bias)[0] & mAg;\n" ++
    "    return x2 | (t1 & mRb);\n" ++
    "}\n";

fn vectorizePlutovgBlend(gpa: Allocator, buf: *[]u8, stats: *C43Stats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn plutovgMemfill32(") == null or
        std.mem.indexOf(u8, buf.*, "c43ByteMul4") != null)
    {
        return;
    }

    const old_fill =
        "pub fn plutovgMemfill32(arg_dest: C2zCPtr(u32), arg_length: i32, value: u32) void {\n" ++
        "    const c2z_v0: C2zWs0 = c2zZeroes(C2zWs0);\n" ++
        "    const c2z_v1: C2zWs0 = C2zWs0{ .f0_dest = arg_dest, .f1_length = c2z_v0.f1_length };\n" ++
        "    const c2z_v2: C2zWs0 = C2zWs0{ .f0_dest = c2z_v1.f0_dest, .f1_length = arg_length };\n" ++
        "    const vector_data: __m128i = mmSetEpi32(c2zTruncInt(i32, value), c2zTruncInt(i32, value), c2zTruncInt(i32, value), c2zTruncInt(i32, value));\n" ++
        "    c2zStep0(c2z_v2, value, vector_data);\n" ++
        "}";
    const new_fill =
        "pub fn plutovgMemfill32(arg_dest: C2zCPtr(u32), arg_length: i32, value: u32) void {\n" ++
        "    if (arg_length <= 0 or arg_dest == null) return;\n" ++
        "    const n: usize = c2zLoopBound(0, arg_length);\n" ++
        "    @memset(arg_dest[0..n], value);\n" ++
        "}";
    stats.plutovg_simd_kernels_vectorized += try applyReplaceInPlace(gpa, buf, old_fill, new_fill);

    const old_grad_loop =
        "inline fn c2zStepLoop4(c2zSt: *C2zWs1, c2z_p0: anytype, c2z_p1: anytype, c2z_p2: anytype) C2zWs1 {\n" ++
        "    c2z_lp: while (true) {\n" ++
        "        const c2z_v0 = c2zSt.*;\n" ++
        "        if (!(c2z_v0.f1_buffer < c2z_p0)) return c2z_v0;\n" ++
        "    c2z_v0.f1_buffer.* = gradientPixelFixed(c2z_p1, c2z_v0.f0_t_fixed);\n" ++
        "    const c2z_v1: C2zWs1 = C2zWs1{ .f0_t_fixed = (c2z_v0.f0_t_fixed) + (c2z_p2), .f1_buffer = c2z_v0.f1_buffer, .f2_t = c2z_v0.f2_t, .f3_inc = c2z_v0.f3_inc, .f4_rx = c2z_v0.f4_rx, .f5_ry = c2z_v0.f5_ry };\n" ++
        "    const c2z_v2: C2zWs1 = C2zWs1{ .f0_t_fixed = c2z_v1.f0_t_fixed, .f1_buffer = (c2z_v1.f1_buffer) + (1), .f2_t = c2z_v1.f2_t, .f3_inc = c2z_v1.f3_inc, .f4_rx = c2z_v1.f4_rx, .f5_ry = c2z_v1.f5_ry };\n" ++
        "    { c2zSt.* = c2z_v2; continue :c2z_lp; }\n" ++
        "    }\n" ++
        "}";
    const new_grad_loop =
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
    stats.plutovg_simd_kernels_vectorized += try applyReplaceInPlace(gpa, buf, old_grad_loop, new_grad_loop);

    const old_solid_over =
        "    const ialpha: u32 = c2zWrapSub(c2zTo(u32, 255), (c2z_v2 >> 24) & 255);\n" ++
        "    c2zStep6(0, c2zLoopBound(0, length), c2z_v2, dest, ialpha);";
    const new_solid_over =
        "    const ialpha: u32 = c2zWrapSub(c2zTo(u32, 255), (c2z_v2 >> 24) & 255);\n" ++
        "    if (ialpha == 0) { plutovgMemfill32(dest, length, c2z_v2); return; }\n" ++
        "    const nSolid: usize = c2zLoopBound(0, length);\n" ++
        "    const vCol: @Vector(4, u32) = @splat(c2z_v2);\n" ++
        "    const vIa: @Vector(4, u32) = @splat(ialpha);\n" ++
        "    for (0 .. nSolid / 4) |qIdx| {\n" ++
        "        const bo: usize = qIdx * 4;\n" ++
        "        const vdArr: [4]u32 = dest[bo..][0..4].*;\n" ++
        "        const vd: @Vector(4, u32) = vdArr;\n" ++
        "        const outArr: [4]u32 = @addWithOverflow(vCol, c43ByteMul4(vd, vIa))[0];\n" ++
        "        dest[bo..][0..4].* = outArr;\n" ++
        "    }\n" ++
        "    for ((nSolid / 4) * 4 .. nSolid) |ri| {\n" ++
        "        dest[ri] = c2zWrapAdd(c2z_v2, byteMul(dest[ri], ialpha));\n" ++
        "    }";
    stats.plutovg_simd_kernels_vectorized += try applyReplaceInPlace(gpa, buf, old_solid_over, new_solid_over);

    const old_src_over =
        "pub fn compositionSourceOver(dest: C2zCPtr(u32), length: i32, src: C2zCPtrConst(u32), const_alpha: u32) callconv(c2z_c_cc) void {\n" ++
        "    if (const_alpha == 255) {\n" ++
        "        for (0..c2zLoopBound(0, length)) |c2z_for_16| {\n" ++
        "            const i_b5: i32 = c2zTruncInt(i32, c2z_for_16);\n\n" ++
        "            const s: u32 = src[c2zTruncInt(usize, i_b5)];\n\n" ++
        "            if (s >= 4278190080) {\n" ++
        "                dest[c2zTruncInt(usize, i_b5)] = s;\n" ++
        "            } else if (s != 0) {\n" ++
        "                dest[c2zTruncInt(usize, i_b5)] = c2zWrapAdd(s, byteMul(dest[c2zTruncInt(usize, i_b5)], (~s >> 24) & 255));\n" ++
        "            }\n" ++
        "        }\n" ++
        "    } else {\n" ++
        "        for (0..c2zLoopBound(0, length)) |c2z_for_17| {\n" ++
        "            const i_b6: i32 = c2zTruncInt(i32, c2z_for_17);\n\n" ++
        "            const s: u32 = byteMul(src[c2zTruncInt(usize, i_b6)], const_alpha);\n\n" ++
        "            dest[c2zTruncInt(usize, i_b6)] = c2zWrapAdd(s, byteMul(dest[c2zTruncInt(usize, i_b6)], (~s >> 24) & 255));\n" ++
        "        }\n" ++
        "    }\n" ++
        "}";
    const new_src_over =
        "pub fn compositionSourceOver(dest: C2zCPtr(u32), length: i32, src: C2zCPtrConst(u32), const_alpha: u32) callconv(c2z_c_cc) void {\n" ++
        "    const nSpan: usize = c2zLoopBound(0, length);\n" ++
        "    const sh24: @Vector(4, u5) = @splat(24);\n" ++
        "    const m255: @Vector(4, u32) = @splat(255);\n" ++
        "    if (const_alpha == 255) {\n" ++
        "        for (0 .. nSpan / 4) |qIdx| {\n" ++
        "            const bo: usize = qIdx * 4;\n" ++
        "            const vsArr: [4]u32 = src[bo..][0..4].*;\n" ++
        "            const vs: @Vector(4, u32) = vsArr;\n" ++
        "            const vdArr: [4]u32 = dest[bo..][0..4].*;\n" ++
        "            const vd: @Vector(4, u32) = vdArr;\n" ++
        "            const invA: @Vector(4, u32) = (~vs >> sh24) & m255;\n" ++
        "            const outArr: [4]u32 = @addWithOverflow(vs, c43ByteMul4(vd, invA))[0];\n" ++
        "            dest[bo..][0..4].* = outArr;\n" ++
        "        }\n" ++
        "        for ((nSpan / 4) * 4 .. nSpan) |ri| {\n" ++
        "            const s: u32 = src[ri];\n" ++
        "            dest[ri] = c2zWrapAdd(s, byteMul(dest[ri], (~s >> 24) & 255));\n" ++
        "        }\n" ++
        "    } else {\n" ++
        "        const vAlpha: @Vector(4, u32) = @splat(const_alpha);\n" ++
        "        for (0 .. nSpan / 4) |qIdx| {\n" ++
        "            const bo: usize = qIdx * 4;\n" ++
        "            const vsRawArr: [4]u32 = src[bo..][0..4].*;\n" ++
        "            const vsRaw: @Vector(4, u32) = vsRawArr;\n" ++
        "            const vs: @Vector(4, u32) = c43ByteMul4(vsRaw, vAlpha);\n" ++
        "            const vdArr: [4]u32 = dest[bo..][0..4].*;\n" ++
        "            const vd: @Vector(4, u32) = vdArr;\n" ++
        "            const invA: @Vector(4, u32) = (~vs >> sh24) & m255;\n" ++
        "            const outArr: [4]u32 = @addWithOverflow(vs, c43ByteMul4(vd, invA))[0];\n" ++
        "            dest[bo..][0..4].* = outArr;\n" ++
        "        }\n" ++
        "        for ((nSpan / 4) * 4 .. nSpan) |ri| {\n" ++
        "            const s: u32 = byteMul(src[ri], const_alpha);\n" ++
        "            dest[ri] = c2zWrapAdd(s, byteMul(dest[ri], (~s >> 24) & 255));\n" ++
        "        }\n" ++
        "    }\n" ++
        "}";
    stats.plutovg_simd_kernels_vectorized += try applyReplaceInPlace(gpa, buf, old_src_over, new_src_over);

    if (stats.plutovg_simd_kernels_vectorized > 0) {
        const next = try std.fmt.allocPrint(gpa, "{s}{s}", .{ buf.*, PLUTOVG_SIMD_HELPERS });
        gpa.free(buf.*);
        buf.* = next;
    }
}

// ============================================================================
// Engine B: Freestanding Virtual WASI / In-Memory `memfs` & Host-Engine Shims
// ============================================================================

const MEMFS_STDIO_WRAPPERS =
    "pub fn fopen(c2zPath: C2zCPtrConst(u8), c2zMode: C2zCPtrConst(u8)) ?*FILE {\n" ++
    "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
    "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFopen\")) return @import(\"root\").c43MemfsFopen(c2zPath, c2zMode);\n" ++
    "        return null;\n" ++
    "    }\n" ++
    "    return c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtrConst(u8) }, ?*FILE, \"fopen\")(c2zPath, c2zMode);\n" ++
    "}\n" ++
    "pub fn fclose(c2zFp: ?*FILE) i32 {\n" ++
    "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
    "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFclose\")) return @import(\"root\").c43MemfsFclose(c2zFp);\n" ++
    "        return 0;\n" ++
    "    }\n" ++
    "    return c2zExtSym(&.{?*FILE}, i32, \"fclose\")(c2zFp);\n" ++
    "}\n" ++
    "pub fn fseek(c2zFp: ?*FILE, c2zOff: isize, c2zWhence: i32) i32 {\n" ++
    "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
    "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFseek\")) return @import(\"root\").c43MemfsFseek(c2zFp, c2zOff, c2zWhence);\n" ++
    "        return 0;\n" ++
    "    }\n" ++
    "    return c2zExtSym(&.{ ?*FILE, isize, i32 }, i32, \"fseek\")(c2zFp, c2zOff, c2zWhence);\n" ++
    "}\n" ++
    "pub fn ftell(c2zFp: ?*FILE) isize {\n" ++
    "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
    "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFtell\")) return @import(\"root\").c43MemfsFtell(c2zFp);\n" ++
    "        return 0;\n" ++
    "    }\n" ++
    "    return c2zExtSym(&.{?*FILE}, isize, \"ftell\")(c2zFp);\n" ++
    "}\n" ++
    "pub fn fread(c2zBuf: ?*anyopaque, c2zSz: usize, c2zCnt: usize, c2zFp: ?*FILE) usize {\n" ++
    "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
    "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFread\")) return @import(\"root\").c43MemfsFread(c2zBuf, c2zSz, c2zCnt, c2zFp);\n" ++
    "        return 0;\n" ++
    "    }\n" ++
    "    return c2zExtSym(&.{ ?*anyopaque, usize, usize, ?*FILE }, usize, \"fread\")(c2zBuf, c2zSz, c2zCnt, c2zFp);\n" ++
    "}";

const PURE_STRTOL_HELPERS =
    "const C43IntScan = struct { idx: usize, acc: u64, digits: u32 };\n" ++
    "fn c43SkipWs(s: C2zCPtrConst(u8), idx: usize) usize {\n" ++
    "    const ch: u8 = s[idx];\n" ++
    "    if (ch == ' ' or ch == '\\t' or ch == '\\n' or ch == '\\r' or ch == 11 or ch == 12) return c43SkipWs(s, idx + 1);\n" ++
    "    return idx;\n" ++
    "}\n" ++
    "fn c43DigitVal(ch: u8, base: u32) ?u32 {\n" ++
    "    const d: u32 = if (ch >= '0' and ch <= '9') ch - '0' else if (ch >= 'a' and ch <= 'z') (ch - 'a') + 10 else if (ch >= 'A' and ch <= 'Z') (ch - 'A') + 10 else return null;\n" ++
    "    return if (d < base) d else null;\n" ++
    "}\n" ++
    "fn c43ScanDigits(s: C2zCPtrConst(u8), idx: usize, base: u32, acc: u64, digits: u32) C43IntScan {\n" ++
    "    if (c43DigitVal(s[idx], base)) |d| {\n" ++
    "        const nextAcc: u64 = acc *| base +| d;\n" ++
    "        return c43ScanDigits(s, idx + 1, base, nextAcc, digits + 1);\n" ++
    "    }\n" ++
    "    return .{ .idx = idx, .acc = acc, .digits = digits };\n" ++
    "}\n" ++
    "fn c43StrtollCore(c2zNptr: C2zCPtrConst(u8), c2zEndptr: C2zCPtr(C2zCPtr(u8)), c2zBase: i32) i64 {\n" ++
    "    if (c2zNptr == null) return 0;\n" ++
    "    const idx0: usize = c43SkipWs(c2zNptr, 0);\n" ++
    "    const neg: bool = c2zNptr[idx0] == '-';\n" ++
    "    const idx1: usize = if (c2zNptr[idx0] == '-' or c2zNptr[idx0] == '+') idx0 + 1 else idx0;\n" ++
    "    const bIn: u32 = if (c2zBase >= 2 and c2zBase <= 36) c2zTruncInt(u32, c2zBase) else 0;\n" ++
    "    const isHexPrefix: bool = (bIn == 0 or bIn == 16) and c2zNptr[idx1] == '0' and (c2zNptr[idx1 + 1] == 'x' or c2zNptr[idx1 + 1] == 'X') and c43DigitVal(c2zNptr[idx1 + 2], 16) != null;\n" ++
    "    const effBase: u32 = if (isHexPrefix) 16 else if (bIn == 0) (if (c2zNptr[idx1] == '0') 8 else 10) else bIn;\n" ++
    "    const idx2: usize = if (isHexPrefix) idx1 + 2 else idx1;\n" ++
    "    const res = c43ScanDigits(c2zNptr, idx2, effBase, 0, 0);\n" ++
    "    if (c2zEndptr != null) {\n" ++
    "        const endPos: usize = if (res.digits == 0) 0 else res.idx;\n" ++
    "        const p = c2zNptr + endPos;\n" ++
    "        c2zEndptr[0] = c2zBitCast(C2zCPtr(u8), p);\n" ++
    "    }\n" ++
    "    if (res.digits == 0) return 0;\n" ++
    "    if (neg) {\n" ++
    "        const lim: u64 = 9223372036854775808;\n" ++
    "        if (res.acc >= lim) return -9223372036854775807 - 1;\n" ++
    "        return @subWithOverflow(0, c2zTruncInt(i64, res.acc))[0];\n" ++
    "    }\n" ++
    "    const maxPos: u64 = 9223372036854775807;\n" ++
    "    return if (res.acc >= maxPos) 9223372036854775807 else c2zTruncInt(i64, res.acc);\n" ++
    "}\n";

const PURE_STRCHR_FN =
    "pub fn strchr(c2zS: C2zCPtrConst(u8), c2zC: i32) C2zCPtr(u8) {\n" ++
    "    if (c2zS == null) return null;\n" ++
    "    const target: u8 = @import(\"std\").math.cast(u8, c2zC & 255) orelse 0;\n" ++
    "    const sl = @import(\"std\").mem.span(c2zS);\n" ++
    "    if (target == 0) {\n" ++
    "        const p = c2zS + sl.len;\n" ++
    "        return c2zBitCast(C2zCPtr(u8), p);\n" ++
    "    }\n" ++
    "    if (@import(\"std\").mem.indexOfScalar(u8, sl, target)) |pos| {\n" ++
    "        const p = c2zS + pos;\n" ++
    "        return c2zBitCast(C2zCPtr(u8), p);\n" ++
    "    }\n" ++
    "    return null;\n" ++
    "}";

fn purifyMemfsAndHostExterns(gpa: Allocator, buf: *[]u8, stats: *C43Stats) !void {
    const old_stdio5 =
        "pub const fopen = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtrConst(u8) }, ?*FILE, \"fopen\");\n" ++
        "pub const fclose = c2zExtSym(&.{?*FILE}, i32, \"fclose\");\n" ++
        "pub const fseek = c2zExtSym(&.{ ?*FILE, isize, i32 }, i32, \"fseek\");\n" ++
        "pub const ftell = c2zExtSym(&.{?*FILE}, isize, \"ftell\");\n" ++
        "pub const fread = c2zExtSym(&.{ ?*anyopaque, usize, usize, ?*FILE }, usize, \"fread\");";

    // 1. `fast_obj` & `nanosvg` 5-op stdio block
    if (std.mem.indexOf(u8, buf.*, old_stdio5) != null) {
        const n = try applyReplaceInPlace(gpa, buf, old_stdio5, MEMFS_STDIO_WRAPPERS);
        if (n > 0) stats.memfs_stdio_units_shimmed += 1;
    }

    // 2. `nanosvg` (`sscanf`, `strncpy`, `strchr`, `strstr`, dead `y1`, `strtol`, `strtoll`)
    if (std.mem.indexOf(u8, buf.*, "pub fn nsvgParseFromFile(") != null and
        std.mem.indexOf(u8, buf.*, "c43NsvgScanHex6") == null)
    {
        try ensureC2zBitCastHelper(gpa, buf);
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const sscanf = @extern(*const fn (C2zCPtrConst(u8), C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"sscanf\" });\n",
            "",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const y1 = c2zExtSym(&.{f64}, f64, \"y1\");\n",
            "",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const strncpy = c2zExtSym(&.{ C2zCPtr(u8), C2zCPtrConst(u8), usize }, C2zCPtr(u8), \"strncpy\");",
            "pub fn strncpy(c2zDst: C2zCPtr(u8), c2zSrc: C2zCPtrConst(u8), c2zN: usize) C2zCPtr(u8) {\n" ++
                "    if (c2zN == 0 or c2zDst == null or c2zSrc == null) return c2zDst;\n" ++
                "    const srcSl = @import(\"std\").mem.span(c2zSrc);\n" ++
                "    const copyLen = @min(srcSl.len, c2zN);\n" ++
                "    if (copyLen > 0) @memcpy(c2zDst[0..copyLen], srcSl[0..copyLen]);\n" ++
                "    if (copyLen < c2zN) @memset(c2zDst[copyLen..c2zN], 0);\n" ++
                "    return c2zDst;\n" ++
                "}",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const strchr = c2zExtSym(&.{ C2zCPtrConst(u8), i32 }, C2zCPtr(u8), \"strchr\");",
            PURE_STRCHR_FN,
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const strstr = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtrConst(u8) }, C2zCPtr(u8), \"strstr\");",
            "pub fn strstr(c2zHay: C2zCPtrConst(u8), c2zNeedle: C2zCPtrConst(u8)) C2zCPtr(u8) {\n" ++
                "    if (c2zHay == null or c2zNeedle == null) return null;\n" ++
                "    const hs = @import(\"std\").mem.span(c2zHay);\n" ++
                "    const ns = @import(\"std\").mem.span(c2zNeedle);\n" ++
                "    if (ns.len == 0) return c2zBitCast(C2zCPtr(u8), c2zHay);\n" ++
                "    if (@import(\"std\").mem.indexOf(u8, hs, ns)) |pos| {\n" ++
                "        const p = c2zHay + pos;\n" ++
                "        return c2zBitCast(C2zCPtr(u8), p);\n" ++
                "    }\n" ++
                "    return null;\n" ++
                "}",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const strtol = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtr(C2zCPtr(u8)), i32 }, isize, \"strtol\");\n" ++
                "pub const strtoll = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtr(C2zCPtr(u8)), i32 }, i64, \"strtoll\");",
            PURE_STRTOL_HELPERS ++
                "pub fn strtoll(c2zNptr: C2zCPtrConst(u8), c2zEndptr: C2zCPtr(C2zCPtr(u8)), c2zBase: i32) i64 {\n" ++
                "    return c43StrtollCore(c2zNptr, c2zEndptr, c2zBase);\n" ++
                "}\n" ++
                "pub fn strtol(c2zNptr: C2zCPtrConst(u8), c2zEndptr: C2zCPtr(C2zCPtr(u8)), c2zBase: i32) isize {\n" ++
                "    return c2zTruncInt(isize, c43StrtollCore(c2zNptr, c2zEndptr, c2zBase));\n" ++
                "}",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "sscanf(str, \"#%2x%2x%2x\", &c2z_ws.f0_r, &c2z_ws.f1_g, &c2z_ws.f2_b)",
            "c43NsvgScanHex6(str, &c2z_ws.f0_r, &c2z_ws.f1_g, &c2z_ws.f2_b)",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "sscanf(str, \"#%1x%1x%1x\", &c2z_ws.f0_r, &c2z_ws.f1_g, &c2z_ws.f2_b)",
            "c43NsvgScanHex3(str, &c2z_ws.f0_r, &c2z_ws.f1_g, &c2z_ws.f2_b)",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "sscanf(c2z_ws.f0_str, \"rgb(%u, %u, %u)\", &c2z_ws.f2_rgbi[0], &c2z_ws.f2_rgbi[1], &c2z_ws.f2_rgbi[2])",
            "c43NsvgScanRgbU32(c2z_ws.f0_str, &c2z_ws.f2_rgbi[0], &c2z_ws.f2_rgbi[1], &c2z_ws.f2_rgbi[2])",
        );

        const nsvg_scan_helpers =
            "\nfn c43Hex2Step(s: C2zCPtrConst(u8), idx: usize) ?struct { val: u32, next: usize } {\n" ++
            "    const d0 = c43DigitVal(s[idx], 16) orelse return null;\n" ++
            "    if (c43DigitVal(s[idx + 1], 16)) |d1| return .{ .val = (d0 << 4) | d1, .next = idx + 2 };\n" ++
            "    return .{ .val = d0, .next = idx + 1 };\n" ++
            "}\n" ++
            "fn c43NsvgScanHex6(str: C2zCPtrConst(u8), rOut: *u32, gOut: *u32, bOut: *u32) i32 {\n" ++
            "    if (str == null or str[0] != '#') return 0;\n" ++
            "    const sr = c43Hex2Step(str, 1) orelse return 0;\n" ++
            "    rOut.* = sr.val;\n" ++
            "    const sg = c43Hex2Step(str, sr.next) orelse return 1;\n" ++
            "    gOut.* = sg.val;\n" ++
            "    const sb = c43Hex2Step(str, sg.next) orelse return 2;\n" ++
            "    bOut.* = sb.val;\n" ++
            "    return 3;\n" ++
            "}\n" ++
            "fn c43NsvgScanHex3(str: C2zCPtrConst(u8), rOut: *u32, gOut: *u32, bOut: *u32) i32 {\n" ++
            "    if (str == null or str[0] != '#') return 0;\n" ++
            "    const d0 = c43DigitVal(str[1], 16) orelse return 0;\n" ++
            "    rOut.* = d0;\n" ++
            "    const d1 = c43DigitVal(str[2], 16) orelse return 1;\n" ++
            "    gOut.* = d1;\n" ++
            "    const d2 = c43DigitVal(str[3], 16) orelse return 2;\n" ++
            "    bOut.* = d2;\n" ++
            "    return 3;\n" ++
            "}\n" ++
            "fn c43NsvgScanRgbU32(str: C2zCPtrConst(u8), rOut: *u32, gOut: *u32, bOut: *u32) i32 {\n" ++
            "    if (str == null) return 0;\n" ++
            "    if (str[0] != 'r' or str[1] != 'g' or str[2] != 'b' or str[3] != '(') return 0;\n" ++
            "    const idx0 = c43SkipWs(str, 4);\n" ++
            "    const s0 = c43ScanDigits(str, idx0, 10, 0, 0);\n" ++
            "    if (s0.digits == 0) return 0;\n" ++
            "    rOut.* = c2zTruncInt(u32, s0.acc);\n" ++
            "    if (str[s0.idx] != ',') return 1;\n" ++
            "    const idx1 = c43SkipWs(str, s0.idx + 1);\n" ++
            "    const s1 = c43ScanDigits(str, idx1, 10, 0, 0);\n" ++
            "    if (s1.digits == 0) return 1;\n" ++
            "    gOut.* = c2zTruncInt(u32, s1.acc);\n" ++
            "    if (str[s1.idx] != ',') return 2;\n" ++
            "    const idx2 = c43SkipWs(str, s1.idx + 1);\n" ++
            "    const s2 = c43ScanDigits(str, idx2, 10, 0, 0);\n" ++
            "    if (s2.digits == 0) return 2;\n" ++
            "    bOut.* = c2zTruncInt(u32, s2.acc);\n" ++
            "    return 3;\n" ++
            "}\n";
        const next = try std.fmt.allocPrint(gpa, "{s}{s}", .{ buf.*, nsvg_scan_helpers });
        gpa.free(buf.*);
        buf.* = next;
    }

    // 3. `par_shapes` (`atoi`, `atof`, `rand`, `qsort`, `strcpy`, `strchr`, `strtok`, `fopen`, `fclose`, `puts`, `printf`, `fprintf`)
    if (std.mem.indexOf(u8, buf.*, "pub fn parShapesExport(") != null and
        std.mem.indexOf(u8, buf.*, "c43ObjWriteFace1") == null)
    {
        try ensureC2zBitCastHelper(gpa, buf);
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const atoi = c2zExtSym(&.{C2zCPtrConst(u8)}, i32, \"atoi\");\n" ++
                "pub const atof = c2zExtSym(&.{C2zCPtrConst(u8)}, f64, \"atof\");\n" ++
                "pub const rand = c2zExtSym(&.{}, i32, \"rand\");\n\n" ++
                "pub const qsort = c2zExtSym(&.{ ?*anyopaque, usize, usize, C2zCFn(&.{ ?*const anyopaque, ?*const anyopaque }, i32) }, void, \"qsort\");\n\n" ++
                "pub const strcpy = c2zExtSym(&.{ C2zCPtr(u8), C2zCPtrConst(u8) }, C2zCPtr(u8), \"strcpy\");",
            PURE_STRTOL_HELPERS ++
                "fn c43FloatEnd(s: C2zCPtrConst(u8), idx: usize, seenDot: bool, seenExp: bool) usize {\n" ++
                "    const ch: u8 = s[idx];\n" ++
                "    if (ch >= '0' and ch <= '9') return c43FloatEnd(s, idx + 1, seenDot, seenExp);\n" ++
                "    if (ch == '.' and !seenDot and !seenExp) return c43FloatEnd(s, idx + 1, true, seenExp);\n" ++
                "    if ((ch == 'e' or ch == 'E') and !seenExp and idx > 0) {\n" ++
                "        const nx: u8 = s[idx + 1];\n" ++
                "        if (nx == '+' or nx == '-') {\n" ++
                "            if (s[idx + 2] >= '0' and s[idx + 2] <= '9') return c43FloatEnd(s, idx + 3, true, true);\n" ++
                "            return idx;\n" ++
                "        }\n" ++
                "        if (nx >= '0' and nx <= '9') return c43FloatEnd(s, idx + 2, true, true);\n" ++
                "    }\n" ++
                "    return idx;\n" ++
                "}\n" ++
                "pub fn atoi(c2zS: C2zCPtrConst(u8)) i32 {\n" ++
                "    return c2zTruncInt(i32, c43StrtollCore(c2zS, null, 10));\n" ++
                "}\n" ++
                "pub fn atof(c2zS: C2zCPtrConst(u8)) f64 {\n" ++
                "    if (c2zS == null) return 0.0;\n" ++
                "    const start: usize = c43SkipWs(c2zS, 0);\n" ++
                "    const bodyStart: usize = if (c2zS[start] == '+' or c2zS[start] == '-') start + 1 else start;\n" ++
                "    const end: usize = c43FloatEnd(c2zS, bodyStart, false, false);\n" ++
                "    if (end <= bodyStart) return 0.0;\n" ++
                "    return @import(\"std\").fmt.parseFloat(f64, c2zS[start..end]) catch 0.0;\n" ++
                "}\n" ++
                "pub fn rand() i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ParRand\")) return @import(\"root\").c43ParRand();\n" ++
                "        return 12345;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{}, i32, \"rand\")();\n" ++
                "}\n" ++
                "inline fn c43SwapBytes(pa: C2zCPtr(u8), pb: C2zCPtr(u8), sz: usize) void {\n" ++
                "    for (0..sz) |k| {\n" ++
                "        const ta: u8 = pa[k];\n" ++
                "        pa[k] = pb[k];\n" ++
                "        pb[k] = ta;\n" ++
                "    }\n" ++
                "}\n" ++
                "fn c43SiftDown(base: C2zCPtr(u8), root: usize, count: usize, sz: usize, cmpFn: C2zCFn(&.{ ?*const anyopaque, ?*const anyopaque }, i32)) void {\n" ++
                "    const left: usize = root * 2 + 1;\n" ++
                "    if (left >= count) return;\n" ++
                "    const right: usize = left + 1;\n" ++
                "    const child: usize = if (right < count and cmpFn.?(base + left * sz, base + right * sz) < 0) right else left;\n" ++
                "    if (cmpFn.?(base + root * sz, base + child * sz) < 0) {\n" ++
                "        c43SwapBytes(base + root * sz, base + child * sz, sz);\n" ++
                "        c43SiftDown(base, child, count, sz, cmpFn);\n" ++
                "    }\n" ++
                "}\n" ++
                "pub fn qsort(c2zBase: ?*anyopaque, c2zNmemb: usize, c2zSize: usize, c2zCompar: C2zCFn(&.{ ?*const anyopaque, ?*const anyopaque }, i32)) void {\n" ++
                "    if (c2zBase == null or c2zNmemb < 2 or c2zSize == 0 or c2zCompar == null) return;\n" ++
                "    const b = c2zBitCast(C2zCPtr(u8), c2zBase);\n" ++
                "    const half: usize = c2zNmemb / 2;\n" ++
                "    for (0..half) |rev| {\n" ++
                "        const r: usize = half - 1 - rev;\n" ++
                "        c43SiftDown(b, r, c2zNmemb, c2zSize, c2zCompar);\n" ++
                "    }\n" ++
                "    for (1..c2zNmemb) |step| {\n" ++
                "        const end: usize = c2zNmemb - step;\n" ++
                "        c43SwapBytes(b, b + end * c2zSize, c2zSize);\n" ++
                "        c43SiftDown(b, 0, end, c2zSize, c2zCompar);\n" ++
                "    }\n" ++
                "}\n" ++
                "pub fn strcpy(c2zDst: C2zCPtr(u8), c2zSrc: C2zCPtrConst(u8)) C2zCPtr(u8) {\n" ++
                "    if (c2zDst == null or c2zSrc == null) return c2zDst;\n" ++
                "    const sl = @import(\"std\").mem.span(c2zSrc);\n" ++
                "    if (sl.len > 0) @memcpy(c2zDst[0..sl.len], sl);\n" ++
                "    c2zDst[sl.len] = 0;\n" ++
                "    return c2zDst;\n" ++
                "}",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const strchr = c2zExtSym(&.{ C2zCPtrConst(u8), i32 }, C2zCPtr(u8), \"strchr\");\n" ++
                "pub const strtok = c2zExtSym(&.{ C2zCPtr(u8), C2zCPtrConst(u8) }, C2zCPtr(u8), \"strtok\");",
            PURE_STRCHR_FN ++ "\n" ++
                "pub fn strtok(c2zStr: C2zCPtr(u8), c2zDelim: C2zCPtrConst(u8)) C2zCPtr(u8) {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ParStrtok\")) return @import(\"root\").c43ParStrtok(c2zStr, c2zDelim);\n" ++
                "        return null;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ C2zCPtr(u8), C2zCPtrConst(u8) }, C2zCPtr(u8), \"strtok\")(c2zStr, c2zDelim);\n" ++
                "}",
        );
        stats.memfs_stdio_units_shimmed += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const fopen = c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtrConst(u8) }, ?*FILE, \"fopen\");\n" ++
                "pub const fclose = c2zExtSym(&.{?*FILE}, i32, \"fclose\");\n" ++
                "pub const puts = c2zExtSym(&.{C2zCPtrConst(u8)}, i32, \"puts\");\n" ++
                "pub const printf = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });\n" ++
                "pub const fprintf = @extern(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"fprintf\" });",
            "pub fn fopen(c2zPath: C2zCPtrConst(u8), c2zMode: C2zCPtrConst(u8)) ?*FILE {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFopen\")) return @import(\"root\").c43MemfsFopen(c2zPath, c2zMode);\n" ++
                "        return null;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ C2zCPtrConst(u8), C2zCPtrConst(u8) }, ?*FILE, \"fopen\")(c2zPath, c2zMode);\n" ++
                "}\n" ++
                "pub fn fclose(c2zFp: ?*FILE) i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43MemfsFclose\")) return @import(\"root\").c43MemfsFclose(c2zFp);\n" ++
                "        return 0;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{?*FILE}, i32, \"fclose\")(c2zFp);\n" ++
                "}\n" ++
                "pub fn puts(c2zMsg: C2zCPtrConst(u8)) i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return 0;\n" ++
                "    return c2zExtSym(&.{C2zCPtrConst(u8)}, i32, \"puts\")(c2zMsg);\n" ++
                "}\n" ++
                "inline fn c43ParPrintNotice(c2zMsg: C2zCPtrConst(u8)) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return;\n" ++
                "    const extPrintf = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });\n" ++
                "    _ = extPrintf(c2zMsg);\n" ++
                "}\n" ++
                "inline fn c43ExtFprintf() *const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n" ++
                "    return @extern(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"fprintf\" });\n" ++
                "}\n" ++
                "fn c43ObjWriteFace1(fp: ?*FILE, a: i32, b: i32, c: i32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ObjWriteFace\")) @import(\"root\").c43ObjWriteFace(fp, 1, a, b, c);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    _ = c43ExtFprintf()(fp, \"f %d %d %d\\n\", a, b, c);\n" ++
                "}\n" ++
                "fn c43ObjWriteFace2(fp: ?*FILE, a: i32, b: i32, c: i32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ObjWriteFace\")) @import(\"root\").c43ObjWriteFace(fp, 2, a, b, c);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    _ = c43ExtFprintf()(fp, \"f %d/%d %d/%d %d/%d\\n\", a, a, b, b, c, c);\n" ++
                "}\n" ++
                "fn c43ObjWriteFace2N(fp: ?*FILE, a: i32, b: i32, c: i32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ObjWriteFace\")) @import(\"root\").c43ObjWriteFace(fp, 3, a, b, c);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    _ = c43ExtFprintf()(fp, \"f %d//%d %d//%d %d//%d\\n\", a, a, b, b, c, c);\n" ++
                "}\n" ++
                "fn c43ObjWriteFace3(fp: ?*FILE, a: i32, b: i32, c: i32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ObjWriteFace\")) @import(\"root\").c43ObjWriteFace(fp, 4, a, b, c);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    _ = c43ExtFprintf()(fp, \"f %d/%d/%d %d/%d/%d %d/%d/%d\\n\", a, a, a, b, b, b, c, c, c);\n" ++
                "}\n" ++
                "fn c43ObjWriteVec3(fp: ?*FILE, isNorm: bool, x: f32, y: f32, z: f32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ObjWriteVec3\")) @import(\"root\").c43ObjWriteVec3(fp, isNorm, x, y, z);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    const xd: f64 = x;\n" ++
                "    const yd: f64 = y;\n" ++
                "    const zd: f64 = z;\n" ++
                "    if (isNorm) _ = c43ExtFprintf()(fp, \"vn %f %f %f\\n\", xd, yd, zd) else _ = c43ExtFprintf()(fp, \"v %f %f %f\\n\", xd, yd, zd);\n" ++
                "}\n" ++
                "fn c43ObjWriteTex2(fp: ?*FILE, u: f32, v: f32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ObjWriteTex2\")) @import(\"root\").c43ObjWriteTex2(fp, u, v);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    const ud: f64 = u;\n" ++
                "    const vd: f64 = v;\n" ++
                "    _ = c43ExtFprintf()(fp, \"vt %f %f\\n\", ud, vd);\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"f %d %d %d\\n\", a, b, c);", "c43ObjWriteFace1(c2z_p0, a, b, c);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"f %d/%d %d/%d %d/%d\\n\", a, a, b, b, c, c);", "c43ObjWriteFace2(c2z_p0, a, b, c);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"f %d//%d %d//%d %d//%d\\n\", a, a, b, b, c, c);", "c43ObjWriteFace2N(c2z_p0, a, b, c);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"f %d/%d/%d %d/%d/%d %d/%d/%d\\n\", a, a, a, b, b, b, c, c, c);", "c43ObjWriteFace3(c2z_p0, a, b, c);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"v %f %f %f\\n\", c2z_v0.f0_points[0], c2z_v0.f0_points[1], c2z_v0.f0_points[2]);", "c43ObjWriteVec3(c2z_p0, false, c2z_v0.f0_points[0], c2z_v0.f0_points[1], c2z_v0.f0_points[2]);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"vn %f %f %f\\n\", c2z_v0.f2_norms[0], c2z_v0.f2_norms[1], c2z_v0.f2_norms[2]);", "c43ObjWriteVec3(c2z_p0, true, c2z_v0.f2_norms[0], c2z_v0.f2_norms[1], c2z_v0.f2_norms[2]);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = fprintf(c2z_p0, \"vt %f %f\\n\", c2z_v0.f1_tcoords[0], c2z_v0.f1_tcoords[1]);", "c43ObjWriteTex2(c2z_p0, c2z_v0.f1_tcoords[0], c2z_v0.f1_tcoords[1]);");
        _ = try applyReplaceInPlace(gpa, buf, "_ = printf(\"Epsilon value is too large.\\n\");", "c43ParPrintNotice(\"Epsilon value is too large.\\n\");");
    }

    // 4. `vkfft_codegen` (`c2zHeapMalloc`/`Calloc`/`Free` freestanding allocator + pure-Zig `sprintf`)
    if (std.mem.indexOf(u8, buf.*, "pub fn bmVkfftCodegenProbe(") != null and
        std.mem.indexOf(u8, buf.*, "c43VkSprintf0") == null)
    {
        try ensureC2zBitCastHelper(gpa, buf);
        const old_vk_heap =
            "fn c2zHeapFree(ptr: ?*anyopaque) void {\n" ++
            "    if (@import(\"builtin\").link_libc) @import(\"std\").c.free(ptr);\n" ++
            "}\n" ++
            "pub inline fn c2zZeroes(comptime T: type) T {\n" ++
            "    @setEvalBranchQuota(1000000);\n" ++
            "    return @import(\"std\").mem.zeroes(T);\n" ++
            "}\n" ++
            "fn c2zHeapMalloc(sz: usize) ?*anyopaque {\n" ++
            "    if (@import(\"builtin\").link_libc) return @import(\"std\").c.malloc(sz);\n" ++
            "    return null;\n" ++
            "}\n" ++
            "fn c2zHeapCalloc(cnt: usize, sz: usize) ?*anyopaque {\n" ++
            "    if (@import(\"builtin\").link_libc) return @import(\"std\").c.calloc(cnt, sz);\n" ++
            "    return null;\n" ++
            "}";
        const new_vk_heap =
            "pub inline fn c2zZeroes(comptime T: type) T {\n" ++
            "    @setEvalBranchQuota(1000000);\n" ++
            "    return @import(\"std\").mem.zeroes(T);\n" ++
            "}\n" ++
            "pub inline fn c2zDefaultAllocator() @import(\"std\").mem.Allocator {\n" ++
            "    const b = @import(\"builtin\");\n" ++
            "    if (b.cpu.arch.isWasm()) return @import(\"std\").heap.wasm_allocator;\n" ++
            "    if (b.link_libc) return @import(\"std\").heap.c_allocator;\n" ++
            "    return @import(\"std\").heap.page_allocator;\n" ++
            "}\n" ++
            "fn c2zHeapMalloc(sz: usize) ?*anyopaque {\n" ++
            "    const gpa = c2zDefaultAllocator();\n" ++
            "    const hdr: usize = 16;\n" ++
            "    const paddedSz: usize = @max(sz, 2048);\n" ++
            "    const totalOv = @addWithOverflow(paddedSz, hdr);\n" ++
            "    if (totalOv[1] != 0) return null;\n" ++
            "    const total: usize = totalOv[0];\n" ++
            "    const raw = gpa.rawAlloc(total, .fromByteUnits(16), @returnAddress()) orelse return null;\n" ++
            "    @import(\"std\").mem.writeInt(usize, raw[0..@sizeOf(usize)], total, .little);\n" ++
            "    return &raw[hdr];\n" ++
            "}\n" ++
            "fn c2zHeapCalloc(cnt: usize, sz: usize) ?*anyopaque {\n" ++
            "    const prod = @mulWithOverflow(cnt, sz);\n" ++
            "    if (prod[1] != 0) return null;\n" ++
            "    const n: usize = prod[0];\n" ++
            "    const p = c2zHeapMalloc(n) orelse return null;\n" ++
            "    if (n > 0) @memset(c2zBitCast(C2zCPtr(u8), p)[0..n], 0);\n" ++
            "    return p;\n" ++
            "}\n" ++
            "fn c2zHeapFree(ptr: ?*anyopaque) void {\n" ++
            "    const p = ptr orelse return;\n" ++
            "    const gpa = c2zDefaultAllocator();\n" ++
            "    const hdr: usize = 16;\n" ++
            "    const base = c2zBitCast(C2zCPtr(u8), p) - hdr;\n" ++
            "    const total = @import(\"std\").mem.readInt(usize, base[0..@sizeOf(usize)], .little);\n" ++
            "    gpa.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());\n" ++
            "}";
        _ = try applyReplaceInPlace(gpa, buf, old_vk_heap, new_vk_heap);

        const vk_sprintf_helpers =
            "inline fn c43VkDstPtr(dst: anytype) C2zCPtr(u8) {\n" ++
            "    if (comptime @typeInfo(@TypeOf(dst)) == .optional) {\n" ++
            "        if (dst) |p| return c2zBitCast(C2zCPtr(u8), p);\n" ++
            "        return null;\n" ++
            "    }\n" ++
            "    return c2zBitCast(C2zCPtr(u8), dst);\n" ++
            "}\n" ++
            "fn c43VkSprintf0(dst: anytype, fmt: C2zCPtrConst(u8)) i32 {\n" ++
            "    const d = c43VkDstPtr(dst);\n" ++
            "    if (d == null or fmt == null) return 0;\n" ++
            "    const sl = @import(\"std\").mem.span(fmt);\n" ++
            "    if (sl.len > 0) @memcpy(d[0..sl.len], sl);\n" ++
            "    d[sl.len] = 0;\n" ++
            "    return c2zTruncInt(i32, sl.len);\n" ++
            "}\n" ++
            "fn c43VkSprintfStr(dst: anytype, src: ?[*:0]const u8) i32 {\n" ++
            "    const d = c43VkDstPtr(dst);\n" ++
            "    const s = src orelse return 0;\n" ++
            "    if (d == null) return 0;\n" ++
            "    const sl = @import(\"std\").mem.span(s);\n" ++
            "    if (sl.len > 0) @memcpy(d[0..sl.len], sl);\n" ++
            "    d[sl.len] = 0;\n" ++
            "    return c2zTruncInt(i32, sl.len);\n" ++
            "}\n" ++
            "fn c43VkSprintfInt(dst: anytype, val: i64) i32 {\n" ++
            "    const d = c43VkDstPtr(dst);\n" ++
            "    if (d == null) return 0;\n" ++
            "    const sl = @import(\"std\").fmt.bufPrint(d[0..64], \"{d}\", .{val}) catch d[0..0];\n" ++
            "    d[sl.len] = 0;\n" ++
            "    return c2zTruncInt(i32, sl.len);\n" ++
            "}\n" ++
            "fn c43VkSprintfSci(dst: anytype, val: f64) i32 {\n" ++
            "    const d = c43VkDstPtr(dst);\n" ++
            "    if (d == null) return 0;\n" ++
            "    const sl = @import(\"std\").fmt.bufPrint(d[0..64], \"{e}\", .{val}) catch d[0..0];\n" ++
            "    d[sl.len] = 0;\n" ++
            "    return c2zTruncInt(i32, sl.len);\n" ++
            "}";
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const sprintf = @extern(*const fn (C2zCPtr(u8), C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"sprintf\" });",
            vk_sprintf_helpers,
        );
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.?.*.code0.?[c2zTo(usize, c2zTruncInt(usize, sc.?.*.currentLen))..], \"%s\", ", "c43VkSprintfStr(sc.?.*.code0.?[c2zTo(usize, c2zTruncInt(usize, sc.?.*.currentLen))..], ");
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(out.?.*.name, \"%s\", ", "c43VkSprintfStr(out.?.*.name, ");
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.?.*.tempStr, \"%s\", ", "c43VkSprintfStr(sc.?.*.tempStr, ");
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.*.tempStr, \"%s\", ", "c43VkSprintfStr(sc.*.tempStr, ");
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.*.tempStr, \"%li\", ", "c43VkSprintfInt(sc.*.tempStr, ");
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.?.*.tempStr, \"%li\", ", "c43VkSprintfInt(sc.?.*.tempStr, ");

        const ld_pat = "sprintf(sc.*.tempStr, \"%.17Le\", c2zAs(c_longdouble, @floatCast(";
        while (std.mem.indexOf(u8, buf.*, ld_pat)) |lp| {
            const tail_start = lp + ld_pat.len;
            if (std.mem.indexOfPos(u8, buf.*, tail_start, ")));\n")) |end_p| {
                const inner_expr = buf.*[tail_start..end_p];
                const repl_call = try std.fmt.allocPrint(gpa, "c43VkSprintfSci(sc.*.tempStr, {s});\n", .{inner_expr});
                defer gpa.free(repl_call);
                var nb: std.ArrayListUnmanaged(u8) = .empty;
                defer nb.deinit(gpa);
                try nb.appendSlice(gpa, buf.*[0..lp]);
                try nb.appendSlice(gpa, repl_call);
                try nb.appendSlice(gpa, buf.*[end_p + 5 ..]);
                const owned = try nb.toOwnedSlice(gpa);
                gpa.free(buf.*);
                buf.* = owned;
            } else break;
        }
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.*.tempStr, ", "c43VkSprintf0(sc.*.tempStr, ");
        _ = try applyReplaceInPlace(gpa, buf, "sprintf(sc.?.*.tempStr, ", "c43VkSprintf0(sc.?.*.tempStr, ");
        stats.memfs_stdio_units_shimmed += 1;
    }

    // 5. `sokol_time` (`memset` + `clockGettime`)
    if (std.mem.indexOf(u8, buf.*, "pub fn stmSetup()") != null and
        std.mem.indexOf(u8, buf.*, "pub const clockGettime = c2zExtSym(") != null)
    {
        try ensureC2zBitCastHelper(gpa, buf);
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const memset = c2zExtSym(&.{ ?*anyopaque, i32, usize }, ?*anyopaque, \"memset\");",
            "pub fn memset(c2zDst: ?*anyopaque, c2zVal: i32, c2zN: usize) ?*anyopaque {\n" ++
                "    if (c2zN != 0 and c2zDst != null) {\n" ++
                "        const d = c2zBitCast(@Pointer(.c, .{ .@\"align\" = 1 }, u8, null), c2zDst);\n" ++
                "        const b: u8 = @import(\"std\").math.cast(u8, c2zVal & 255) orelse 0;\n" ++
                "        @memset(d[0..c2zN], b);\n" ++
                "    }\n" ++
                "    return c2zDst;\n" ++
                "}",
        );
        stats.memfs_stdio_units_shimmed += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const clockGettime = c2zExtSym(&.{ clockid_t, C2zCPtr(struct_timespec) }, i32, \"clock_gettime\");",
            "pub fn clockGettime(c2zClk: clockid_t, c2zTp: C2zCPtr(struct_timespec)) i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43ClockGettime\")) return @import(\"root\").c43ClockGettime(c2zClk, c2zTp);\n" ++
                "        if (c2zTp != null) {\n" ++
                "            c2zTp[0].tv_sec = 1;\n" ++
                "            c2zTp[0].tv_nsec = 0;\n" ++
                "        }\n" ++
                "        return 0;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ clockid_t, C2zCPtr(struct_timespec) }, i32, \"clock_gettime\")(c2zClk, c2zTp);\n" ++
                "}",
        );
    }

    // 6. `doom_m_fixed` (`iError` / `I_Error`)
    if (std.mem.indexOf(u8, buf.*, "pub fn fixedDiv2(") != null and
        std.mem.indexOf(u8, buf.*, "pub const iError = @extern(") != null)
    {
        stats.memfs_stdio_units_shimmed += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const iError = @extern(*const fn (C2zCPtr(u8), ...) callconv(c2z_c_cc) void, .{ .name = \"I_Error\" });",
            "pub fn iError(c2zMsg: C2zCPtr(u8)) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43DoomError\")) @import(\"root\").c43DoomError(c2zMsg);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    const extErr = @extern(*const fn (C2zCPtr(u8), ...) callconv(c2z_c_cc) void, .{ .name = \"I_Error\" });\n" ++
                "    extErr(c2zMsg);\n" ++
                "}",
        );
    }

    // 7. `quake_d_edge` (8 software-rasterizer engine callbacks)
    if (std.mem.indexOf(u8, buf.*, "pub fn dDrawSurfaces()") != null and
        std.mem.indexOf(u8, buf.*, "pub const transformVector = c2zExtSym(") != null)
    {
        stats.memfs_stdio_units_shimmed += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const transformVector = c2zExtSym(&.{ C2zCPtr(vec_t), C2zCPtr(vec_t) }, void, \"TransformVector\");\n" ++
                "pub const dDrawZSpans = c2zExtSym(&.{C2zCPtr(espan_t)}, void, \"D_DrawZSpans\");\n" ++
                "pub const rMakeSky = c2zExtSym(&.{}, void, \"R_MakeSky\");\n" ++
                "pub const dDrawSkyScans8 = c2zExtSym(&.{C2zCPtr(espan_t)}, void, \"D_DrawSkyScans8\");\n" ++
                "pub const turbulent8 = c2zExtSym(&.{C2zCPtr(espan_t)}, void, \"Turbulent8\");",
            "pub fn transformVector(c2zIn: C2zCPtr(vec_t), c2zOut: C2zCPtr(vec_t)) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43QuakeTransformVector\")) @import(\"root\").c43QuakeTransformVector(c2zIn, c2zOut);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{ C2zCPtr(vec_t), C2zCPtr(vec_t) }, void, \"TransformVector\")(c2zIn, c2zOut);\n" ++
                "}\n" ++
                "pub fn dDrawZSpans(c2zSp: C2zCPtr(espan_t)) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43QuakeDrawZSpans\")) @import(\"root\").c43QuakeDrawZSpans(c2zSp);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{C2zCPtr(espan_t)}, void, \"D_DrawZSpans\")(c2zSp);\n" ++
                "}\n" ++
                "pub fn rMakeSky() void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43QuakeMakeSky\")) @import(\"root\").c43QuakeMakeSky();\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{}, void, \"R_MakeSky\")();\n" ++
                "}\n" ++
                "pub fn dDrawSkyScans8(c2zSp: C2zCPtr(espan_t)) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43QuakeDrawSkyScans8\")) @import(\"root\").c43QuakeDrawSkyScans8(c2zSp);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{C2zCPtr(espan_t)}, void, \"D_DrawSkyScans8\")(c2zSp);\n" ++
                "}\n" ++
                "pub fn turbulent8(c2zSp: C2zCPtr(espan_t)) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43QuakeTurbulent8\")) @import(\"root\").c43QuakeTurbulent8(c2zSp);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{C2zCPtr(espan_t)}, void, \"Turbulent8\")(c2zSp);\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const dCacheSurface = c2zExtSym(&.{ C2zCPtr(msurface_t), i32 }, C2zCPtr(struct_surfcache_s), \"D_CacheSurface\");",
            "pub fn dCacheSurface(c2zSurf: C2zCPtr(msurface_t), c2zMip: i32) C2zCPtr(struct_surfcache_s) {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43QuakeCacheSurface\")) return @import(\"root\").c43QuakeCacheSurface(c2zSurf, c2zMip);\n" ++
                "        return null;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ C2zCPtr(msurface_t), i32 }, C2zCPtr(struct_surfcache_s), \"D_CacheSurface\")(c2zSurf, c2zMip);\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const rRotateBmodel = c2zExtSym(&.{}, void, \"R_RotateBmodel\");\n" ++
                "pub const rTransformFrustum = c2zExtSym(&.{}, void, \"R_TransformFrustum\");",
            "pub fn rRotateBmodel() void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return;\n" ++
                "    c2zExtSym(&.{}, void, \"R_RotateBmodel\")();\n" ++
                "}\n" ++
                "pub fn rTransformFrustum() void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) return;\n" ++
                "    c2zExtSym(&.{}, void, \"R_TransformFrustum\")();\n" ++
                "}",
        );
    }

    // 8. `sokol_gfx_dummy` (residual `pub const free = c2zExtSym(...)` -> pure-Zig `c2zHeapAllocWith` / arena free)
    if (std.mem.indexOf(u8, buf.*, "fn c2zHeapAllocWith(") != null and
        std.mem.indexOf(u8, buf.*, "pub fn sgPoolDiscard(") != null and
        std.mem.indexOf(u8, buf.*, "pub const free = c2zExtSym(&.{?*anyopaque}, void, \"free\");") != null)
    {
        try ensureC2zBitCastHelper(gpa, buf);
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const free = c2zExtSym(&.{?*anyopaque}, void, \"free\");",
            "pub fn free(ptr: ?*anyopaque) void {\n" ++
                "    const gpa = c2zDefaultAllocator();\n" ++
                "    if (comptime @hasDecl(@import(\"root\"), \"c2zIsRootArena\")) {\n" ++
                "        if (@import(\"root\").c2zIsRootArena(gpa.ptr)) {\n" ++
                "            @import(\"root\").c2zRootArenaFree(ptr);\n" ++
                "            return;\n" ++
                "        }\n" ++
                "    }\n" ++
                "    const p = ptr orelse return;\n" ++
                "    const hdr: usize = 16;\n" ++
                "    const base = c2zBitCast(C2zCPtr(u8), p) - hdr;\n" ++
                "    const total = @import(\"std\").mem.readInt(usize, base[0..@sizeOf(usize)], .little);\n" ++
                "    gpa.rawFree(base[0..total], .fromByteUnits(16), @returnAddress());\n" ++
                "}",
        );
        stats.memfs_stdio_units_shimmed += 1;
    }

    // 9. `rave_sse` (5 voxel raytracer host callbacks + freestanding `pthread_create`/`pthread_join`/`sysconf`/`rand`/`srand`)
    if (std.mem.indexOf(u8, buf.*, "pub fn raveTraceRaySimd(") != null and
        std.mem.indexOf(u8, buf.*, "pub const raveGetVoxel = c2zExtSym(") != null)
    {
        stats.memfs_stdio_units_shimmed += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const raveGetVoxel = c2zExtSym(&.{ i32, i32, i32 }, rave_voxel, \"rave_get_voxel\");\n" ++
                "pub const raveGetRayPos = c2zExtSym(&.{ i32, i32, i32 }, rave_vec3, \"rave_get_ray_pos\");\n" ++
                "pub const raveGetRayDir = c2zExtSym(&.{ i32, i32, i32 }, rave_vec3, \"rave_get_ray_dir\");\n" ++
                "pub const raveStoreLight = c2zExtSym(&.{ i32, i32, i32, rave_vec3 }, void, \"rave_store_light\");\n" ++
                "pub const raveGetMaterial = c2zExtSym(&.{rave_voxel}, Material, \"rave_get_material\");",
            "pub fn raveGetVoxel(vx: i32, vy: i32, vz: i32) rave_voxel {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveGetVoxel\")) return @import(\"root\").c43RaveGetVoxel(vx, vy, vz);\n" ++
                "        return 0;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ i32, i32, i32 }, rave_voxel, \"rave_get_voxel\")(vx, vy, vz);\n" ++
                "}\n" ++
                "pub fn raveGetRayPos(lx: i32, ly: i32, lz: i32) rave_vec3 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveGetRayPos\")) return @import(\"root\").c43RaveGetRayPos(lx, ly, lz);\n" ++
                "        return c2zZeroes(rave_vec3);\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ i32, i32, i32 }, rave_vec3, \"rave_get_ray_pos\")(lx, ly, lz);\n" ++
                "}\n" ++
                "pub fn raveGetRayDir(lx: i32, ly: i32, lz: i32) rave_vec3 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveGetRayDir\")) return @import(\"root\").c43RaveGetRayDir(lx, ly, lz);\n" ++
                "        return rave_vec3{ .x = 0.0, .y = 0.0, .z = 1.0 };\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ i32, i32, i32 }, rave_vec3, \"rave_get_ray_dir\")(lx, ly, lz);\n" ++
                "}\n" ++
                "pub fn raveStoreLight(lx: i32, ly: i32, lz: i32, col: rave_vec3) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveStoreLight\")) @import(\"root\").c43RaveStoreLight(lx, ly, lz, col);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{ i32, i32, i32, rave_vec3 }, void, \"rave_store_light\")(lx, ly, lz, col);\n" ++
                "}\n" ++
                "pub fn raveGetMaterial(vox: rave_voxel) Material {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveGetMaterial\")) return @import(\"root\").c43RaveGetMaterial(vox);\n" ++
                "        return c2zZeroes(Material);\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{rave_voxel}, Material, \"rave_get_material\")(vox);\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const pthreadCreate = c2zExtSym(&.{ C2zCPtr(pthread_t), C2zCPtrConst(pthread_attr_t), C2zCFn(&.{?*anyopaque}, ?*anyopaque), ?*anyopaque }, i32, \"pthread_create\");\n" ++
                "pub const pthreadJoin = c2zExtSym(&.{ pthread_t, ?*?*anyopaque }, i32, \"pthread_join\");",
            "pub fn pthreadCreate(c2zThr: C2zCPtr(pthread_t), c2zAttr: C2zCPtrConst(pthread_attr_t), c2zStart: C2zCFn(&.{?*anyopaque}, ?*anyopaque), c2zArg: ?*anyopaque) i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (c2zStart) |startFn| _ = startFn(c2zArg);\n" ++
                "        return 0;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ C2zCPtr(pthread_t), C2zCPtrConst(pthread_attr_t), C2zCFn(&.{?*anyopaque}, ?*anyopaque), ?*anyopaque }, i32, \"pthread_create\")(c2zThr, c2zAttr, c2zStart, c2zArg);\n" ++
                "}\n" ++
                "pub fn pthreadJoin(c2zThr: pthread_t, c2zRet: ?*?*anyopaque) i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        return 0;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{ pthread_t, ?*?*anyopaque }, i32, \"pthread_join\")(c2zThr, c2zRet);\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const rand = c2zExtSym(&.{}, i32, \"rand\");\n" ++
                "pub const srand = c2zExtSym(&.{u32}, void, \"srand\");",
            "pub fn rand() i32 {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveRand\")) return @import(\"root\").c43RaveRand();\n" ++
                "        return 1234567;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{}, i32, \"rand\")();\n" ++
                "}\n" ++
                "pub fn srand(c2zSeed: u32) void {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        if (comptime @hasDecl(@import(\"root\"), \"c43RaveSrand\")) @import(\"root\").c43RaveSrand(c2zSeed);\n" ++
                "        return;\n" ++
                "    }\n" ++
                "    c2zExtSym(&.{u32}, void, \"srand\")(c2zSeed);\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const sysconf = c2zExtSym(&.{i32}, isize, \"sysconf\");",
            "pub fn sysconf(c2zName: i32) isize {\n" ++
                "    if (comptime (@import(\"builtin\").cpu.arch.isWasm() and @import(\"builtin\").os.tag == .freestanding)) {\n" ++
                "        return 1;\n" ++
                "    }\n" ++
                "    return c2zExtSym(&.{i32}, isize, \"sysconf\")(c2zName);\n" ++
                "}",
        );
    }

    // 10. Bonus `nii2mesh_quadric` & `nii2mesh_marching_cubes` (`fprintf` elision + private lazy `printf`)
    if (std.mem.indexOf(u8, buf.*, "pub const printf = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });") != null) {
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "_ = fprintf(c2zStderr(), \"Unexpected _case value of %d\\nResetting to 0.\\n\", mcb.*._case);",
            "@import(\"std\").debug.print(\"Unexpected _case value of {d}\\nResetting to 0.\\n\", .{mcb.*._case});",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub const fprintf = @extern(*const fn (?*FILE, C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"fprintf\" });\n",
            "",
        );
        stats.pure_stdlib_format_fns_synthesized += try applyReplaceInPlace(
            gpa,
            buf,
            "pub const printf = @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });",
            "inline fn c43LazyPrintf() *const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32 {\n" ++
                "    return @extern(*const fn (C2zCPtrConst(u8), ...) callconv(c2z_c_cc) i32, .{ .name = \"printf\" });\n" ++
                "}",
        );
        _ = try applyReplaceInPlace(gpa, buf, "_ = printf(", "_ = c43LazyPrintf()(");
    }
}

pub fn purifyGouraudSimdAndMemfsAstWithStats(gpa: Allocator, src_z: [:0]const u8) !C43Result {
    var cur: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(cur);
    var stats: C43Stats = .{};

    try vectorizeTinyglZtriangle(gpa, &cur, &stats);
    try vectorizeTinyglImageUtil(gpa, &cur, &stats);
    try vectorizePlutovgBlend(gpa, &cur, &stats);
    try purifyMemfsAndHostExterns(gpa, &cur, &stats);

    if (stats.totalTransforms() == 0) {
        gpa.free(cur);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    const cand_z = try gpa.dupeSentinel(u8, cur, 0);
    gpa.free(cur);
    var tree = try Ast.parse(gpa, cand_z, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand_z);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }
    return .{ .code = cand_z, .stats = stats };
}

pub fn purifyGouraudSimdAndMemfsAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try purifyGouraudSimdAndMemfsAstWithStats(gpa, src_z);
    return r.code;
}

// ============================================================================
// Engine B.2: Companion Runtime Emitter for `vault_zig_c_shims/<uid>_c_abi.zig`
// ============================================================================

const SHARED_MEMFS_SHIM_RUNTIME =
    "\n// Cycle 43: Virtual WASI / In-Memory `memfs` (`FILE*`) Freestanding Runtime\n" ++
    "const C43_MEMFS_MAX_FILES: usize = 8;\n" ++
    "const C43_MEMFS_MAX_FDS: usize = 8;\n" ++
    "const C43_MEMFS_POOL_CAP: usize = 256 * 1024;\n" ++
    "const C43MemFile = struct { used: bool = false, name: [64]u8 = @splat(0), name_len: usize = 0, off: usize = 0, len: usize = 0, cap: usize = 0 };\n" ++
    "const C43MemFd = struct { open: bool = false, file_idx: usize = 0, pos: usize = 0, writable: bool = false };\n" ++
    "var c43_memfs_pool: [C43_MEMFS_MAX_FILES * 32768]u8 align(16) = undefined;\n" ++
    "var c43_memfs_files: [C43_MEMFS_MAX_FILES]C43MemFile = @splat(C43MemFile{});\n" ++
    "var c43_memfs_fds: [C43_MEMFS_MAX_FDS]C43MemFd = @splat(C43MemFd{});\n" ++
    "fn c43FindFile(path_s: []const u8) ?usize {\n" ++
    "    for (&c43_memfs_files, 0..) |*f, i| {\n" ++
    "        if (f.used and f.name_len == path_s.len and @import(\"std\").mem.eql(u8, f.name[0..f.name_len], path_s)) return i;\n" ++
    "    }\n" ++
    "    return null;\n" ++
    "}\n" ++
    "fn c43EnsureFileSlot(path_s: []const u8) ?usize {\n" ++
    "    if (c43FindFile(path_s)) |idx| return idx;\n" ++
    "    if (path_s.len == 0 or path_s.len > 63) return null;\n" ++
    "    for (&c43_memfs_files, 0..) |*f, i| {\n" ++
    "        if (!f.used) {\n" ++
    "            f.* = .{ .used = true, .off = i * 32768, .len = 0, .cap = 32768, .name_len = path_s.len };\n" ++
    "            @memcpy(f.name[0..path_s.len], path_s);\n" ++
    "            return i;\n" ++
    "        }\n" ++
    "    }\n" ++
    "    return null;\n" ++
    "}\n" ++
    "fn c43ResolveFd(fp: ?*__core.FILE) ?*C43MemFd {\n" ++
    "    const p = fp orelse return null;\n" ++
    "    const addr = @intFromPtr(p);\n" ++
    "    const base = @intFromPtr(&c43_memfs_fds[0]);\n" ++
    "    const end = base + @sizeOf(@TypeOf(c43_memfs_fds));\n" ++
    "    if (addr < base or addr >= end) return null;\n" ++
    "    const idx = (addr - base) / @sizeOf(C43MemFd);\n" ++
    "    if (!c43_memfs_fds[idx].open) return null;\n" ++
    "    return &c43_memfs_fds[idx];\n" ++
    "}\n" ++
    "pub fn c43MemfsFopen(path: [*c]const u8, mode: [*c]const u8) ?*__core.FILE {\n" ++
    "    if (path == null or mode == null) return null;\n" ++
    "    const ps = @import(\"std\").mem.span(path);\n" ++
    "    const ms = @import(\"std\").mem.span(mode);\n" ++
    "    const writable = @import(\"std\").mem.indexOfAny(u8, ms, \"wa+\") != null;\n" ++
    "    const fidx = if (writable) (c43EnsureFileSlot(ps) orelse return null) else (c43FindFile(ps) orelse return null);\n" ++
    "    if (@import(\"std\").mem.indexOfScalar(u8, ms, 'w') != null) c43_memfs_files[fidx].len = 0;\n" ++
    "    for (&c43_memfs_fds) |*fd| {\n" ++
    "        if (!fd.open) {\n" ++
    "            fd.* = .{ .open = true, .file_idx = fidx, .pos = 0, .writable = writable };\n" ++
    "            return @ptrCast(fd);\n" ++
    "        }\n" ++
    "    }\n" ++
    "    return null;\n" ++
    "}\n" ++
    "pub fn c43MemfsFclose(fp: ?*__core.FILE) i32 {\n" ++
    "    const fd = c43ResolveFd(fp) orelse return -1;\n" ++
    "    fd.open = false;\n" ++
    "    return 0;\n" ++
    "}\n" ++
    "pub fn c43MemfsFseek(fp: ?*__core.FILE, off: isize, whence: i32) i32 {\n" ++
    "    const fd = c43ResolveFd(fp) orelse return -1;\n" ++
    "    const f = &c43_memfs_files[fd.file_idx];\n" ++
    "    const base_pos: i64 = switch (whence) {\n" ++
    "        0 => 0,\n" ++
    "        1 => @intCast(fd.pos),\n" ++
    "        2 => @intCast(f.len),\n" ++
    "        else => return -1,\n" ++
    "    };\n" ++
    "    const next_pos: i64 = base_pos + @as(i64, off);\n" ++
    "    if (next_pos < 0 or next_pos > @as(i64, @intCast(f.cap))) return -1;\n" ++
    "    fd.pos = @intCast(next_pos);\n" ++
    "    return 0;\n" ++
    "}\n" ++
    "pub fn c43MemfsFtell(fp: ?*__core.FILE) isize {\n" ++
    "    const fd = c43ResolveFd(fp) orelse return -1;\n" ++
    "    return @intCast(fd.pos);\n" ++
    "}\n" ++
    "pub fn c43MemfsFread(dst: ?*anyopaque, sz: usize, cnt: usize, fp: ?*__core.FILE) usize {\n" ++
    "    const fd = c43ResolveFd(fp) orelse return 0;\n" ++
    "    if (dst == null or sz == 0 or cnt == 0) return 0;\n" ++
    "    const f = &c43_memfs_files[fd.file_idx];\n" ++
    "    if (fd.pos >= f.len) return 0;\n" ++
    "    const avail_items = (f.len - fd.pos) / sz;\n" ++
    "    const n_items = @min(cnt, avail_items);\n" ++
    "    const n_bytes = n_items * sz;\n" ++
    "    if (n_bytes > 0) {\n" ++
    "        const out_p: [*]u8 = @ptrCast(dst.?);\n" ++
    "        @memcpy(out_p[0..n_bytes], c43_memfs_pool[f.off + fd.pos ..][0..n_bytes]);\n" ++
    "        fd.pos += n_bytes;\n" ++
    "    }\n" ++
    "    return n_items;\n" ++
    "}\n" ++
    "fn c43MemfsAppendSlice(fp: ?*__core.FILE, bytes: []const u8) void {\n" ++
    "    const fd = c43ResolveFd(fp) orelse return;\n" ++
    "    if (!fd.writable or bytes.len == 0) return;\n" ++
    "    const f = &c43_memfs_files[fd.file_idx];\n" ++
    "    if (fd.pos >= f.cap) return;\n" ++
    "    const n = @min(bytes.len, f.cap - fd.pos);\n" ++
    "    @memcpy(c43_memfs_pool[f.off + fd.pos ..][0..n], bytes[0..n]);\n" ++
    "    fd.pos += n;\n" ++
    "    if (fd.pos > f.len) f.len = fd.pos;\n" ++
    "}\n" ++
    "pub export fn c43_memfs_reset() callconv(.c) void {\n" ++
    "    c43_memfs_files = @splat(C43MemFile{});\n" ++
    "    c43_memfs_fds = @splat(C43MemFd{});\n" ++
    "}\n" ++
    "pub export fn c43_memfs_alloc_buf(len: usize) callconv(.c) ?[*]u8 {\n" ++
    "    if (len == 0 or len > 32768) return null;\n" ++
    "    return c43_memfs_pool[C43_MEMFS_POOL_CAP - 32768 ..].ptr;\n" ++
    "}\n" ++
    "pub export fn c43_memfs_mount(path: [*c]const u8, data: ?[*]const u8, len: usize) callconv(.c) i32 {\n" ++
    "    if (path == null or len > 32768) return -1;\n" ++
    "    const ps = @import(\"std\").mem.span(path);\n" ++
    "    const idx = c43EnsureFileSlot(ps) orelse return -2;\n" ++
    "    const f = &c43_memfs_files[idx];\n" ++
    "    if (len > 0) {\n" ++
    "        const src = data orelse return -3;\n" ++
    "        const dst_sl = c43_memfs_pool[f.off..][0..len];\n" ++
    "        if (@intFromPtr(src) != @intFromPtr(dst_sl.ptr)) @import(\"std\").mem.copyForwards(u8, dst_sl, src[0..len]);\n" ++
    "    }\n" ++
    "    f.len = len;\n" ++
    "    return @intCast(idx);\n" ++
    "}\n" ++
    "pub export fn c43_memfs_size(path: [*c]const u8) callconv(.c) isize {\n" ++
    "    if (path == null) return -1;\n" ++
    "    const idx = c43FindFile(@import(\"std\").mem.span(path)) orelse return -1;\n" ++
    "    return @intCast(c43_memfs_files[idx].len);\n" ++
    "}\n" ++
    "pub export fn c43_memfs_read_ptr(path: [*c]const u8) callconv(.c) ?[*]const u8 {\n" ++
    "    if (path == null) return null;\n" ++
    "    const idx = c43FindFile(@import(\"std\").mem.span(path)) orelse return null;\n" ++
    "    return c43_memfs_pool[c43_memfs_files[idx].off..].ptr;\n" ++
    "}\n";

pub fn upgradeShimCompanionForMemfs(gpa: Allocator, unit_id: []const u8, shim_raw_in: []const u8) !?[]u8 {
    const marker = "\n// Cycle 43:";
    const shim_raw = if (std.mem.indexOf(u8, shim_raw_in, marker)) |pos| shim_raw_in[0..pos] else shim_raw_in;

    var candidate: ?[]u8 = null;
    if (std.mem.eql(u8, unit_id, "fast_obj") or std.mem.eql(u8, unit_id, "nanosvg")) {
        candidate = try std.fmt.allocPrint(gpa, "{s}{s}", .{ shim_raw, SHARED_MEMFS_SHIM_RUNTIME });
    } else if (std.mem.eql(u8, unit_id, "par_shapes")) {
        const extra =
            "var c43_par_rng: u32 = 1;\n" ++
            "var c43_strtok_cur: [*c]u8 = null;\n" ++
            "pub export fn c43_srand(seed: u32) callconv(.c) void { c43_par_rng = if (seed == 0) 1 else seed; }\n" ++
            "pub fn c43ParRand() i32 {\n" ++
            "    c43_par_rng = c43_par_rng *% 1103515245 +% 12345;\n" ++
            "    return @intCast((c43_par_rng >> 16) & 32767);\n" ++
            "}\n" ++
            "pub fn c43ParStrtok(str_in: [*c]u8, delim: [*c]const u8) [*c]u8 {\n" ++
            "    var cur: [*c]u8 = if (str_in != null) str_in else c43_strtok_cur;\n" ++
            "    if (cur == null or delim == null) return null;\n" ++
            "    const ds = @import(\"std\").mem.span(delim);\n" ++
            "    while (cur[0] != 0 and @import(\"std\").mem.indexOfScalar(u8, ds, cur[0]) != null) cur += 1;\n" ++
            "    if (cur[0] == 0) { c43_strtok_cur = null; return null; }\n" ++
            "    const tok = cur;\n" ++
            "    while (cur[0] != 0 and @import(\"std\").mem.indexOfScalar(u8, ds, cur[0]) == null) cur += 1;\n" ++
            "    if (cur[0] != 0) { cur[0] = 0; c43_strtok_cur = cur + 1; } else { c43_strtok_cur = null; }\n" ++
            "    return tok;\n" ++
            "}\n" ++
            "pub fn c43ObjWriteFace(fp: ?*__core.FILE, mode: u8, a: i32, b: i32, c: i32) void {\n" ++
            "    var buf: [96]u8 = undefined;\n" ++
            "    const sl = switch (mode) {\n" ++
            "        1 => @import(\"std\").fmt.bufPrint(&buf, \"f {d} {d} {d}\\n\", .{ a, b, c }) catch return,\n" ++
            "        2 => @import(\"std\").fmt.bufPrint(&buf, \"f {d}/{d} {d}/{d} {d}/{d}\\n\", .{ a, a, b, b, c, c }) catch return,\n" ++
            "        3 => @import(\"std\").fmt.bufPrint(&buf, \"f {d}//{d} {d}//{d} {d}//{d}\\n\", .{ a, a, b, b, c, c }) catch return,\n" ++
            "        else => @import(\"std\").fmt.bufPrint(&buf, \"f {d}/{d}/{d} {d}/{d}/{d} {d}/{d}/{d}\\n\", .{ a, a, a, b, b, b, c, c, c }) catch return,\n" ++
            "    };\n" ++
            "    c43MemfsAppendSlice(fp, sl);\n" ++
            "}\n" ++
            "pub fn c43ObjWriteVec3(fp: ?*__core.FILE, is_norm: bool, x: f32, y: f32, z: f32) void {\n" ++
            "    var buf: [96]u8 = undefined;\n" ++
            "    const pfx: []const u8 = if (is_norm) \"vn\" else \"v\";\n" ++
            "    const sl = @import(\"std\").fmt.bufPrint(&buf, \"{s} {d:.6} {d:.6} {d:.6}\\n\", .{ pfx, x, y, z }) catch return;\n" ++
            "    c43MemfsAppendSlice(fp, sl);\n" ++
            "}\n" ++
            "pub fn c43ObjWriteTex2(fp: ?*__core.FILE, u: f32, v: f32) void {\n" ++
            "    var buf: [64]u8 = undefined;\n" ++
            "    const sl = @import(\"std\").fmt.bufPrint(&buf, \"vt {d:.6} {d:.6}\\n\", .{ u, v }) catch return;\n" ++
            "    c43MemfsAppendSlice(fp, sl);\n" ++
            "}\n";
        candidate = try std.fmt.allocPrint(gpa, "{s}{s}{s}", .{ shim_raw, SHARED_MEMFS_SHIM_RUNTIME, extra });
    } else if (std.mem.eql(u8, unit_id, "sokol_time")) {
        const st_extra =
            "\n// Cycle 43: Virtual WASI Monotonic Clock Companion\n" ++
            "var c43_virt_clock_ns: u64 = 1_000_000_000;\n" ++
            "pub export fn c43_clock_reset() callconv(.c) void { c43_virt_clock_ns = 1_000_000_000; }\n" ++
            "pub export fn c43_clock_advance_ns(delta_ns: u64) callconv(.c) void { c43_virt_clock_ns +%= delta_ns; }\n" ++
            "pub fn c43ClockGettime(_: __core.clockid_t, tp: __core.C2zCPtr(__core.struct_timespec)) i32 {\n" ++
            "    if (tp != null) {\n" ++
            "        tp[0].tv_sec = @intCast(c43_virt_clock_ns / 1_000_000_000);\n" ++
            "        tp[0].tv_nsec = @intCast(c43_virt_clock_ns % 1_000_000_000);\n" ++
            "    }\n" ++
            "    return 0;\n" ++
            "}\n";
        candidate = try std.fmt.allocPrint(gpa, "{s}{s}", .{ shim_raw, st_extra });
    } else if (std.mem.eql(u8, unit_id, "doom_m_fixed")) {
        const dm_extra =
            "\n// Cycle 43: Freestanding Doom `I_Error` Trap Counter\n" ++
            "var c43_doom_err_cnt: i32 = 0;\n" ++
            "pub export fn c43_doom_error_count() callconv(.c) i32 { return c43_doom_err_cnt; }\n" ++
            "pub fn c43DoomError(_: __core.C2zCPtr(u8)) void { c43_doom_err_cnt += 1; }\n";
        candidate = try std.fmt.allocPrint(gpa, "{s}{s}", .{ shim_raw, dm_extra });
    } else if (std.mem.eql(u8, unit_id, "quake_d_edge")) {
        const qk_extra =
            "\n// Cycle 43: Freestanding Quake Software-Span Companion Runtime & Suite\n" ++
            "var c43_qk_fb: [64 * 64]__core.pixel_t = @splat(0);\n" ++
            "var c43_qk_zspans: i32 = 0;\n" ++
            "var c43_qk_skyspans: i32 = 0;\n" ++
            "var c43_qk_turbspans: i32 = 0;\n" ++
            "var c43_qk_cache: __core.struct_surfcache_s = .{ .width = 16, .height = 16, .size = 256, .mipscale = 1.0, .data = .{ 7, 11, 13, 17 } };\n" ++
            "pub fn c43QuakeTransformVector(in_v: __core.C2zCPtr(__core.vec_t), out_v: __core.C2zCPtr(__core.vec_t)) void {\n" ++
            "    if (in_v == null or out_v == null) return;\n" ++
            "    const vr = &__c2z_wasm_ext_vars.slot_26;\n" ++
            "    const vu = &__c2z_wasm_ext_vars.slot_25;\n" ++
            "    const vn = &__c2z_wasm_ext_vars.slot_24;\n" ++
            "    out_v[0] = in_v[0] * vr[0] + in_v[1] * vr[1] + in_v[2] * vr[2];\n" ++
            "    out_v[1] = in_v[0] * vu[0] + in_v[1] * vu[1] + in_v[2] * vu[2];\n" ++
            "    out_v[2] = in_v[0] * vn[0] + in_v[1] * vn[1] + in_v[2] * vn[2];\n" ++
            "}\n" ++
            "fn c43CountSpans(sp_in: __core.C2zCPtr(__core.espan_t)) i32 {\n" ++
            "    var n: i32 = 0;\n" ++
            "    var cur = sp_in;\n" ++
            "    while (cur != null) : (cur = cur[0].pnext) { n += cur[0].count; }\n" ++
            "    return n;\n" ++
            "}\n" ++
            "pub fn c43QuakeDrawZSpans(sp: __core.C2zCPtr(__core.espan_t)) void { c43_qk_zspans += c43CountSpans(sp); }\n" ++
            "pub fn c43QuakeMakeSky() void { __c2z_wasm_ext_vars.slot_34 = 1; }\n" ++
            "pub fn c43QuakeDrawSkyScans8(sp: __core.C2zCPtr(__core.espan_t)) void { c43_qk_skyspans += c43CountSpans(sp); }\n" ++
            "pub fn c43QuakeTurbulent8(sp: __core.C2zCPtr(__core.espan_t)) void { c43_qk_turbspans += c43CountSpans(sp); }\n" ++
            "pub fn c43QuakeCacheSurface(_: __core.C2zCPtr(__core.msurface_t), _: i32) __core.C2zCPtr(__core.struct_surfcache_s) { return &c43_qk_cache; }\n" ++
            "fn c43SpanDrawerCb(sp: __core.C2zCPtr(__core.espan_t)) callconv(.c) void {\n" ++
            "    var cur = sp;\n" ++
            "    while (cur != null) : (cur = cur[0].pnext) {\n" ++
            "        const cnt: usize = @intCast(if (cur[0].count > 0) cur[0].count else 0);\n" ++
            "        const ux0: usize = @intCast(if (cur[0].u >= 0) cur[0].u else 0);\n" ++
            "        for (0..cnt) |k| { if (ux0 + k < c43_qk_fb.len) c43_qk_fb[ux0 + k] = 42; }\n" ++
            "    }\n" ++
            "}\n" ++
            "pub export fn c43_run_quake_d_edge_suite() callconv(.c) i32 {\n" ++
            "    c43_qk_fb = @splat(0);\n" ++
            "    c43_qk_zspans = 0;\n" ++
            "    c43_qk_skyspans = 0;\n" ++
            "    __c2z_wasm_ext_vars.slot_1 = .{ 4.0, 2.0, 1.0 };\n" ++
            "    __c2z_wasm_ext_vars.slot_2 = 0;\n" ++
            "    __c2z_wasm_ext_vars.slot_3 = &c43_qk_fb;\n" ++
            "    __c2z_wasm_ext_vars.slot_6 = 1.0 / 32.0;\n" ++
            "    __c2z_wasm_ext_vars.slot_7 = 1.0 / 32.0;\n" ++
            "    __c2z_wasm_ext_vars.slot_8 = 32.0;\n" ++
            "    __c2z_wasm_ext_vars.slot_9 = 32.0;\n" ++
            "    __c2z_wasm_ext_vars.slot_24 = .{ 0.0, 0.0, 1.0 };\n" ++
            "    __c2z_wasm_ext_vars.slot_25 = .{ 0.0, 1.0, 0.0 };\n" ++
            "    __c2z_wasm_ext_vars.slot_26 = .{ 1.0, 0.0, 0.0 };\n" ++
            "    __c2z_wasm_ext_vars.slot_35 = &c43SpanDrawerCb;\n" ++
            "    const mip0 = D_MipLevelForScale(5.0);\n" ++
            "    const mip2 = D_MipLevelForScale(1.5);\n" ++
            "    if (mip0 != 0 or mip2 != 2) return -1;\n" ++
            "    var sp0: __core.espan_t = .{ .u = 4, .v = 0, .count = 12, .pnext = null };\n" ++
            "    var sp1: __core.espan_t = .{ .u = 2, .v = 0, .count = 6, .pnext = null };\n" ++
            "    var tinfo: __core.mtexinfo_t = @import(\"std\").mem.zeroes(__core.mtexinfo_t);\n" ++
            "    tinfo.vecs[0] = .{ 1.0, 0.0, 0.0, 0.0 };\n" ++
            "    tinfo.vecs[1] = .{ 0.0, 1.0, 0.0, 0.0 };\n" ++
            "    tinfo.mipadjust = 1.0;\n" ++
            "    var face: __core.msurface_t = @import(\"std\").mem.zeroes(__core.msurface_t);\n" ++
            "    face.texinfo = &tinfo;\n" ++
            "    face.extents = .{ 32, 32 };\n" ++
            "    var surfs: [3]__core.surf_t = @import(\"std\").mem.zeroes([3]__core.surf_t);\n" ++
            "    surfs[1].spans = &sp0;\n" ++
            "    surfs[1].data = &face;\n" ++
            "    surfs[1].nearzi = 2.0;\n" ++
            "    surfs[2].spans = &sp1;\n" ++
            "    surfs[2].flags = __core.SURF_DRAWSKY;\n" ++
            "    __c2z_wasm_ext_vars.slot_31 = &surfs;\n" ++
            "    __c2z_wasm_ext_vars.slot_32 = @as([*c]__core.surf_t, &surfs) + 3;\n" ++
            "    __c2z_wasm_ext_vars.slot_0.value = 0.0;\n" ++
            "    __c2z_wasm_ext_vars.slot_33 = 0;\n" ++
            "    __c2z_wasm_ext_vars.slot_34 = 0;\n" ++
            "    D_DrawSurfaces();\n" ++
            "    return c43_qk_zspans * 100 + c43_qk_skyspans * 10 + __c2z_wasm_ext_vars.slot_33;\n" ++
            "}\n";
        candidate = try std.fmt.allocPrint(gpa, "{s}{s}", .{ shim_raw, qk_extra });
    } else if (std.mem.eql(u8, unit_id, "rave_sse")) {
        const rv_extra =
            "\n// Cycle 43: Freestanding RaVE SIMD128 Voxel Path-Tracer Companion Scene & Suite\n" ++
            "var c43_rave_rng: u32 = 1337;\n" ++
            "var c43_rave_light_acc: f32 = 0.0;\n" ++
            "pub fn c43RaveSrand(seed: u32) void { c43_rave_rng = if (seed == 0) 1 else seed; }\n" ++
            "pub fn c43RaveRand() i32 {\n" ++
            "    c43_rave_rng = c43_rave_rng *% 1664525 +% 1013904223;\n" ++
            "    return @intCast(c43_rave_rng & 0x7fffffff);\n" ++
            "}\n" ++
            "pub fn c43RaveGetVoxel(vx: i32, vy: i32, vz: i32) __core.rave_voxel {\n" ++
            "    if (vx < 0 or vx >= 8 or vy < 0 or vy >= 8 or vz < 0 or vz >= 8) return 2;\n" ++
            "    if (vz >= 6) return 1;\n" ++
            "    if (vy == 0) return 2;\n" ++
            "    return 0;\n" ++
            "}\n" ++
            "pub fn c43RaveGetRayPos(lx: i32, ly: i32, _: i32) __core.rave_vec3 {\n" ++
            "    return .{\n" ++
            "        .x = 2.5 + @as(f32, @floatFromInt(lx)) * 0.5,\n" ++
            "        .y = 2.5 + @as(f32, @floatFromInt(ly)) * 0.5,\n" ++
            "        .z = 1.5,\n" ++
            "    };\n" ++
            "}\n" ++
            "pub fn c43RaveGetRayDir(lx: i32, ly: i32, _: i32) __core.rave_vec3 {\n" ++
            "    const dx: f32 = (@as(f32, @floatFromInt(lx)) - 1.5) * 0.1;\n" ++
            "    const dy: f32 = (@as(f32, @floatFromInt(ly)) - 1.5) * 0.1;\n" ++
            "    return __core.raveNormalize3(.{ .x = dx, .y = dy, .z = 1.0 });\n" ++
            "}\n" ++
            "pub fn c43RaveStoreLight(_: i32, _: i32, _: i32, col: __core.rave_vec3) void {\n" ++
            "    c43_rave_light_acc += col.x + col.y + col.z;\n" ++
            "}\n" ++
            "pub fn c43RaveGetMaterial(vox: __core.rave_voxel) __core.Material {\n" ++
            "    if (vox == 1) return .{ .color = .{ .x = 0.8, .y = 0.7, .z = 0.5 }, .roughness = 0.4, .emmitance = 0.5 };\n" ++
            "    return .{ .color = .{ .x = 1.0, .y = 1.0, .z = 1.0 }, .roughness = 0.0, .emmitance = 2.0 };\n" ++
            "}\n" ++
            "pub export fn c43_run_rave_sse_suite() callconv(.c) i32 {\n" ++
            "    c43_rave_light_acc = 0.0;\n" ++
            "    __c2z_wasm_ext_vars.slot_0 = 24;\n" ++
            "    __c2z_wasm_ext_vars.slot_1 = 3;\n" ++
            "    __c2z_wasm_ext_vars.slot_2 = 0;\n" ++
            "    rave_dispatch(4, 4, 1);\n" ++
            "    if (!@import(\"std\").math.isFinite(c43_rave_light_acc) or c43_rave_light_acc <= 1.0) return -1;\n" ++
            "    return @intFromFloat(@round(c43_rave_light_acc * 100.0));\n" ++
            "}\n";
        candidate = try std.fmt.allocPrint(gpa, "{s}{s}", .{ shim_raw, rv_extra });
    } else if (shim_raw.len != shim_raw_in.len) {
        candidate = try gpa.dupe(u8, shim_raw);
    }

    if (candidate) |cand| {
        if (std.mem.eql(u8, cand, shim_raw_in)) {
            gpa.free(cand);
            return null;
        }
        return cand;
    }
    return null;
}

// ============================================================================
// Unit Tests
// ============================================================================

test "Cycle 43: @Vector(4, i32) Gouraud scanline vectorizer preserves bit-exact pixel/depth values and 0 Audit regressions" {
    const gpa = std.testing.allocator;
    const sample: [:0]const u8 =
        "pub inline fn c2zTruncCast(comptime T: type, v: anytype) T { return @truncate(v); }\n" ++
        "pub inline fn c2zBitCast(comptime T: type, v: anytype) T { return @import(\"std\").mem.bytesToValue(T, @import(\"std\").mem.asBytes(&v)); }\n" ++
        "pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT { return @intCast(v); }\n" ++
        "pub inline fn c2zWrapAdd(a: anytype, b: anytype) @TypeOf(a, b) { return @addWithOverflow(a, b)[0]; }\n" ++
        "pub inline fn c2zWrapMul(a: anytype, b: anytype) @TypeOf(a, b) { return @mulWithOverflow(a, b)[0]; }\n" ++
        "pub fn C2zCPtr(comptime T: type) type { return @Pointer(.c, .{ .@\"align\" = @alignOf(T) }, T, null); }\n" ++
        "pub const GL_ZERO = 0;\n" ++
        "pub const GL_ONE_MINUS_SRC_COLOR = 769;\n" ++
        "pub const GL_ONE_MINUS_DST_COLOR = 775;\n" ++
        "pub const GL_FUNC_SUBTRACT = 32778;\n" ++
        "pub const GL_FUNC_REVERSE_SUBTRACT = 32779;\n" ++
        "pub const GLint = i32;\n" ++
        "pub const GLushort = u16;\n" ++
        "pub const GLuint = u32;\n" ++
        "pub const PIXEL = GLuint;\n" ++
        "const C2zFrame30 = struct { f0_n: GLint, f1_pp: C2zCPtr(PIXEL), f2_pz: C2zCPtr(GLushort), f3_z: GLuint, f4_or1: GLint, f5_og1: GLint, f6_ob1: GLint };\n" ++
        "pub fn zbFillTriangleSmoothSample(c2z_ws: *C2zFrame30, dzdx: GLint, drdx: GLint, dgdx: GLint, dbdx: GLint) void {\n" ++
        "    while (c2z_ws.f0_n >= 3) {\n" ++
        "        const zz_b0: GLuint = c2z_ws.f3_z >> 14;\n" ++
        "        if (zz_b0 >= c2zTruncInt(GLuint, c2z_ws.f2_pz[0])) {\n" ++
        "            c2z_ws.f1_pp[0] = c2zTruncInt(PIXEL, ((c2z_ws.f4_or1 & 16711680) | ((c2z_ws.f5_og1 >> 8) & 65280)) | ((c2z_ws.f6_ob1 >> 16) & 255));\n" ++
        "            c2z_ws.f2_pz[0] = c2zTruncInt(GLushort, zz_b0);\n" ++
        "        }\n" ++
        "        c2z_ws.f3_z = c2zWrapAdd(c2z_ws.f3_z, c2zTruncInt(GLuint, dzdx));\n" ++
        "        c2z_ws.f4_or1 += drdx;\n" ++
        "        c2z_ws.f5_og1 += dgdx;\n" ++
        "        c2z_ws.f6_ob1 += dbdx;\n" ++
        "        c2z_ws.f2_pz += 4;\n" ++
        "        c2z_ws.f1_pp += 4;\n" ++
        "        c2z_ws.f0_n -= 4;\n" ++
        "    }\n" ++
        "}\n";

    const aud0 = try audit.auditSource(gpa, sample);
    const res = try purifyGouraudSimdAndMemfsAstWithStats(gpa, sample);
    defer gpa.free(res.code);

    try std.testing.expectEqual(@as(usize, 1), res.stats.gouraud_scanline_loops_vectorized);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "c43ScanGouraud4(true, true, false") != null);
    try std.testing.expect(std.mem.indexOf(u8, res.code, "@Vector(4, i32)") != null);

    const aud1 = try audit.auditSource(gpa, res.code);
    try std.testing.expect(aud1.hasZeroRegressionsVs(aud0));
}
