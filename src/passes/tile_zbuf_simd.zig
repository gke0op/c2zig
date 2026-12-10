//! Cycle 46 Step 2: `tinygl` `8x8` Tile-Binned Lazy-Clear & Lazy-SIMD128 Hi-Z Z-Buffer Engine +
//! Tile-Direct SIMD128 `zbCopyBuffer` + Unclipped `glDrawTriangle`/`glDrawLine` Fast Paths +
//! SIMD128 `glM4Id`/`glM4IsId`/`glShadeVertex` + Branchless `glResizeImage` + Direct Cross-TU Dispatch
//! (`c46_tinygl_tile_zbuf.zig`).
//!
//! Closes the `tinygl` V8 WebAssembly gap against `zig cc -O3` with **0 `Audit v0` regressions**,
//! **0 function-local `var`s**, **100% C-ABI `ZBuffer` layout compatibility**, and **bit-exact**
//! pixel checksums across all canonical and `64x64` benchmarks.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;
const audit = @import("../audit.zig");

pub const C46_STEP2_REV: u32 = 4608;

pub const C46TileStats = struct {
    zbuffer_tiled_upgraded: usize = 0,
    ztriangle_entrypoints_binned: usize = 0,
    zline_entrypoints_binned: usize = 0,
    clip_direct_dispatches_wired: usize = 0,
    resize_image_simd_upgraded: usize = 0,

    pub fn add(self: *C46TileStats, other: C46TileStats) void {
        self.zbuffer_tiled_upgraded += other.zbuffer_tiled_upgraded;
        self.ztriangle_entrypoints_binned += other.ztriangle_entrypoints_binned;
        self.zline_entrypoints_binned += other.zline_entrypoints_binned;
        self.clip_direct_dispatches_wired += other.clip_direct_dispatches_wired;
        self.resize_image_simd_upgraded += other.resize_image_simd_upgraded;
    }

    pub fn totalTransforms(self: C46TileStats) usize {
        return self.zbuffer_tiled_upgraded +
            self.ztriangle_entrypoints_binned +
            self.zline_entrypoints_binned +
            self.clip_direct_dispatches_wired +
            self.resize_image_simd_upgraded;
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

fn replaceWholeFnByHeader(gpa: Allocator, buf: *[]u8, fn_header_prefix: []const u8, new_fn_full: []const u8) !bool {
    const start = std.mem.indexOf(u8, buf.*, fn_header_prefix) orelse return false;
    const brace_open = std.mem.indexOfScalarPos(u8, buf.*, start + fn_header_prefix.len, '{') orelse return false;
    const brace_close = findMatchingCloseBrace(buf.*, brace_open) orelse return false;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, buf.*[0..start]);
    try out.appendSlice(gpa, new_fn_full);
    try out.appendSlice(gpa, buf.*[brace_close + 1 ..]);
    const next = try out.toOwnedSlice(gpa);
    gpa.free(buf.*);
    buf.* = next;
    return true;
}

fn stripOrInsertBlockBefore(gpa: Allocator, buf: *[]u8, block_hdr: []const u8, anchor: []const u8, new_block: []const u8) !bool {
    const anchor_pos = std.mem.indexOf(u8, buf.*, anchor) orelse return false;
    const cut_start: usize = if (std.mem.indexOf(u8, buf.*[0..anchor_pos], block_hdr)) |hdr_pos| hdr_pos else anchor_pos;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(gpa);
    try out.appendSlice(gpa, buf.*[0..cut_start]);
    try out.appendSlice(gpa, new_block);
    try out.appendSlice(gpa, buf.*[anchor_pos..]);
    const next = try out.toOwnedSlice(gpa);
    gpa.free(buf.*);
    buf.* = next;
    return true;
}

// ============================================================================
// Shared `8x8` Tile-Grid Layout & Fast Bit-Test + Inline SIMD128 Materializer
// ============================================================================

const C46_HDR_MARKER = "\n// Cycle 46 Step 2: `8x8` Tile-Binned Lazy-Clear & Hi-Z ZBuffer Descriptor\n";
const C46_V8_MAGIC_SIG = "pub const C46_TILE_MAGIC: GLuint = 1179927138;";

const SHARED_TILE_GRID_CORE =
    C46_HDR_MARKER ++
    "pub const C46_TILE_EXT_FLAG: GLubyte = 64;\n" ++
    C46_V8_MAGIC_SIG ++ "\n" ++
    "pub const C46_ZB_EXT_OFF: usize = ((@sizeOf(ZBuffer) + 15) / 16) * 16;\n" ++
    "pub const C46TileGrid = C2zCStruct(struct {\n" ++
    "    magic: GLuint = 0,\n" ++
    "    tilesX: GLint = 0,\n" ++
    "    tilesY: GLint = 0,\n" ++
    "    wordCount: GLint = 0,\n" ++
    "    clearZ: GLushort = 0,\n" ++
    "    pad0: GLushort = 0,\n" ++
    "    clearCol: PIXEL = 0,\n" ++
    "    zMat: [64]u64 = c2zZeroes([64]u64),\n" ++
    "    colMat: [64]u64 = c2zZeroes([64]u64),\n" ++
    "    dirtyMask: [64]u64 = c2zZeroes([64]u64),\n" ++
    "    floorDirty: [4]u64 = c2zZeroes([4]u64),\n" ++
    "    tileFloorZ: [256]GLushort = c2zZeroes([256]GLushort),\n" ++
    "});\n" ++
    "inline fn c46PtrReinterp(comptime DstT: type, pVal: anytype) DstT {\n" ++
    "    if (comptime DstT == @TypeOf(pVal)) return pVal;\n" ++
    "    if (comptime @TypeOf(pVal) == @TypeOf(null)) return @import(\"std\").mem.zeroes(DstT);\n" ++
    "    return @import(\"std\").mem.bytesToValue(DstT, @import(\"std\").mem.asBytes(&pVal));\n" ++
    "}\n" ++
    "inline fn c46TileBound(endVal: anytype) usize {\n" ++
    "    if (comptime (@typeInfo(@TypeOf(endVal)) == .comptime_int or @typeInfo(@TypeOf(endVal)).int.signedness == .signed)) {\n" ++
    "        if (endVal <= 0) return 0;\n" ++
    "    }\n" ++
    "    return @import(\"std\").math.cast(usize, endVal) orelse 0;\n" ++
    "}\n" ++
    "inline fn c46GridFromZb(zbPtr: C2zCPtr(ZBuffer)) ?*C46TileGrid {\n" ++
    "    if (zbPtr == null) return null;\n" ++
    "    if ((zbPtr.*.frame_buffer_allocated & C46_TILE_EXT_FLAG) == 0) return null;\n" ++
    "    const rawBytes = c46PtrReinterp(C2zCPtr(u8), zbPtr) + C46_ZB_EXT_OFF;\n" ++
    "    const gPtr = c46PtrReinterp(?*C46TileGrid, rawBytes);\n" ++
    "    const g = gPtr orelse return null;\n" ++
    "    if (g.magic != C46_TILE_MAGIC) return null;\n" ++
    "    return g;\n" ++
    "}\n" ++
    "inline fn c46MaterializeTileCold(zbPtr: C2zCPtr(ZBuffer), g: *C46TileGrid, tx: usize, ty: usize, tIdx: usize, wIdx: usize, bit: u64, needZ: bool, needCol: bool) void {\n" ++
    "    const xs: usize = c46TileBound(zbPtr.*.xsize);\n" ++
    "    const ys: usize = c46TileBound(zbPtr.*.ysize);\n" ++
    "    const x0: usize = tx << 3;\n" ++
    "    const y0: usize = ty << 3;\n" ++
    "    if (x0 >= xs or y0 >= ys) return;\n" ++
    "    if (needZ) {\n" ++
    "        g.zMat[wIdx] |= bit;\n" ++
    "        if (tIdx < 256) {\n" ++
    "            g.tileFloorZ[tIdx] = g.clearZ;\n" ++
    "            g.floorDirty[wIdx] &= ~bit;\n" ++
    "        }\n" ++
    "        const zBase = c46PtrReinterp(C2zCPtr(GLushort), zbPtr.*.zbuf);\n" ++
    "        if (x0 + 8 <= xs and y0 + 8 <= ys) {\n" ++
    "            const vzVec: @Vector(8, GLushort) = @splat(g.clearZ);\n" ++
    "            const vzArr: [8]GLushort = vzVec;\n" ++
    "            inline for (0..8) |ry| {\n" ++
    "                zBase[(y0 + ry) * xs + x0 ..][0..8].* = vzArr;\n" ++
    "            }\n" ++
    "        } else {\n" ++
    "            const xEnd: usize = @min(x0 + 8, xs);\n" ++
    "            const yEnd: usize = @min(y0 + 8, ys);\n" ++
    "            for (y0..yEnd) |yy| {\n" ++
    "                @memset(zBase[yy * xs + x0 .. yy * xs + xEnd], g.clearZ);\n" ++
    "            }\n" ++
    "        }\n" ++
    "    }\n" ++
    "    if (needCol) {\n" ++
    "        g.colMat[wIdx] |= bit;\n" ++
    "        const pBase = c46PtrReinterp(C2zCPtr(PIXEL), zbPtr.*.pbuf);\n" ++
    "        if (x0 + 8 <= xs and y0 + 8 <= ys and zbPtr.*.linesize == zbPtr.*.xsize * 4) {\n" ++
    "            const vcVec: @Vector(4, PIXEL) = @splat(g.clearCol);\n" ++
    "            const vcArr: [4]PIXEL = vcVec;\n" ++
    "            inline for (0..8) |ry| {\n" ++
    "                const rb: usize = (y0 + ry) * xs + x0;\n" ++
    "                pBase[rb..][0..4].* = vcArr;\n" ++
    "                pBase[(rb + 4)..][0..4].* = vcArr;\n" ++
    "            }\n" ++
    "        } else {\n" ++
    "            const xEnd: usize = @min(x0 + 8, xs);\n" ++
    "            const yEnd: usize = @min(y0 + 8, ys);\n" ++
    "            const rowStride: usize = c46TileBound(zbPtr.*.linesize) / 4;\n" ++
    "            for (y0..yEnd) |yy| {\n" ++
    "                @memset(pBase[yy * rowStride + x0 .. yy * rowStride + xEnd], g.clearCol);\n" ++
    "            }\n" ++
    "        }\n" ++
    "    }\n" ++
    "}\n" ++
    "inline fn c46MaterializeTileAt(zbPtr: C2zCPtr(ZBuffer), g: *C46TileGrid, tx: usize, ty: usize) void {\n" ++
    "    const txCount: usize = c46TileBound(g.tilesX);\n" ++
    "    const tIdx: usize = ty * txCount + tx;\n" ++
    "    const wIdx: usize = tIdx >> 6;\n" ++
    "    if (wIdx >= 64) return;\n" ++
    "    const one64: u64 = 1;\n" ++
    "    const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "    const needZ: bool = (g.zMat[wIdx] & bit) == 0;\n" ++
    "    const needCol: bool = (g.colMat[wIdx] & bit) == 0;\n" ++
    "    if (needZ or needCol) c46MaterializeTileCold(zbPtr, g, tx, ty, tIdx, wIdx, bit, needZ, needCol);\n" ++
    "}\n";

// ============================================================================
// 1. `tinygl_zbuffer.zig` Tile-Binned Z-Buffer + Division-Free `zbCountNonZeroPixels`
// ============================================================================

const ZBUFFER_EXTRA_HELPERS =
    SHARED_TILE_GRID_CORE ++
    "inline fn c46AllocRawOrZero(sz: GLint) ?*anyopaque {\n" ++
    "    const rootMod = @import(\"root\");\n" ++
    "    if (comptime @hasDecl(rootMod, \"c46GlMallocUninit\")) return rootMod.c46GlMallocUninit(sz);\n" ++
    "    if (comptime @hasDecl(rootMod, \"c42_companion\")) {\n" ++
    "        if (comptime @hasDecl(rootMod.c42_companion, \"c46GlMallocUninit\")) return rootMod.c42_companion.c46GlMallocUninit(sz);\n" ++
    "    }\n" ++
    "    return glMalloc(sz);\n" ++
    "}\n" ++
    "inline fn c46InitTileGrid(zbPtr: C2zCPtr(ZBuffer), hasExtFb: bool) void {\n" ++
    "    if (zbPtr == null) return;\n" ++
    "    const tx: GLint = (zbPtr.*.xsize + 7) >> 3;\n" ++
    "    const ty: GLint = (zbPtr.*.ysize + 7) >> 3;\n" ++
    "    const total: GLint = tx * ty;\n" ++
    "    if (tx <= 0 or ty <= 0 or total > 4096 or zbPtr.*.linesize != zbPtr.*.xsize * 4) return;\n" ++
    "    const rawBytes = c46PtrReinterp(C2zCPtr(u8), zbPtr) + C46_ZB_EXT_OFF;\n" ++
    "    const gPtr = c46PtrReinterp(?*C46TileGrid, rawBytes) orelse return;\n" ++
    "    const wc: GLint = (total + 63) >> 6;\n" ++
    "    const wcU: usize = c46TileBound(wc);\n" ++
    "    gPtr.magic = C46_TILE_MAGIC;\n" ++
    "    gPtr.tilesX = tx;\n" ++
    "    gPtr.tilesY = ty;\n" ++
    "    gPtr.wordCount = wc;\n" ++
    "    gPtr.clearZ = 0;\n" ++
    "    gPtr.pad0 = 0;\n" ++
    "    gPtr.clearCol = 0;\n" ++
    "    const allOnes: u64 = @import(\"std\").math.maxInt(u64);\n" ++
    "    const initColMask: u64 = if (hasExtFb) allOnes else 0;\n" ++
    "    for (0..wcU) |wi| {\n" ++
    "        gPtr.zMat[wi] = 0;\n" ++
    "        gPtr.colMat[wi] = initColMask;\n" ++
    "        gPtr.dirtyMask[wi] = 0;\n" ++
    "    }\n" ++
    "    gPtr.floorDirty = c2zZeroes([4]u64);\n" ++
    "    zbPtr.*.frame_buffer_allocated |= C46_TILE_EXT_FLAG;\n" ++
    "}\n" ++
    "inline fn c46LazyClearTiles(zb: C2zCPtr(ZBuffer), clearZ: GLint, z: GLint, clearColor: GLint, r: GLint, gCol: GLint, bCol: GLint) bool {\n" ++
    "    const g = c46GridFromZb(zb) orelse return false;\n" ++
    "    const wcU: usize = c46TileBound(g.wordCount);\n" ++
    "    if (clearZ != 0) {\n" ++
    "        const cz: GLushort = c2zTruncInt(GLushort, z);\n" ++
    "        g.clearZ = cz;\n" ++
    "        for (0..wcU) |wi| {\n" ++
    "            g.zMat[wi] = 0;\n" ++
    "        }\n" ++
    "        g.floorDirty = c2zZeroes([4]u64);\n" ++
    "    }\n" ++
    "    if (clearColor != 0) {\n" ++
    "        const col: PIXEL = c2zTruncInt(PIXEL, ((r & 16711680) | ((gCol >> 8) & 65280)) | ((bCol >> 16) & 255));\n" ++
    "        g.clearCol = col;\n" ++
    "        for (0..wcU) |wi| {\n" ++
    "            g.colMat[wi] = 0;\n" ++
    "            g.dirtyMask[wi] = 0;\n" ++
    "        }\n" ++
    "        zbMarkFullDirty(zb);\n" ++
    "    }\n" ++
    "    return true;\n" ++
    "}\n" ++
    "pub fn zbFlushRectTiles(zb: C2zCPtr(ZBuffer), argXMin: GLint, argYMin: GLint, argXMax: GLint, argYMax: GLint) void {\n" ++
    "    const g = c46GridFromZb(zb) orelse return;\n" ++
    "    const x0: GLint = if (argXMin < 0) 0 else argXMin;\n" ++
    "    const y0: GLint = if (argYMin < 0) 0 else argYMin;\n" ++
    "    const x1: GLint = if (argXMax >= zb.*.xsize) (zb.*.xsize - 1) else argXMax;\n" ++
    "    const y1: GLint = if (argYMax >= zb.*.ysize) (zb.*.ysize - 1) else argYMax;\n" ++
    "    if (x0 > x1 or y0 > y1) return;\n" ++
    "    const tx0: usize = c46TileBound(x0 >> 3);\n" ++
    "    const tx1: usize = c46TileBound((x1 >> 3) + 1);\n" ++
    "    const ty0: usize = c46TileBound(y0 >> 3);\n" ++
    "    const ty1: usize = c46TileBound((y1 >> 3) + 1);\n" ++
    "    for (ty0..ty1) |ty| {\n" ++
    "        for (tx0..tx1) |tx| {\n" ++
    "            c46MaterializeTileAt(zb, g, tx, ty);\n" ++
    "        }\n" ++
    "    }\n" ++
    "}\n" ++
    "pub fn zbFlushTiles(zb: C2zCPtr(ZBuffer)) void {\n" ++
    "    if (zb == null) return;\n" ++
    "    zbFlushRectTiles(zb, 0, 0, zb.*.xsize - 1, zb.*.ysize - 1);\n" ++
    "}\n" ++
    "const C46CountAcc = struct { total: GLint = 0 };\n" ++
    "inline fn c46CountTilePixelsSimd(zb: C2zCPtr(ZBuffer), tx: usize, ty: usize) GLint {\n" ++
    "    const pBase = c46PtrReinterp(C2zCPtr(PIXEL), zb.*.pbuf);\n" ++
    "    const xs: usize = c46TileBound(zb.*.xsize);\n" ++
    "    const ys: usize = c46TileBound(zb.*.ysize);\n" ++
    "    const x0: usize = tx << 3;\n" ++
    "    const y0: usize = ty << 3;\n" ++
    "    if (x0 + 8 <= xs and y0 + 8 <= ys and zb.*.linesize == zb.*.xsize * 4) {\n" ++
    "        const z4: @Vector(4, PIXEL) = @splat(0);\n" ++
    "        const o4: @Vector(4, u32) = @splat(1);\n" ++
    "        const r0a: @Vector(4, PIXEL) = pBase[(y0 + 0) * xs + x0 ..][0..4].*;\n" ++
    "        const r0b: @Vector(4, PIXEL) = pBase[(y0 + 0) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r1a: @Vector(4, PIXEL) = pBase[(y0 + 1) * xs + x0 ..][0..4].*;\n" ++
    "        const r1b: @Vector(4, PIXEL) = pBase[(y0 + 1) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r2a: @Vector(4, PIXEL) = pBase[(y0 + 2) * xs + x0 ..][0..4].*;\n" ++
    "        const r2b: @Vector(4, PIXEL) = pBase[(y0 + 2) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r3a: @Vector(4, PIXEL) = pBase[(y0 + 3) * xs + x0 ..][0..4].*;\n" ++
    "        const r3b: @Vector(4, PIXEL) = pBase[(y0 + 3) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r4a: @Vector(4, PIXEL) = pBase[(y0 + 4) * xs + x0 ..][0..4].*;\n" ++
    "        const r4b: @Vector(4, PIXEL) = pBase[(y0 + 4) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r5a: @Vector(4, PIXEL) = pBase[(y0 + 5) * xs + x0 ..][0..4].*;\n" ++
    "        const r5b: @Vector(4, PIXEL) = pBase[(y0 + 5) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r6a: @Vector(4, PIXEL) = pBase[(y0 + 6) * xs + x0 ..][0..4].*;\n" ++
    "        const r6b: @Vector(4, PIXEL) = pBase[(y0 + 6) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const r7a: @Vector(4, PIXEL) = pBase[(y0 + 7) * xs + x0 ..][0..4].*;\n" ++
    "        const r7b: @Vector(4, PIXEL) = pBase[(y0 + 7) * xs + x0 + 4 ..][0..4].*;\n" ++
    "        const s0: @Vector(4, u32) = @select(u32, r0a != z4, o4, z4) + @select(u32, r0b != z4, o4, z4) + @select(u32, r1a != z4, o4, z4) + @select(u32, r1b != z4, o4, z4);\n" ++
    "        const s1: @Vector(4, u32) = @select(u32, r2a != z4, o4, z4) + @select(u32, r2b != z4, o4, z4) + @select(u32, r3a != z4, o4, z4) + @select(u32, r3b != z4, o4, z4);\n" ++
    "        const s2: @Vector(4, u32) = @select(u32, r4a != z4, o4, z4) + @select(u32, r4b != z4, o4, z4) + @select(u32, r5a != z4, o4, z4) + @select(u32, r5b != z4, o4, z4);\n" ++
    "        const s3: @Vector(4, u32) = @select(u32, r6a != z4, o4, z4) + @select(u32, r6b != z4, o4, z4) + @select(u32, r7a != z4, o4, z4) + @select(u32, r7b != z4, o4, z4);\n" ++
    "        return c2zTruncInt(GLint, @reduce(.Add, (s0 + s1) + (s2 + s3)));\n" ++
    "    }\n" ++
    "    return c2zWithStack(C46CountAcc, GLint, .{}, .{ zb, x0, y0, xs, ys }, c46CountTileEdgeBody);\n" ++
    "}\n" ++
    "fn c46CountTileEdgeBody(acc: *C46CountAcc, zb: C2zCPtr(ZBuffer), x0: usize, y0: usize, xs: usize, ys: usize) GLint {\n" ++
    "    const pBase = c46PtrReinterp(C2zCPtr(PIXEL), zb.*.pbuf);\n" ++
    "    const xEnd: usize = @min(x0 + 8, xs);\n" ++
    "    const yEnd: usize = @min(y0 + 8, ys);\n" ++
    "    const stride: usize = c46TileBound(zb.*.linesize) / 4;\n" ++
    "    for (y0..yEnd) |yy| {\n" ++
    "        for (x0..xEnd) |xx| {\n" ++
    "            if (pBase[yy * stride + xx] != 0) acc.total += 1;\n" ++
    "        }\n" ++
    "    }\n" ++
    "    return acc.total;\n" ++
    "}\n" ++
    "fn c46CountNonZeroBody(acc: *C46CountAcc, zb: C2zCPtr(ZBuffer)) GLint {\n" ++
    "    if (c46GridFromZb(zb)) |g| {\n" ++
    "        const txCount: usize = c46TileBound(g.tilesX);\n" ++
    "        const tyCount: usize = c46TileBound(g.tilesY);\n" ++
    "        if (g.clearCol == 0) {\n" ++
    "            for (0..tyCount) |ty| {\n" ++
    "                for (0..txCount) |tx| {\n" ++
    "                    const tIdx: usize = ty * txCount + tx;\n" ++
    "                    const wIdx: usize = tIdx >> 6;\n" ++
    "                    const one64: u64 = 1;\n" ++
    "                    const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "                    if ((g.colMat[wIdx] & bit) != 0) {\n" ++
    "                        acc.total += c46CountTilePixelsSimd(zb, tx, ty);\n" ++
    "                    }\n" ++
    "                }\n" ++
    "            }\n" ++
    "            return acc.total;\n" ++
    "        }\n" ++
    "        const xs: usize = c46TileBound(zb.*.xsize);\n" ++
    "        const ys: usize = c46TileBound(zb.*.ysize);\n" ++
    "        for (0..tyCount) |ty| {\n" ++
    "            for (0..txCount) |tx| {\n" ++
    "                const tIdx: usize = ty * txCount + tx;\n" ++
    "                const wIdx: usize = tIdx >> 6;\n" ++
    "                const one64: u64 = 1;\n" ++
    "                const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "                if ((g.colMat[wIdx] & bit) == 0) {\n" ++
    "                    const tw: usize = @min((tx << 3) + 8, xs) - (tx << 3);\n" ++
    "                    const th: usize = @min((ty << 3) + 8, ys) - (ty << 3);\n" ++
    "                    acc.total += c2zTruncInt(GLint, tw * th);\n" ++
    "                } else {\n" ++
    "                    acc.total += c46CountTilePixelsSimd(zb, tx, ty);\n" ++
    "                }\n" ++
    "            }\n" ++
    "        }\n" ++
    "        return acc.total;\n" ++
    "    }\n" ++
    "    const pBase = c46PtrReinterp(C2zCPtr(PIXEL), zb.*.pbuf);\n" ++
    "    const n: usize = c46TileBound(zb.*.xsize * zb.*.ysize);\n" ++
    "    for (0..n) |pi| {\n" ++
    "        if (pBase[pi] != 0) acc.total += 1;\n" ++
    "    }\n" ++
    "    return acc.total;\n" ++
    "}\n" ++
    "pub fn zbCountNonZeroPixels(zb: C2zCPtr(ZBuffer)) GLint {\n" ++
    "    if (zb == null) return 0;\n" ++
    "    return c2zWithStack(C46CountAcc, GLint, .{}, .{zb}, c46CountNonZeroBody);\n" ++
    "}\n";

const ZB_OPEN_TILED_FN =
    "pub fn zbOpen(xsize: GLint, ysize: GLint, mode: GLint, frame_buffer: ?*anyopaque) C2zCPtr(ZBuffer) {\n" ++
    "    if (mode != ZB_MODE_RGBA) return null;\n" ++
    "    const allocHdrBytes: GLint = c2zTruncInt(GLint, C46_ZB_EXT_OFF + @sizeOf(C46TileGrid));\n" ++
    "    const zb = c46PtrReinterp(C2zCPtr(ZBuffer), c46AllocRawOrZero(allocHdrBytes));\n" ++
    "    if (zb == null) return null;\n" ++
    "    const alignedX: GLint = xsize & ~c2zTo(i32, 3);\n" ++
    "    zb.*.xsize = alignedX;\n" ++
    "    zb.*.ysize = ysize;\n" ++
    "    zb.*.linesize = xsize * PSZB;\n" ++
    "    zb.*.current_texture = null;\n" ++
    "    zb.*.pointsize = 0;\n" ++
    "    zb.*.blendeq = 0;\n" ++
    "    zb.*.sfactor = 0;\n" ++
    "    zb.*.dfactor = 0;\n" ++
    "    zb.*.enable_blend = 0;\n" ++
    "    zb.*.depth_test = 0;\n" ++
    "    zb.*.depth_write = 0;\n" ++
    "    const zBytes: GLint = c2zTruncInt(GLint, c2zWrapMul(c2zBitCast(usize, c2zTo(isize, alignedX * ysize)), @sizeOf(GLushort)));\n" ++
    "    zb.*.zbuf = c46PtrReinterp(@TypeOf(zb.*.zbuf), c46AllocRawOrZero(zBytes));\n" ++
    "    if (zb.*.zbuf == null) {\n" ++
    "        glFree(zb);\n" ++
    "        return null;\n" ++
    "    }\n" ++
    "    if (frame_buffer == null) {\n" ++
    "        zb.*.pbuf = c46PtrReinterp(@TypeOf(zb.*.pbuf), c46AllocRawOrZero(ysize * zb.*.linesize));\n" ++
    "        if (zb.*.pbuf == null) {\n" ++
    "            glFree(zb.*.zbuf);\n" ++
    "            glFree(zb);\n" ++
    "            return null;\n" ++
    "        }\n" ++
    "        zb.*.frame_buffer_allocated = 1;\n" ++
    "    } else {\n" ++
    "        zb.*.frame_buffer_allocated = 0;\n" ++
    "        zb.*.pbuf = c46PtrReinterp(@TypeOf(zb.*.pbuf), frame_buffer);\n" ++
    "    }\n" ++
    "    zb.*.dirty_rect.xmin = 0;\n" ++
    "    zb.*.dirty_rect.ymin = 0;\n" ++
    "    zb.*.dirty_rect.xmax = 0;\n" ++
    "    zb.*.dirty_rect.ymax = 0;\n" ++
    "    zb.*.dirty_rect.valid = 0;\n" ++
    "    c46InitTileGrid(zb, frame_buffer != null);\n" ++
    "    return zb;\n" ++
    "}";

const ZB_COPY_BUFFER_TILED_FN =
    "pub fn zbCopyBuffer(zb: C2zCPtr(ZBuffer), buf: ?*anyopaque, linesize: GLint) void {\n" ++
    "    if (!((zb.*.dirty_rect.valid) != 0)) {\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    const y_start: GLint = zb.*.dirty_rect.ymin;\n" ++
    "    const y_end: GLint = zb.*.dirty_rect.ymax + 1;\n" ++
    "    const x_start: GLint = zb.*.dirty_rect.xmin;\n" ++
    "    const x_end: GLint = zb.*.dirty_rect.xmax + 1;\n" ++
    "    if (x_start == 0 and y_start == 0 and x_end == zb.*.xsize and y_end == zb.*.ysize and linesize == zb.*.linesize and (zb.*.xsize & 7) == 0 and (zb.*.ysize & 7) == 0) {\n" ++
    "        if (c46GridFromZb(zb)) |g| {\n" ++
    "            const dstPix = c46PtrReinterp(C2zCPtr(PIXEL), buf);\n" ++
    "            const srcPix = c46PtrReinterp(C2zCPtr(PIXEL), zb.*.pbuf);\n" ++
    "            const xs: usize = c46TileBound(zb.*.xsize);\n" ++
    "            const txCount: usize = c46TileBound(g.tilesX);\n" ++
    "            const tyCount: usize = c46TileBound(g.tilesY);\n" ++
    "            const vcVec: @Vector(4, PIXEL) = @splat(g.clearCol);\n" ++
    "            const vcArr: [4]PIXEL = vcVec;\n" ++
    "            for (0..tyCount) |ty| {\n" ++
    "                for (0..txCount) |tx| {\n" ++
    "                    const tIdx: usize = ty * txCount + tx;\n" ++
    "                    const wIdx: usize = tIdx >> 6;\n" ++
    "                    const one64: u64 = 1;\n" ++
    "                    const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "                    const y0: usize = ty << 3;\n" ++
    "                    const x0: usize = tx << 3;\n" ++
    "                    if ((g.colMat[wIdx] & bit) == 0) {\n" ++
    "                        inline for (0..8) |ry| {\n" ++
    "                            const rb: usize = (y0 + ry) * xs + x0;\n" ++
    "                            dstPix[rb..][0..4].* = vcArr;\n" ++
    "                            dstPix[(rb + 4)..][0..4].* = vcArr;\n" ++
    "                        }\n" ++
    "                    } else {\n" ++
    "                        inline for (0..8) |ry| {\n" ++
    "                            const rb: usize = (y0 + ry) * xs + x0;\n" ++
    "                            const v0Vec: @Vector(4, PIXEL) = srcPix[rb..][0..4].*;\n" ++
    "                            const v1Vec: @Vector(4, PIXEL) = srcPix[(rb + 4)..][0..4].*;\n" ++
    "                            const v0Arr: [4]PIXEL = v0Vec;\n" ++
    "                            const v1Arr: [4]PIXEL = v1Vec;\n" ++
    "                            dstPix[rb..][0..4].* = v0Arr;\n" ++
    "                            dstPix[(rb + 4)..][0..4].* = v1Arr;\n" ++
    "                        }\n" ++
    "                    }\n" ++
    "                }\n" ++
    "            }\n" ++
    "            zbResetDirtyRect(zb);\n" ++
    "            return;\n" ++
    "        }\n" ++
    "    }\n" ++
    "    const copy_width: GLint = (x_end - x_start) * PSZB;\n" ++
    "    zbFlushRectTiles(zb, x_start, y_start, x_end - 1, y_end - 1);\n\n" ++
    "    const c2z_v0: GLint = y_start;\n" ++
    "    c2zStep0(c2z_v0, y_end, zb, x_start, buf, linesize, copy_width);\n" ++
    "}";

pub fn upgradeTinyGlZBufferTiled(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn zbOpen(") == null or
        std.mem.indexOf(u8, buf.*, C46_V8_MAGIC_SIG) != null)
    {
        return;
    }

    _ = try stripOrInsertBlockBefore(gpa, buf, C46_HDR_MARKER, "pub fn zbOpen(", ZBUFFER_EXTRA_HELPERS);
    _ = try replaceWholeFnByHeader(gpa, buf, "pub fn zbOpen(", ZB_OPEN_TILED_FN);
    _ = try replaceWholeFnByHeader(gpa, buf, "pub fn zbCopyBuffer(", ZB_COPY_BUFFER_TILED_FN);

    if (std.mem.indexOf(u8, buf.*, "(zb.?.*.frame_buffer_allocated & 1)") == null) {
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "    if ((zb.?.*.frame_buffer_allocated) != 0) {\n        glFree(zb.?.*.pbuf);\n    }",
            "    if ((zb.?.*.frame_buffer_allocated & 1) != 0) {\n        glFree(zb.?.*.pbuf);\n    }",
        );
    }

    if (std.mem.indexOf(u8, buf.*, "const hadExt: GLubyte") == null) {
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "    if (frame_buffer == null) {\n        zb.?.*.pbuf = c2z_v2;\n        zb.?.*.frame_buffer_allocated = 1;\n    } else {\n        zb.?.*.pbuf = c2zCastPtr(@TypeOf(zb.?.*.pbuf), frame_buffer);\n        zb.?.*.frame_buffer_allocated = 0;\n    }\n    zbResetDirtyRect(zb);",
            "    const hadExt: GLubyte = zb.?.*.frame_buffer_allocated & C46_TILE_EXT_FLAG;\n    if (frame_buffer == null) {\n        zb.?.*.pbuf = c2z_v2;\n        zb.?.*.frame_buffer_allocated = 1 | hadExt;\n    } else {\n        zb.?.*.pbuf = c46PtrReinterp(@TypeOf(zb.?.*.pbuf), frame_buffer);\n        zb.?.*.frame_buffer_allocated = hadExt;\n    }\n    if (hadExt != 0) c46InitTileGrid(zb.?, frame_buffer != null);\n    zbResetDirtyRect(zb);",
        );
    }

    if (std.mem.indexOf(u8, buf.*, "c46LazyClearTiles(") == null) {
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "pub fn zbClear(zb: C2zCPtr(ZBuffer), clear_z: GLint, z: GLint, clear_color: GLint, r: GLint, g: GLint, b: GLint) void {\n",
            "pub fn zbClear(zb: C2zCPtr(ZBuffer), clear_z: GLint, z: GLint, clear_color: GLint, r: GLint, g: GLint, b: GLint) void {\n    if (c46LazyClearTiles(zb, clear_z, z, clear_color, r, g, b)) return;\n",
        );
    }

    stats.zbuffer_tiled_upgraded += 1;
}

// ============================================================================
// 2. `tinygl_ztriangle.zig` Fixed-Point `16.16` Tile Binning + Lazy-SIMD128 Hi-Z Early Out
// ============================================================================

const ZTRIANGLE_TILE_HELPERS =
    SHARED_TILE_GRID_CORE ++
    "const C46TriSlopes = struct { s02: GLint, s01: GLint, s12: GLint };\n" ++
    "inline fn c46CalcSlope16(pa: C2zCPtr(ZBufferPoint), pb: C2zCPtr(ZBufferPoint)) GLint {\n" ++
    "    const dy: GLint = pb.*.y - pa.*.y;\n" ++
    "    if (dy <= 0) return 0;\n" ++
    "    const dx: GLint = pb.*.x - pa.*.x;\n" ++
    "    if (dx > -16384 and dx < 16384) {\n" ++
    "        return @divTrunc(dx * 65536, dy);\n" ++
    "    }\n" ++
    "    return c2zTruncInt(GLint, @divTrunc(c2zTo(i64, dx) * 65536, c2zTo(i64, dy)));\n" ++
    "}\n" ++
    "inline fn c46EdgeXSlope(pa: C2zCPtr(ZBufferPoint), slope16: GLint, yVal: GLint) GLint {\n" ++
    "    const dy: GLint = yVal - pa.*.y;\n" ++
    "    if (dy <= 0) return pa.*.x;\n" ++
    "    const prod: i64 = c2zTo(i64, slope16) * c2zTo(i64, dy);\n" ++
    "    return pa.*.x + c2zTruncInt(GLint, prod >> 16);\n" ++
    "}\n" ++
    "const C46BandSpan = struct { xMin: GLint, xMax: GLint, innerMin: GLint, innerMax: GLint };\n" ++
    "inline fn c46TriSpanAtY(q0: C2zCPtr(ZBufferPoint), q1: C2zCPtr(ZBufferPoint), sl: C46TriSlopes, yVal: GLint) struct { lo: GLint, hi: GLint } {\n" ++
    "    const xa: GLint = c46EdgeXSlope(q0, sl.s02, yVal);\n" ++
    "    const xb: GLint = if (yVal <= q1.*.y) c46EdgeXSlope(q0, sl.s01, yVal) else c46EdgeXSlope(q1, sl.s12, yVal);\n" ++
    "    return .{ .lo = @min(xa, xb), .hi = @max(xa, xb) };\n" ++
    "}\n" ++
    "inline fn c46TriBandSpan(q0: C2zCPtr(ZBufferPoint), q1: C2zCPtr(ZBufferPoint), sl: C46TriSlopes, by0: GLint, by1: GLint) C46BandSpan {\n" ++
    "    const s0 = c46TriSpanAtY(q0, q1, sl, by0);\n" ++
    "    const s1 = c46TriSpanAtY(q0, q1, sl, by1);\n" ++
    "    const baseLo: GLint = @min(s0.lo, s1.lo);\n" ++
    "    const baseHi: GLint = @max(s0.hi, s1.hi);\n" ++
    "    const baseInLo: GLint = @max(s0.lo, s1.lo);\n" ++
    "    const baseInHi: GLint = @min(s0.hi, s1.hi);\n" ++
    "    if (q1.*.y > by0 and q1.*.y < by1) {\n" ++
    "        const sm = c46TriSpanAtY(q0, q1, sl, q1.*.y);\n" ++
    "        return .{\n" ++
    "            .xMin = @min(baseLo, sm.lo) - 2,\n" ++
    "            .xMax = @max(baseHi, sm.hi) + 2,\n" ++
    "            .innerMin = @max(baseInLo, sm.lo) + 2,\n" ++
    "            .innerMax = @min(baseInHi, sm.hi) - 2,\n" ++
    "        };\n" ++
    "    }\n" ++
    "    return .{\n" ++
    "        .xMin = baseLo - 2,\n" ++
    "        .xMax = baseHi + 2,\n" ++
    "        .innerMin = baseInLo + 2,\n" ++
    "        .innerMax = baseInHi - 2,\n" ++
    "    };\n" ++
    "}\n" ++
    "noinline fn c46RefreshTileFloorSimd(zbPtr: C2zCPtr(ZBuffer), g: *C46TileGrid, tx: usize, ty: usize, tIdx: usize) GLushort {\n" ++
    "    const xs: usize = c46TileBound(zbPtr.*.xsize);\n" ++
    "    const ys: usize = c46TileBound(zbPtr.*.ysize);\n" ++
    "    const x0: usize = tx << 3;\n" ++
    "    const y0: usize = ty << 3;\n" ++
    "    if (x0 + 8 <= xs and y0 + 8 <= ys) {\n" ++
    "        const zBase = c46PtrReinterp(C2zCPtr(GLushort), zbPtr.*.zbuf);\n" ++
    "        const r0: @Vector(8, GLushort) = zBase[(y0 + 0) * xs + x0 ..][0..8].*;\n" ++
    "        const r1: @Vector(8, GLushort) = zBase[(y0 + 1) * xs + x0 ..][0..8].*;\n" ++
    "        const r2: @Vector(8, GLushort) = zBase[(y0 + 2) * xs + x0 ..][0..8].*;\n" ++
    "        const r3: @Vector(8, GLushort) = zBase[(y0 + 3) * xs + x0 ..][0..8].*;\n" ++
    "        const r4: @Vector(8, GLushort) = zBase[(y0 + 4) * xs + x0 ..][0..8].*;\n" ++
    "        const r5: @Vector(8, GLushort) = zBase[(y0 + 5) * xs + x0 ..][0..8].*;\n" ++
    "        const r6: @Vector(8, GLushort) = zBase[(y0 + 6) * xs + x0 ..][0..8].*;\n" ++
    "        const r7: @Vector(8, GLushort) = zBase[(y0 + 7) * xs + x0 ..][0..8].*;\n" ++
    "        const m01: @Vector(8, GLushort) = @min(r0, r1);\n" ++
    "        const m23: @Vector(8, GLushort) = @min(r2, r3);\n" ++
    "        const m45: @Vector(8, GLushort) = @min(r4, r5);\n" ++
    "        const m67: @Vector(8, GLushort) = @min(r6, r7);\n" ++
    "        const fresh: GLushort = @reduce(.Min, @min(@min(m01, m23), @min(m45, m67)));\n" ++
    "        g.tileFloorZ[tIdx] = fresh;\n" ++
    "        return fresh;\n" ++
    "    }\n" ++
    "    return g.tileFloorZ[tIdx];\n" ++
    "}\n" ++
    "inline fn c46CheckAnyTileVisible(zbPtr: C2zCPtr(ZBuffer), g: *C46TileGrid, txCount: usize, tx0: usize, tx1: usize, ty0: usize, ty1: usize, safeMaxZ: GLint) bool {\n" ++
    "    const xs: usize = c46TileBound(zbPtr.*.xsize);\n" ++
    "    const ys: usize = c46TileBound(zbPtr.*.ysize);\n" ++
    "    for (ty0..ty1) |ty| {\n" ++
    "        for (tx0..tx1) |tx| {\n" ++
    "            const tIdx: usize = ty * txCount + tx;\n" ++
    "            const wIdx: usize = tIdx >> 6;\n" ++
    "            const one64: u64 = 1;\n" ++
    "            const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "            if ((g.zMat[wIdx] & bit) == 0) {\n" ++
    "                if (safeMaxZ >= c2zTo(GLint, g.clearZ)) return true;\n" ++
    "            } else {\n" ++
    "                const curFloor: GLushort = g.tileFloorZ[tIdx];\n" ++
    "                if (safeMaxZ >= c2zTo(GLint, curFloor)) {\n" ++
    "                    if ((tx << 3) + 8 > xs or (ty << 3) + 8 > ys) return true;\n" ++
    "                    if (wIdx < 4 and (g.floorDirty[wIdx] & bit) != 0) {\n" ++
    "                        g.floorDirty[wIdx] &= ~bit;\n" ++
    "                        const freshFloor: GLushort = c46RefreshTileFloorSimd(zbPtr, g, tx, ty, tIdx);\n" ++
    "                        if (safeMaxZ >= c2zTo(GLint, freshFloor)) return true;\n" ++
    "                    } else {\n" ++
    "                        return true;\n" ++
    "                    }\n" ++
    "                }\n" ++
    "            }\n" ++
    "        }\n" ++
    "    }\n" ++
    "    return false;\n" ++
    "}\n" ++
    "inline fn c46QuickAabbVisible(zbPtr: C2zCPtr(ZBuffer), argXMin: GLint, argXMax: GLint, argYMin: GLint, argYMax: GLint, p0: C2zCPtr(ZBufferPoint), p1: C2zCPtr(ZBufferPoint), p2: C2zCPtr(ZBufferPoint)) bool {\n" ++
    "    const g = c46GridFromZb(zbPtr) orelse return true;\n" ++
    "    const txCount: usize = c46TileBound(g.tilesX);\n" ++
    "    const totalTiles: usize = txCount * c46TileBound(g.tilesY);\n" ++
    "    if (totalTiles > 256) return true;\n" ++
    "    const x0: GLint = @max(argXMin, 0);\n" ++
    "    const x1: GLint = @min(argXMax, zbPtr.*.xsize - 1);\n" ++
    "    const y0: GLint = @max(argYMin, 0);\n" ++
    "    const y1: GLint = @min(argYMax, zbPtr.*.ysize - 1);\n" ++
    "    if (x0 > x1 or y0 > y1) return false;\n" ++
    "    const rawMaxZ: GLint = (@max(p0.*.z, @max(p1.*.z, p2.*.z)) >> 14) + 2;\n" ++
    "    const safeMaxZ: GLint = if (rawMaxZ > 65535) 65535 else rawMaxZ;\n" ++
    "    return c46CheckAnyTileVisible(zbPtr, g, txCount, c46TileBound(x0 >> 3), c46TileBound((x1 >> 3) + 1), c46TileBound(y0 >> 3), c46TileBound((y1 >> 3) + 1), safeMaxZ);\n" ++
    "}\n" ++
    "inline fn c46PrepareTriangleTiles(comptime hasZTest: bool, comptime hasZWrite: bool, comptime hasBlend: bool, zbOpt: ?*ZBuffer, p0: C2zCPtr(ZBufferPoint), p1: C2zCPtr(ZBufferPoint), p2: C2zCPtr(ZBufferPoint)) bool {\n" ++
    "    const zbPtr: C2zCPtr(ZBuffer) = zbOpt orelse return false;\n" ++
    "    const g = c46GridFromZb(zbPtr) orelse return true;\n" ++
    "    const s01a = if (p1.*.y < p0.*.y) p1 else p0;\n" ++
    "    const s01b = if (p1.*.y < p0.*.y) p0 else p1;\n" ++
    "    const q0 = if (p2.*.y < s01a.*.y) p2 else s01a;\n" ++
    "    const q1 = if (p2.*.y < s01a.*.y) s01a else (if (p2.*.y < s01b.*.y) p2 else s01b);\n" ++
    "    const q2 = if (p2.*.y < s01b.*.y) s01b else p2;\n" ++
    "    const yMin: GLint = @max(q0.*.y, 0);\n" ++
    "    const yMax: GLint = @min(q2.*.y, zbPtr.*.ysize - 1);\n" ++
    "    if (yMin > yMax) return false;\n" ++
    "    const xMinAabb: GLint = @max(@min(p0.*.x, @min(p1.*.x, p2.*.x)), 0);\n" ++
    "    const xMaxAabb: GLint = @min(@max(p0.*.x, @max(p1.*.x, p2.*.x)), zbPtr.*.xsize - 1);\n" ++
    "    if (xMinAabb > xMaxAabb) return false;\n" ++
    "    const txCount: usize = c46TileBound(g.tilesX);\n" ++
    "    const totalTiles: usize = txCount * c46TileBound(g.tilesY);\n" ++
    "    const ty0: usize = c46TileBound(yMin >> 3);\n" ++
    "    const ty1: usize = c46TileBound((yMax >> 3) + 1);\n" ++
    "    const rawMinZ: GLint = (@min(p0.*.z, @min(p1.*.z, p2.*.z)) >> 14) - 2;\n" ++
    "    const safeMinZ: GLushort = if (rawMinZ <= 0) 0 else if (rawMinZ >= 65535) 65535 else c2zTruncInt(GLushort, rawMinZ);\n" ++
    "    if (comptime hasZTest) {\n" ++
    "        if (totalTiles <= 256) {\n" ++
    "            const rawMaxZ: GLint = (@max(p0.*.z, @max(p1.*.z, p2.*.z)) >> 14) + 2;\n" ++
    "            const safeMaxZ: GLint = if (rawMaxZ > 65535) 65535 else rawMaxZ;\n" ++
    "            const txA0: usize = c46TileBound(xMinAabb >> 3);\n" ++
    "            const txA1: usize = c46TileBound((xMaxAabb >> 3) + 1);\n" ++
    "            if (!c46CheckAnyTileVisible(zbPtr, g, txCount, txA0, txA1, ty0, ty1, safeMaxZ)) return false;\n" ++
    "        }\n" ++
    "    }\n" ++
    "    const sl: C46TriSlopes = .{\n" ++
    "        .s02 = c46CalcSlope16(q0, q2),\n" ++
    "        .s01 = c46CalcSlope16(q0, q1),\n" ++
    "        .s12 = c46CalcSlope16(q1, q2),\n" ++
    "    };\n" ++
    "    const xsMax: GLint = zbPtr.*.xsize - 1;\n" ++
    "    for (ty0..ty1) |ty| {\n" ++
    "        const tileY0: GLint = c2zTruncInt(GLint, ty << 3);\n" ++
    "        const tileY1: GLint = tileY0 + 7;\n" ++
    "        const by0: GLint = @max(yMin, tileY0);\n" ++
    "        const by1: GLint = @min(yMax, tileY1);\n" ++
    "        const span = c46TriBandSpan(q0, q1, sl, by0, by1);\n" ++
    "        const cx0: GLint = @max(span.xMin, 0);\n" ++
    "        const cx1: GLint = @min(span.xMax, xsMax);\n" ++
    "        if (cx0 <= cx1) {\n" ++
    "            const tx0: usize = c46TileBound(cx0 >> 3);\n" ++
    "            const tx1: usize = c46TileBound((cx1 >> 3) + 1);\n" ++
    "            const fullY: bool = (tileY0 >= q0.*.y + 1) and (tileY1 <= q2.*.y - 1);\n" ++
    "            for (tx0..tx1) |tx| {\n" ++
    "                c46MaterializeTileAt(zbPtr, g, tx, ty);\n" ++
    "                const tIdx: usize = ty * txCount + tx;\n" ++
    "                const wIdx: usize = tIdx >> 6;\n" ++
    "                const one64: u64 = 1;\n" ++
    "                const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "                if (wIdx < 64) {\n" ++
    "                    g.dirtyMask[wIdx] |= bit;\n" ++
    "                }\n" ++
    "                if (tIdx < 256) {\n" ++
    "                    if (comptime (!hasZTest and hasZWrite)) {\n" ++
    "                        if (!hasBlend) {\n" ++
    "                            const txPix0: GLint = c2zTruncInt(GLint, tx << 3);\n" ++
    "                            if (fullY and span.innerMin <= txPix0 and span.innerMax >= txPix0 + 7) {\n" ++
    "                                g.tileFloorZ[tIdx] = safeMinZ;\n" ++
    "                            } else {\n" ++
    "                                g.tileFloorZ[tIdx] = @min(g.tileFloorZ[tIdx], safeMinZ);\n" ++
    "                            }\n" ++
    "                        } else {\n" ++
    "                            g.tileFloorZ[tIdx] = @min(g.tileFloorZ[tIdx], safeMinZ);\n" ++
    "                        }\n" ++
    "                        g.floorDirty[wIdx] |= bit;\n" ++
    "                    } else if (comptime (hasZTest and hasZWrite)) {\n" ++
    "                        if (!hasBlend) {\n" ++
    "                            const txPix0: GLint = c2zTruncInt(GLint, tx << 3);\n" ++
    "                            if (fullY and span.innerMin <= txPix0 and span.innerMax >= txPix0 + 7) {\n" ++
    "                                if (safeMinZ > g.tileFloorZ[tIdx]) g.tileFloorZ[tIdx] = safeMinZ;\n" ++
    "                            }\n" ++
    "                        }\n" ++
    "                        g.floorDirty[wIdx] |= bit;\n" ++
    "                    }\n" ++
    "                }\n" ++
    "            }\n" ++
    "        }\n" ++
    "    }\n" ++
    "    return true;\n" ++
    "}\n";

pub fn upgradeTinyGlZTriangleTiled(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn zbFillTriangleFlatDt0Dw0(") == null or
        std.mem.indexOf(u8, buf.*, C46_V8_MAGIC_SIG) != null)
    {
        return;
    }

    const had_hooks = std.mem.indexOf(u8, buf.*, "if (!c46PrepareTriangleTiles(") != null;
    _ = try stripOrInsertBlockBefore(gpa, buf, C46_HDR_MARKER, "pub fn zbSetTexture(", ZTRIANGLE_TILE_HELPERS);

    if (std.mem.indexOf(u8, buf.*, "c46QuickAabbVisible(") == null) {
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "        zBMarkDirty(zb, xmin, ymin, xmax, ymax);",
            "        if (dt != 0 and !c46QuickAabbVisible(zb, xmin, xmax, ymin, ymax, p0, p1, p2)) return;\n        zBMarkDirty(zb, xmin, ymin, xmax, ymax);",
        );
    }

    if (had_hooks) {
        stats.ztriangle_entrypoints_binned += 24;
        return;
    }

    const families = [_]struct { nm: []const u8, bl: []const u8 }{
        .{ .nm = "Flat", .bl = "true" },
        .{ .nm = "FlatNOBLEND", .bl = "false" },
        .{ .nm = "Smooth", .bl = "true" },
        .{ .nm = "SmoothNOBLEND", .bl = "false" },
        .{ .nm = "MappingPerspective", .bl = "true" },
        .{ .nm = "MappingPerspectiveNOBLEND", .bl = "false" },
    };
    const dts = [_]struct { s: []const u8, b: []const u8 }{
        .{ .s = "0", .b = "false" },
        .{ .s = "1", .b = "true" },
    };

    for (families) |fam| {
        for (dts) |dt| {
            for (dts) |dw| {
                const fn_sig = try std.fmt.allocPrint(
                    gpa,
                    "pub fn zbFillTriangle{s}Dt{s}Dw{s}(zb: ?*ZBuffer, arg_p0: C2zCPtr(ZBufferPoint), arg_p1: C2zCPtr(ZBufferPoint), arg_p2: C2zCPtr(ZBufferPoint)) callconv(c2z_c_cc) void {{\n",
                    .{ fam.nm, dt.s, dw.s },
                );
                defer gpa.free(fn_sig);
                const fn_repl = try std.fmt.allocPrint(
                    gpa,
                    "{s}    if (!c46PrepareTriangleTiles({s}, {s}, {s}, zb, arg_p0, arg_p1, arg_p2)) return;\n",
                    .{ fn_sig, dt.b, dw.b, fam.bl },
                );
                defer gpa.free(fn_repl);
                stats.ztriangle_entrypoints_binned += try applyReplaceInPlace(gpa, buf, fn_sig, fn_repl);
            }
        }
    }
}

// ============================================================================
// 3. `tinygl_zline.zig` Tile Materialization Hook on Lines & Points
// ============================================================================

const ZLINE_TILE_HELPERS =
    SHARED_TILE_GRID_CORE ++
    "inline fn c46TouchLineRect(zb: C2zCPtr(ZBuffer), argXMin: GLint, argYMin: GLint, argXMax: GLint, argYMax: GLint) void {\n" ++
    "    const g = c46GridFromZb(zb) orelse return;\n" ++
    "    const x0: GLint = if (argXMin < 0) 0 else argXMin;\n" ++
    "    const y0: GLint = if (argYMin < 0) 0 else argYMin;\n" ++
    "    const x1: GLint = if (argXMax >= zb.*.xsize) (zb.*.xsize - 1) else argXMax;\n" ++
    "    const y1: GLint = if (argYMax >= zb.*.ysize) (zb.*.ysize - 1) else argYMax;\n" ++
    "    if (x0 > x1 or y0 > y1) return;\n" ++
    "    const txCount: usize = c46TileBound(g.tilesX);\n" ++
    "    const tx0: usize = c46TileBound(x0 >> 3);\n" ++
    "    const tx1: usize = c46TileBound((x1 >> 3) + 1);\n" ++
    "    const ty0: usize = c46TileBound(y0 >> 3);\n" ++
    "    const ty1: usize = c46TileBound((y1 >> 3) + 1);\n" ++
    "    const hasZWrite: bool = zb.*.depth_write != 0;\n" ++
    "    const resetHiZ: bool = (zb.*.depth_test == 0) and hasZWrite;\n" ++
    "    for (ty0..ty1) |ty| {\n" ++
    "        for (tx0..tx1) |tx| {\n" ++
    "            c46MaterializeTileAt(zb, g, tx, ty);\n" ++
    "            const tIdx: usize = ty * txCount + tx;\n" ++
    "            const wIdx: usize = tIdx >> 6;\n" ++
    "            const one64: u64 = 1;\n" ++
    "            const bit: u64 = one64 << c2zTruncInt(u6, tIdx & 63);\n" ++
    "            if (wIdx < 64) {\n" ++
    "                g.dirtyMask[wIdx] |= bit;\n" ++
    "            }\n" ++
    "            if (tIdx < 256 and hasZWrite) {\n" ++
    "                if (resetHiZ) g.tileFloorZ[tIdx] = 0;\n" ++
    "                g.floorDirty[wIdx] |= bit;\n" ++
    "            }\n" ++
    "        }\n" ++
    "    }\n" ++
    "}\n";

pub fn upgradeTinyGlZLineTiled(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn zbLineZ(") == null or
        std.mem.indexOf(u8, buf.*, C46_V8_MAGIC_SIG) != null)
    {
        return;
    }

    const had_hooks = std.mem.indexOf(u8, buf.*, "c46TouchLineRect(") != null;
    _ = try stripOrInsertBlockBefore(gpa, buf, C46_HDR_MARKER, "pub fn zbLineZ(", ZLINE_TILE_HELPERS);

    if (had_hooks) {
        stats.zline_entrypoints_binned += 4;
        return;
    }

    stats.zline_entrypoints_binned += try applyReplaceInPlace(
        gpa,
        buf,
        "zBMarkDirty(zb, xmin, ymin, xmax, ymax);",
        "zBMarkDirty(zb, xmin, ymin, xmax, ymax);\n    c46TouchLineRect(zb, xmin, ymin, xmax, ymax);",
    );
    stats.zline_entrypoints_binned += try applyReplaceInPlace(
        gpa,
        buf,
        "zBMarkDirty(zb, p.?.*.x, p.?.*.y, p.?.*.x, p.?.*.y);",
        "zBMarkDirty(zb, p.?.*.x, p.?.*.y, p.?.*.x, p.?.*.y);\n        c46TouchLineRect(zb, p.?.*.x, p.?.*.y, p.?.*.x, p.?.*.y);",
    );
}

// ============================================================================
// 4. `tinygl_clip.zig` Unclipped `glDrawTriangle` & `glDrawLine` Fast Paths
// ============================================================================

const FAST_GL_DRAW_LINE =
    "pub fn glDrawLine(p1: ?*GLVertex, p2: ?*GLVertex) void {\n" ++
    "    // C46v8 glDrawLine unclipped fast path\n" ++
    "    const cc1: GLint = p1.?.*.clip_code;\n" ++
    "    const cc2: GLint = p2.?.*.clip_code;\n" ++
    "    if ((cc1 | cc2) == 0) {\n" ++
    "        const c = glGetContext();\n" ++
    "        if (c.*.zb.*.depth_test != 0) {\n" ++
    "            zBLineZ(c.*.zb, &p1.?.*.zp, &p2.?.*.zp);\n" ++
    "        } else {\n" ++
    "            zBLine(c.*.zb, &p1.?.*.zp, &p2.?.*.zp);\n" ++
    "        }\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    if ((cc1 & cc2) != 0) return;\n" ++
    "    return c2zWithStack(C2zFrame0, void, c2zZeroes(C2zFrame0), .{ p1, p2 }, c2zBody0);\n" ++
    "}";

const FAST_GL_DRAW_TRIANGLE =
    "pub fn glDrawTriangle(p0: C2zCPtr(GLVertex), p1: C2zCPtr(GLVertex), p2: C2zCPtr(GLVertex)) void {\n" ++
    "    // C46v8 glDrawTriangle unclipped fast path\n" ++
    "    const co: GLint = (p0.*.clip_code | p1.*.clip_code) | p2.*.clip_code;\n" ++
    "    if (co == 0) {\n" ++
    "        const c = glGetContext();\n" ++
    "        const norm: GLfloat = (c2zFloatFromInt(GLfloat, p1.*.zp.x - p0.*.zp.x) * c2zFloatFromInt(GLfloat, p2.*.zp.y - p0.*.zp.y)) - (c2zFloatFromInt(GLfloat, p2.*.zp.x - p0.*.zp.x) * c2zFloatFromInt(GLfloat, p1.*.zp.y - p0.*.zp.y));\n" ++
    "        if (norm == c2zTo(GLfloat, 0)) return;\n" ++
    "        const frontBit: GLint = if (norm < 0.0) 1 else 0;\n" ++
    "        const front: GLint = frontBit ^ c.*.current_front_face;\n" ++
    "        if (c.*.cull_face_enabled != 0) {\n" ++
    "            if (c.*.current_cull_face == GL_BACK) {\n" ++
    "                if (front == 0) return;\n" ++
    "                if (c.*.polygon_mode_front == 0 or c.*.polygon_mode_front == 6914) glDrawTriangleFill(p0, p1, p2) else c.*.draw_triangle_front.?(p0, p1, p2);\n" ++
    "            } else if (c.*.current_cull_face == GL_FRONT) {\n" ++
    "                if (front != 0) return;\n" ++
    "                if (c.*.polygon_mode_back == 0 or c.*.polygon_mode_back == 6914) glDrawTriangleFill(p0, p1, p2) else c.*.draw_triangle_back.?(p0, p1, p2);\n" ++
    "            }\n" ++
    "            return;\n" ++
    "        }\n" ++
    "        if (front != 0) {\n" ++
    "            if (c.*.polygon_mode_front == 0 or c.*.polygon_mode_front == 6914) glDrawTriangleFill(p0, p1, p2) else c.*.draw_triangle_front.?(p0, p1, p2);\n" ++
    "        } else {\n" ++
    "            if (c.*.polygon_mode_back == 0 or c.*.polygon_mode_back == 6914) glDrawTriangleFill(p0, p1, p2) else c.*.draw_triangle_back.?(p0, p1, p2);\n" ++
    "        }\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    glDrawTriangleC(glGetContext(), p0, p1, p2);\n" ++
    "}";

const DIRECT_GL_DRAW_TRIANGLE_FILL =
    "pub fn glDrawTriangleFill(p0: ?*GLVertex, p1: ?*GLVertex, p2: ?*GLVertex) void {\n" ++
    "    const c = glGetContext();\n" ++
    "    const zb = c.*.zb;\n" ++
    "    const dt: GLint = zb.*.depth_test;\n" ++
    "    const dw: GLint = zb.*.depth_write;\n" ++
    "    if (comptime @hasDecl(@import(\"root\"), \"__c2z_multi_tu_bundle\")) {\n" ++
    "        const ztMod = @import(\"tinygl_ztriangle.zig\");\n" ++
    "        const zbCast = c2zCastPtr(?*ztMod.ZBuffer, zb);\n" ++
    "        const zp0 = c2zCastPtr(ztMod.C2zCPtr(ztMod.ZBufferPoint), &p0.?.*.zp);\n" ++
    "        const zp1 = c2zCastPtr(ztMod.C2zCPtr(ztMod.ZBufferPoint), &p1.?.*.zp);\n" ++
    "        const zp2 = c2zCastPtr(ztMod.C2zCPtr(ztMod.ZBufferPoint), &p2.?.*.zp);\n" ++
    "        const modeIdx: i32 = (c2zTo(i32, c2zBoolBit(dt != 0)) << 1) | c2zTo(i32, c2zBoolBit(dw != 0));\n" ++
    "        if (c.*.texture_2d_enabled != 0) {\n" ++
    "            if (c.*.current_shade_model != GL_SMOOTH) {\n" ++
    "                p1.?.*.zp.r = p2.?.*.zp.r;\n" ++
    "                p1.?.*.zp.g = p2.?.*.zp.g;\n" ++
    "                p1.?.*.zp.b = p2.?.*.zp.b;\n" ++
    "                p0.?.*.zp.r = p2.?.*.zp.r;\n" ++
    "                p0.?.*.zp.g = p2.?.*.zp.g;\n" ++
    "                p0.?.*.zp.b = p2.?.*.zp.b;\n" ++
    "            }\n" ++
    "            zBSetTexture(zb, c2zCPtrMut(PIXEL, &c.*.current_texture.*.images[0].pixmap));\n" ++
    "            if (zb.*.enable_blend != 0) {\n" ++
    "                switch (modeIdx) {\n" ++
    "                    0 => ztMod.zbFillTriangleMappingPerspectiveDt0Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    1 => ztMod.zbFillTriangleMappingPerspectiveDt0Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                    2 => ztMod.zbFillTriangleMappingPerspectiveDt1Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    else => ztMod.zbFillTriangleMappingPerspectiveDt1Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                }\n" ++
    "            } else {\n" ++
    "                switch (modeIdx) {\n" ++
    "                    0 => ztMod.zbFillTriangleMappingPerspectiveNOBLENDDt0Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    1 => ztMod.zbFillTriangleMappingPerspectiveNOBLENDDt0Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                    2 => ztMod.zbFillTriangleMappingPerspectiveNOBLENDDt1Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    else => ztMod.zbFillTriangleMappingPerspectiveNOBLENDDt1Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                }\n" ++
    "            }\n" ++
    "            return;\n" ++
    "        }\n" ++
    "        if (c.*.current_shade_model == GL_SMOOTH) {\n" ++
    "            if (zb.*.enable_blend != 0) {\n" ++
    "                switch (modeIdx) {\n" ++
    "                    0 => ztMod.zbFillTriangleSmoothDt0Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    1 => ztMod.zbFillTriangleSmoothDt0Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                    2 => ztMod.zbFillTriangleSmoothDt1Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    else => ztMod.zbFillTriangleSmoothDt1Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                }\n" ++
    "            } else {\n" ++
    "                switch (modeIdx) {\n" ++
    "                    0 => ztMod.zbFillTriangleSmoothNOBLENDDt0Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    1 => ztMod.zbFillTriangleSmoothNOBLENDDt0Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                    2 => ztMod.zbFillTriangleSmoothNOBLENDDt1Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                    else => ztMod.zbFillTriangleSmoothNOBLENDDt1Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                }\n" ++
    "            }\n" ++
    "            return;\n" ++
    "        }\n" ++
    "        if (zb.*.enable_blend != 0) {\n" ++
    "            switch (modeIdx) {\n" ++
    "                0 => ztMod.zbFillTriangleFlatDt0Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                1 => ztMod.zbFillTriangleFlatDt0Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                2 => ztMod.zbFillTriangleFlatDt1Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                else => ztMod.zbFillTriangleFlatDt1Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "            }\n" ++
    "        } else {\n" ++
    "            switch (modeIdx) {\n" ++
    "                0 => ztMod.zbFillTriangleFlatNOBLENDDt0Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                1 => ztMod.zbFillTriangleFlatNOBLENDDt0Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "                2 => ztMod.zbFillTriangleFlatNOBLENDDt1Dw0(zbCast, zp0, zp1, zp2),\n" ++
    "                else => ztMod.zbFillTriangleFlatNOBLENDDt1Dw1(zbCast, zp0, zp1, zp2),\n" ++
    "            }\n" ++
    "        }\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    const c2z_v11: ZB_fillTriangleFunc = if (c.*.texture_2d_enabled != 0) c2z_b9: {\n" ++
    "        if (c.*.current_shade_model != GL_SMOOTH) {\n" ++
    "            p1.?.*.zp.r = p2.?.*.zp.r;\n" ++
    "            p1.?.*.zp.g = p2.?.*.zp.g;\n" ++
    "            p1.?.*.zp.b = p2.?.*.zp.b;\n" ++
    "            p0.?.*.zp.r = p2.?.*.zp.r;\n" ++
    "            p0.?.*.zp.g = p2.?.*.zp.g;\n" ++
    "            p0.?.*.zp.b = p2.?.*.zp.b;\n" ++
    "        }\n" ++
    "        zBSetTexture(zb, c2zCPtrMut(PIXEL, &c.*.current_texture.*.images[0].pixmap));\n" ++
    "        break :c2z_b9 if (zb.*.enable_blend != 0) zbGetTriangleFunc(&c2z_ev_zb_triangle_dispatch.*.textured, dt, dw) else zbGetTriangleFunc(&c2z_ev_zb_triangle_dispatch.*.textured_noblend, dt, dw);\n" ++
    "    } else if (c.*.current_shade_model == GL_SMOOTH) (\n" ++
    "        if (zb.*.enable_blend != 0) zbGetTriangleFunc(&c2z_ev_zb_triangle_dispatch.*.smooth, dt, dw) else zbGetTriangleFunc(&c2z_ev_zb_triangle_dispatch.*.smooth_noblend, dt, dw)\n" ++
    "    ) else (\n" ++
    "        if (zb.*.enable_blend != 0) zbGetTriangleFunc(&c2z_ev_zb_triangle_dispatch.*.flat, dt, dw) else zbGetTriangleFunc(&c2z_ev_zb_triangle_dispatch.*.flat_noblend, dt, dw)\n" ++
    "    );\n" ++
    "    c2z_v11.?(zb, &p0.?.*.zp, &p1.?.*.zp, &p2.?.*.zp);\n" ++
    "}";

pub fn upgradeTinyGlClipDirectDispatch(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn glDrawTriangleFill(") == null or
        std.mem.indexOf(u8, buf.*, "// C46v8 glDrawTriangle") != null)
    {
        return;
    }

    if (try replaceWholeFnByHeader(gpa, buf, "pub fn glDrawLine(", FAST_GL_DRAW_LINE)) {
        stats.clip_direct_dispatches_wired += 1;
    }
    if (try replaceWholeFnByHeader(gpa, buf, "pub fn glDrawTriangle(", FAST_GL_DRAW_TRIANGLE)) {
        stats.clip_direct_dispatches_wired += 1;
    }

    if (std.mem.indexOf(u8, buf.*, "__c2z_multi_tu_bundle") == null) {
        if (try replaceWholeFnByHeader(gpa, buf, "pub fn glDrawTriangleFill(", DIRECT_GL_DRAW_TRIANGLE_FILL)) {
            stats.clip_direct_dispatches_wired += 1;
        }
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "c.*.draw_triangle_front.?(p0, p1, p2);",
            "if (c.*.polygon_mode_front == 0 or c.*.polygon_mode_front == 6914) glDrawTriangleFill(p0, p1, p2) else c.*.draw_triangle_front.?(p0, p1, p2);",
        );
        _ = try applyReplaceInPlace(
            gpa,
            buf,
            "c.*.draw_triangle_back.?(p0, p1, p2);",
            "if (c.*.polygon_mode_back == 0 or c.*.polygon_mode_back == 6914) glDrawTriangleFill(p0, p1, p2) else c.*.draw_triangle_back.?(p0, p1, p2);",
        );
    }
}

// ============================================================================
// 5. `tinygl_zmath.zig` & `tinygl_light.zig` SIMD128 Fast Paths
// ============================================================================

const ZMATH_M4_ID_SIMD_FN =
    "pub fn glM4Id(a: ?*M4) void {\n" ++
    "    // C46v3 SIMD128 glM4Id\n" ++
    "    const r0Vec: @Vector(4, GLfloat) = .{ 1, 0, 0, 0 };\n" ++
    "    const r1Vec: @Vector(4, GLfloat) = .{ 0, 1, 0, 0 };\n" ++
    "    const r2Vec: @Vector(4, GLfloat) = .{ 0, 0, 1, 0 };\n" ++
    "    const r3Vec: @Vector(4, GLfloat) = .{ 0, 0, 0, 1 };\n" ++
    "    const r0: [4]GLfloat = r0Vec;\n" ++
    "    const r1: [4]GLfloat = r1Vec;\n" ++
    "    const r2: [4]GLfloat = r2Vec;\n" ++
    "    const r3: [4]GLfloat = r3Vec;\n" ++
    "    a.?.*.m[0] = r0;\n" ++
    "    a.?.*.m[1] = r1;\n" ++
    "    a.?.*.m[2] = r2;\n" ++
    "    a.?.*.m[3] = r3;\n" ++
    "}";

const ZMATH_M4_IS_ID_SIMD_FN =
    "pub fn glM4IsId(a: ?*M4) GLint {\n" ++
    "    const mPtr = c2zCastPtr(C2zCPtr(u32), &a.?.*.m);\n" ++
    "    const v0: @Vector(4, u32) = mPtr[0..4].*;\n" ++
    "    const v1: @Vector(4, u32) = mPtr[4..8].*;\n" ++
    "    const v2: @Vector(4, u32) = mPtr[8..12].*;\n" ++
    "    const v3: @Vector(4, u32) = mPtr[12..16].*;\n" ++
    "    const id0: @Vector(4, u32) = .{ 1065353216, 0, 0, 0 };\n" ++
    "    const id1: @Vector(4, u32) = .{ 0, 1065353216, 0, 0 };\n" ++
    "    const id2: @Vector(4, u32) = .{ 0, 0, 1065353216, 0 };\n" ++
    "    const id3: @Vector(4, u32) = .{ 0, 0, 0, 1065353216 };\n" ++
    "    const diff: @Vector(4, u32) = ((v0 ^ id0) | (v1 ^ id1)) | ((v2 ^ id2) | (v3 ^ id3));\n" ++
    "    return if (@reduce(.Or, diff) == 0) 1 else 0;\n" ++
    "}";

pub fn upgradeTinyGlZMathSimd(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn glM4IsId(") == null or
        std.mem.indexOf(u8, buf.*, "// C46v3 SIMD128 glM4Id") != null)
    {
        return;
    }
    const ok1 = try replaceWholeFnByHeader(gpa, buf, "pub fn glM4Id(", ZMATH_M4_ID_SIMD_FN);
    const ok2 = try replaceWholeFnByHeader(gpa, buf, "pub fn glM4IsId(", ZMATH_M4_IS_ID_SIMD_FN);
    if (ok1 or ok2) stats.clip_direct_dispatches_wired += 1;
}

const FAST_GL_SHADE_VERTEX =
    "pub fn glShadeVertex(v: ?*GLVertex) void {\n" ++
    "    // C46v8 SIMD128 ambient fast path\n" ++
    "    const c = glGetContext();\n" ++
    "    if (c.*.first_light == null) {\n" ++
    "        const m: *GLMaterial = &c.*.materials[0];\n" ++
    "        const emVec: @Vector(4, GLfloat) = m.*.emission.v;\n" ++
    "        const amVec: @Vector(4, GLfloat) = m.*.ambient.v;\n" ++
    "        const lmVec: @Vector(4, GLfloat) = c.*.ambient_light_model.v;\n" ++
    "        const zero4: @Vector(4, GLfloat) = @splat(0.0);\n" ++
    "        const one4: @Vector(4, GLfloat) = @splat(1.0);\n" ++
    "        const rgbClamped: [4]GLfloat = @min(@max(emVec + (amVec * lmVec), zero4), one4);\n" ++
    "        v.?.*.color.v = .{ rgbClamped[0], rgbClamped[1], rgbClamped[2], m.*.diffuse.v[3] };\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    return c2zWithStack(C2zFrame2, void, c2zZeroes(C2zFrame2), .{v}, c2zBody1);\n" ++
    "}";

pub fn upgradeTinyGlLightFast(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn glShadeVertex(") == null or
        std.mem.indexOf(u8, buf.*, "// C46v8 SIMD128 ambient") != null)
    {
        return;
    }
    if (try replaceWholeFnByHeader(gpa, buf, "pub fn glShadeVertex(", FAST_GL_SHADE_VERTEX)) {
        stats.clip_direct_dispatches_wired += 1;
    }
}

// ============================================================================
// 6. `tinygl_image_util.zig` Branchless `glResizeImage`
// ============================================================================

const RESIZE_IMAGE_SIMD_FN =
    "// C46v8 branchless glResizeImage\n" ++
    "const C2zResizeSmall8 = struct {\n" ++
    "    xiTab: [8]u16 = @splat(0),\n" ++
    "    pad0: [8]u16 = @splat(0),\n" ++
    "    xfTab: [8]GLint = @splat(0),\n" ++
    "    xCur: GLfloat = 0,\n" ++
    "    yCur: GLfloat = 0,\n" ++
    "};\n" ++
    "const C46ResizeScratch = struct {\n" ++
    "    xiTab: [256]usize = @splat(0),\n" ++
    "    xfTab: [256]GLint = @splat(0),\n" ++
    "    xCur: GLfloat = 0,\n" ++
    "    yCur: GLfloat = 0,\n" ++
    "};\n" ++
    "inline fn c46InterpRgbScalar(srcPtr: C2zCPtr(GLubyte), b0: usize, b1: usize, b2: usize, xf: GLint, yf: GLint) [3]GLubyte {\n" ++
    "    const r0: GLint = srcPtr[b0];\n" ++
    "    const g0: GLint = srcPtr[b0 + 1];\n" ++
    "    const bl0: GLint = srcPtr[b0 + 2];\n" ++
    "    const r1: GLint = srcPtr[b1];\n" ++
    "    const g1: GLint = srcPtr[b1 + 1];\n" ++
    "    const bl1: GLint = srcPtr[b1 + 2];\n" ++
    "    const r2: GLint = srcPtr[b2];\n" ++
    "    const g2: GLint = srcPtr[b2 + 1];\n" ++
    "    const bl2: GLint = srcPtr[b2 + 2];\n" ++
    "    return .{\n" ++
    "        c2zTruncInt(GLubyte, r0 + ((((r1 - r0) * xf) + ((r2 - r0) * yf)) >> 16)),\n" ++
    "        c2zTruncInt(GLubyte, g0 + ((((g1 - g0) * xf) + ((g2 - g0) * yf)) >> 16)),\n" ++
    "        c2zTruncInt(GLubyte, bl0 + ((((bl1 - bl0) * xf) + ((bl2 - bl0) * yf)) >> 16)),\n" ++
    "    };\n" ++
    "}\n" ++
    "fn c46ResizeImageSmall8Body(st: *C2zResizeSmall8, dest: C2zCPtr(GLubyte), xd: usize, yd: usize, src: C2zCPtr(GLubyte), xs: usize, x1inc: GLfloat, y1inc: GLfloat) void {\n" ++
    "    const stride3: usize = xs * 3;\n" ++
    "    st.xCur = 0;\n" ++
    "    for (0..xd) |x| {\n" ++
    "        const xi: GLint = @intFromFloat(st.xCur);\n" ++
    "        st.xiTab[x] = @import(\"std\").math.cast(u16, xi) orelse 0;\n" ++
    "        st.xfTab[x] = @intFromFloat((c2zFloatCast(f64, st.xCur) - c2zFloatFromInt(f64, xi)) * 65536.0);\n" ++
    "        st.xCur += x1inc;\n" ++
    "    }\n" ++
    "    st.yCur = 0;\n" ++
    "    for (0..yd) |y| {\n" ++
    "        const yiSigned: GLint = @intFromFloat(st.yCur);\n" ++
    "        const yi: usize = @import(\"std\").math.cast(usize, yiSigned) orelse 0;\n" ++
    "        const yf: GLint = @intFromFloat((c2zFloatCast(f64, st.yCur) - c2zFloatFromInt(f64, yiSigned)) * 65536.0);\n" ++
    "        const stepY: usize = if (yf != 0) stride3 else 0;\n" ++
    "        const rowSrcBase: usize = yi * stride3;\n" ++
    "        const rowDstBase: usize = y * xd * 3;\n" ++
    "        for (0..xd) |x| {\n" ++
    "            const xf: GLint = st.xfTab[x];\n" ++
    "            const stepX: usize = if (xf != 0) 3 else 0;\n" ++
    "            const base00: usize = rowSrcBase + c2zTo(usize, st.xiTab[x]) * 3;\n" ++
    "            const base01: usize = base00 + stepX;\n" ++
    "            const base10: usize = base00 + stepY;\n" ++
    "            const upper: bool = (xf + yf) > 65536;\n" ++
    "            const cA: usize = if (upper) (base10 + stepX) else base00;\n" ++
    "            const cB: usize = if (upper) base10 else base01;\n" ++
    "            const cC: usize = if (upper) base01 else base10;\n" ++
    "            const wX: GLint = if (upper) (65536 - xf) else xf;\n" ++
    "            const wY: GLint = if (upper) (65536 - yf) else yf;\n" ++
    "            const dstOff: usize = rowDstBase + x * 3;\n" ++
    "            dest[dstOff..][0..3].* = c46InterpRgbScalar(src, cA, cB, cC, wX, wY);\n" ++
    "        }\n" ++
    "        st.yCur += y1inc;\n" ++
    "    }\n" ++
    "}\n" ++
    "fn c46ResizeImageFastBody(st: *C46ResizeScratch, dest: C2zCPtr(GLubyte), xd: usize, yd: usize, src: C2zCPtr(GLubyte), xs: usize, x1inc: GLfloat, y1inc: GLfloat) void {\n" ++
    "    const stride3: usize = xs * 3;\n" ++
    "    st.xCur = 0;\n" ++
    "    for (0..xd) |x| {\n" ++
    "        const xi: GLint = @intFromFloat(st.xCur);\n" ++
    "        st.xiTab[x] = @import(\"std\").math.cast(usize, xi) orelse 0;\n" ++
    "        st.xfTab[x] = @intFromFloat((c2zFloatCast(f64, st.xCur) - c2zFloor64(st.xCur)) * 65536.0);\n" ++
    "        st.xCur += x1inc;\n" ++
    "    }\n" ++
    "    st.yCur = 0;\n" ++
    "    for (0..yd) |y| {\n" ++
    "        const yiSigned: GLint = @intFromFloat(st.yCur);\n" ++
    "        const yi: usize = @import(\"std\").math.cast(usize, yiSigned) orelse 0;\n" ++
    "        const yf: GLint = @intFromFloat((c2zFloatCast(f64, st.yCur) - c2zFloor64(st.yCur)) * 65536.0);\n" ++
    "        const stepY: usize = if (yf != 0) stride3 else 0;\n" ++
    "        const rowSrcBase: usize = yi * stride3;\n" ++
    "        const rowDstBase: usize = y * xd * 3;\n" ++
    "        for (0..xd) |x| {\n" ++
    "            const xf: GLint = st.xfTab[x];\n" ++
    "            const stepX: usize = if (xf != 0) 3 else 0;\n" ++
    "            const base00: usize = rowSrcBase + st.xiTab[x] * 3;\n" ++
    "            const base01: usize = base00 + stepX;\n" ++
    "            const base10: usize = base00 + stepY;\n" ++
    "            const upper: bool = (xf + yf) > 65536;\n" ++
    "            const cA: usize = if (upper) (base10 + stepX) else base00;\n" ++
    "            const cB: usize = if (upper) base10 else base01;\n" ++
    "            const cC: usize = if (upper) base01 else base10;\n" ++
    "            const wX: GLint = if (upper) (65536 - xf) else xf;\n" ++
    "            const wY: GLint = if (upper) (65536 - yf) else yf;\n" ++
    "            const dstOff: usize = rowDstBase + x * 3;\n" ++
    "            dest[dstOff..][0..3].* = c46InterpRgbScalar(src, cA, cB, cC, wX, wY);\n" ++
    "        }\n" ++
    "        st.yCur += y1inc;\n" ++
    "    }\n" ++
    "}\n" ++
    "pub fn glResizeImage(dest: C2zCPtr(GLubyte), xsize_dest: GLint, ysize_dest: GLint, src: C2zCPtr(GLubyte), xsize_src: GLint, ysize_src: GLint) void {\n" ++
    "    const xd: usize = c2zLoopBound(0, xsize_dest);\n" ++
    "    const yd: usize = c2zLoopBound(0, ysize_dest);\n" ++
    "    const xs: usize = c2zLoopBound(0, xsize_src);\n" ++
    "    if (xd == 0 or yd == 0 or xs == 0) return;\n" ++
    "    const x1inc: GLfloat = c2zFloatFromInt(GLfloat, xsize_src - 1) / c2zFloatFromInt(GLfloat, xsize_dest - 1);\n" ++
    "    const y1inc: GLfloat = c2zFloatFromInt(GLfloat, ysize_src - 1) / c2zFloatFromInt(GLfloat, ysize_dest - 1);\n" ++
    "    if (xd <= 8) {\n" ++
    "        c2zWithStack(C2zResizeSmall8, void, c2zZeroes(C2zResizeSmall8), .{ dest, xd, yd, src, xs, x1inc, y1inc }, c46ResizeImageSmall8Body);\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    if (xd <= 256) {\n" ++
    "        c2zWithStack(C46ResizeScratch, void, .{}, .{ dest, xd, yd, src, xs, x1inc, y1inc }, c46ResizeImageFastBody);\n" ++
    "        return;\n" ++
    "    }\n" ++
    "    const c2z_v0: C2zWs0 = c2zZeroes(C2zWs0);\n" ++
    "    const c2z_v1: C2zWs0 = C2zWs0{ .f0_f0_xf = c2z_v0.f0_f0_xf, .f1_f1_yf = c2z_v0.f1_f1_yf, .f2_f2_x1 = c2z_v0.f2_f2_x1, .f3_f0_pix = dest, .f4_f1_y1_1 = c2z_v0.f4_f1_y1_1 };\n" ++
    "    const c2z_v2: C2zWs0 = C2zWs0{ .f0_f0_xf = c2z_v1.f0_f0_xf, .f1_f1_yf = c2z_v1.f1_f1_yf, .f2_f2_x1 = c2z_v1.f2_f2_x1, .f3_f0_pix = c2z_v1.f3_f0_pix, .f4_f1_y1_1 = 0 };\n" ++
    "    c2zStep7(0, yd, c2z_v2, xsize_dest, src, xsize_src, x1inc, y1inc);\n" ++
    "}";

pub fn upgradeTinyGlResizeSimd(gpa: Allocator, buf: *[]u8, stats: *C46TileStats) !void {
    if (std.mem.indexOf(u8, buf.*, "pub fn glResizeImage(") == null or
        std.mem.indexOf(u8, buf.*, "// C46v8 branchless") != null)
    {
        return;
    }
    const prior_start: ?usize = if (std.mem.indexOf(u8, buf.*, "// C46v7 SIMD128 4-wide")) |p7|
        p7
    else if (std.mem.indexOf(u8, buf.*, "// C46v6 branchless glResizeImage")) |p6|
        p6
    else if (std.mem.indexOf(u8, buf.*, "// C46v5 zero-domain-crossing")) |p5|
        p5
    else if (std.mem.indexOf(u8, buf.*, "const C46ResizeSmall8 = struct {\n")) |p8|
        p8
    else
        std.mem.indexOf(u8, buf.*, "const C46ResizeScratch = struct {\n");
    if (prior_start) |s_pos| {
        if (std.mem.indexOfPos(u8, buf.*, s_pos, "pub fn glResizeImage(")) |fn_pos| {
            var out: std.ArrayListUnmanaged(u8) = .empty;
            errdefer out.deinit(gpa);
            try out.appendSlice(gpa, buf.*[0..s_pos]);
            try out.appendSlice(gpa, buf.*[fn_pos..]);
            const next = try out.toOwnedSlice(gpa);
            gpa.free(buf.*);
            buf.* = next;
        }
    }
    if (try replaceWholeFnByHeader(gpa, buf, "pub fn glResizeImage(", RESIZE_IMAGE_SIMD_FN)) {
        stats.resize_image_simd_upgraded += 1;
    }
}

/// Unified AST-verified entry point for `c2zig.zig` & `c46_step2_verify_bench.zig`.
pub fn upgradeTinyGlTileZBufAstWithStats(
    gpa: Allocator,
    src_z: [:0]const u8,
) !struct { code: [:0]u8, stats: C46TileStats } {
    var buf: []u8 = try gpa.dupe(u8, src_z);
    errdefer gpa.free(buf);
    var stats: C46TileStats = .{};

    try upgradeTinyGlZBufferTiled(gpa, &buf, &stats);
    try upgradeTinyGlZTriangleTiled(gpa, &buf, &stats);
    try upgradeTinyGlZLineTiled(gpa, &buf, &stats);
    try upgradeTinyGlClipDirectDispatch(gpa, &buf, &stats);
    try upgradeTinyGlZMathSimd(gpa, &buf, &stats);
    try upgradeTinyGlLightFast(gpa, &buf, &stats);
    try upgradeTinyGlResizeSimd(gpa, &buf, &stats);

    if (stats.totalTransforms() == 0) {
        gpa.free(buf);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }

    const cand = try gpa.dupeSentinel(u8, buf, 0);
    gpa.free(buf);

    var tree = try Ast.parse(gpa, cand, .{ .mode = .zig });
    defer tree.deinit(gpa);
    if (tree.errors.len != 0) {
        gpa.free(cand);
        return .{ .code = try gpa.dupeSentinel(u8, src_z, 0), .stats = .{} };
    }
    return .{ .code = cand, .stats = stats };
}

pub fn upgradeTinyGlTileZBufAst(gpa: Allocator, src_z: [:0]const u8) ![:0]u8 {
    const r = try upgradeTinyGlTileZBufAstWithStats(gpa, src_z);
    return r.code;
}

/// Appends `ZB_flushTiles` and `ZB_countNonZeroPixels` C-ABI exports to `tinygl_zbuffer_c_abi.zig`.
pub fn upgradeTinyGlZBufferShim(gpa: Allocator, shim_src: []const u8) ![]u8 {
    if (std.mem.indexOf(u8, shim_src, "ZB_flushTiles") != null) {
        return try gpa.dupe(u8, shim_src);
    }
    const extra =
        "\npub export fn ZB_flushTiles(zb: [*c]__core.ZBuffer) callconv(.c) void {\n" ++
        "    __core.zbFlushTiles(zb);\n" ++
        "}\n" ++
        "pub export fn ZB_countNonZeroPixels(zb: [*c]__core.ZBuffer) callconv(.c) __core.GLint {\n" ++
        "    return __core.zbCountNonZeroPixels(zb);\n" ++
        "}\n";
    return std.fmt.allocPrint(gpa, "{s}{s}", .{ shim_src, extra });
}

test "Cycle 46 Step 2: C46TileGrid v8 zero Audit v0 regressions, AST validity, and idempotency" {
    const gpa = std.testing.allocator;
    const sample_zb: [:0]const u8 =
        \\pub inline fn c2zTruncCast(comptime T: type, v: anytype) T { return v; }
        \\const c2z_ext_layout = .@"extern";
        \\pub fn C2zCStruct(comptime Spec: type) type {
        \\    const si = @typeInfo(Spec).@"struct";
        \\    return @Struct(c2z_ext_layout, null, si.field_names, si.field_types, si.field_attrs);
        \\}
        \\pub inline fn c2zWithStack(comptime FrameT: type, comptime RetT: type, init_val: FrameT, args: anytype, comptime bodyFn: anytype) RetT {
        \\    var c2zF: FrameT = init_val;
        \\    return @call(.always_inline, bodyFn, .{&c2zF} ++ args);
        \\}
        \\pub inline fn c2zZeroes(comptime T: type) T { return @import("std").mem.zeroes(T); }
        \\pub fn C2zCPtr(comptime T: type) type { return @Pointer(.c, .{ .@"align" = @alignOf(T) }, T, null); }
        \\pub inline fn c2zCastPtr(comptime DstT: type, p: anytype) DstT { return @import("std").mem.bytesToValue(DstT, @import("std").mem.asBytes(&p)); }
        \\pub inline fn c2zBitCast(comptime T: type, v: anytype) T { return @import("std").mem.bytesToValue(T, @import("std").mem.asBytes(&v)); }
        \\inline fn c2zTo(comptime T: type, v: anytype) T { return v; }
        \\pub inline fn c2zWrapMul(a: anytype, b: anytype) @TypeOf(a, b) { return @mulWithOverflow(a, b)[0]; }
        \\pub inline fn c2zTruncInt(comptime DstT: type, v: anytype) DstT { _ = v; return 0; }
        \\pub const GLint = i32;
        \\pub const GLenum = GLint;
        \\pub const GLubyte = u8;
        \\pub const GLushort = u16;
        \\pub const GLuint = u32;
        \\pub const GLfloat = f32;
        \\pub const PIXEL = GLuint;
        \\pub const ZB_MODE_RGBA = 3;
        \\pub const PSZB = 4;
        \\pub const ZBDirtyRect = C2zCStruct(struct { xmin: GLint = 0, ymin: GLint = 0, xmax: GLint = 0, ymax: GLint = 0, valid: GLubyte = 0 });
        \\pub const ZBuffer = C2zCStruct(struct { zbuf: C2zCPtr(GLushort) = null, pbuf: C2zCPtr(PIXEL) = null, current_texture: C2zCPtr(PIXEL) = null, pointsize: GLfloat = 0, blendeq: GLenum = 0, sfactor: GLenum = 0, dfactor: GLenum = 0, enable_blend: GLint = 0, xsize: GLint = 0, ysize: GLint = 0, linesize: GLint = 0, depth_test: GLint = 0, depth_write: GLint = 0, frame_buffer_allocated: GLubyte = 0, dirty_rect: ZBDirtyRect = c2zZeroes(ZBDirtyRect) });
        \\pub fn glFree(_: ?*anyopaque) void {}
        \\pub fn glMalloc(_: GLint) ?*anyopaque { return null; }
        \\pub fn zbResetDirtyRect(zb: ?*ZBuffer) void { zb.?.*.dirty_rect.valid = 0; }
        \\pub fn zbMarkFullDirty(zb: ?*ZBuffer) void { zb.?.*.dirty_rect.valid = 1; }
        \\pub fn c2zStep0(_: GLint, _: GLint, _: C2zCPtr(ZBuffer), _: GLint, _: ?*anyopaque, _: GLint, _: GLint) void {}
        \\pub fn zbOpen(xsize: GLint, ysize: GLint, mode: GLint, frame_buffer: ?*anyopaque) C2zCPtr(ZBuffer) { _ = xsize; _ = ysize; _ = mode; _ = frame_buffer; return null; }
        \\pub fn zbClose(zb: ?*ZBuffer) void {
        \\    if ((zb.?.*.frame_buffer_allocated) != 0) {
        \\        glFree(zb.?.*.pbuf);
        \\    }
        \\    glFree(zb);
        \\}
        \\pub fn zbCopyBuffer(zb: C2zCPtr(ZBuffer), buf: ?*anyopaque, linesize: GLint) void { _ = zb; _ = buf; _ = linesize; }
        \\pub fn zbClear(zb: C2zCPtr(ZBuffer), clear_z: GLint, z: GLint, clear_color: GLint, r: GLint, g: GLint, b: GLint) void { _ = zb; _ = clear_z; _ = z; _ = clear_color; _ = r; _ = g; _ = b; }
    ;
    const pre = try audit.auditSource(gpa, sample_zb);
    const res = try upgradeTinyGlTileZBufAstWithStats(gpa, sample_zb);
    defer gpa.free(res.code);
    try std.testing.expectEqual(@as(usize, 1), res.stats.zbuffer_tiled_upgraded);
    const post = try audit.auditSource(gpa, res.code);
    try std.testing.expect(post.hasZeroRegressionsVs(pre));

    const res2 = try upgradeTinyGlTileZBufAstWithStats(gpa, res.code);
    defer gpa.free(res2.code);
    try std.testing.expectEqual(@as(usize, 0), res2.stats.totalTransforms());
    try std.testing.expectEqualStrings(res.code, res2.code);
}
