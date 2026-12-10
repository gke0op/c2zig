//! Cross-ISA SSE/SSE2 `<xmmintrin.h>` + `<emmintrin.h>` -> Zig `@Vector`
//! lifting and bit-exact differential verification suite.

const std = @import("std");
const builtin = @import("builtin");
const build_options = @import("build_options");

const GOLDEN_FNV1A_OUT =
    "K1=fff6ada10e9c4507 K2=b4dd21fde111b3c3 K3=57ee1cab67dad838:e67ee5aa K4=204edef1304d0cb5:23db7e6a\n";

const SIMD_KERNEL_C =
    \\#include <xmmintrin.h>
    \\#include <emmintrin.h>
    \\#include <stdint.h>
    \\#include <stddef.h>
    \\
    \\void simd_sat_blend_u8(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n16) {
    \\    for (size_t i = 0; i < n16; i++) {
    \\        __m128i va = _mm_loadu_si128((const __m128i *)(a + i * 16));
    \\        __m128i vb = _mm_loadu_si128((const __m128i *)(b + i * 16));
    \\        __m128i su = _mm_adds_epu8(va, vb);
    \\        __m128i du = _mm_subs_epu8(su, _mm_srli_epi16(vb, 1));
    \\        __m128i ss = _mm_adds_epi8(va, vb);
    \\        __m128i ds = _mm_subs_epi8(ss, va);
    \\        __m128i wadd = _mm_adds_epi16(_mm_subs_epi16(va, vb), _mm_adds_epu16(du, _mm_subs_epu16(su, ds)));
    \\        __m128i mn = _mm_min_epu8(du, su);
    \\        __m128i mx = _mm_max_epu8(ds, wadd);
    \\        __m128i av = _mm_avg_epu8(mn, _mm_avg_epu16(mx, va));
    \\        __m128i wr = _mm_add_epi8(av, _mm_sub_epi16(_mm_add_epi32(va, vb), _mm_add_epi64(mn, mx)));
    \\        _mm_storeu_si128((__m128i *)(out + i * 16), wr);
    \\    }
    \\}
    \\
    \\uint64_t simd_fir_dot_sad(const int16_t *x, const int16_t *w, const uint8_t *p, const uint8_t *q, size_t n8) {
    \\    __m128i acc32 = _mm_setzero_si128();
    \\    __m128i acc64 = _mm_setzero_si128();
    \\    for (size_t i = 0; i < n8; i++) {
    \\        __m128i vx = _mm_loadu_si128((const __m128i *)(x + i * 8));
    \\        __m128i vw = _mm_loadu_si128((const __m128i *)(w + i * 8));
    \\        __m128i cl = _mm_min_epi16(_mm_max_epi16(vx, _mm_set1_epi16(-20000)), _mm_set1_epi16(20000));
    \\        __m128i md = _mm_madd_epi16(cl, vw);
    \\        __m128i hi_s = _mm_mulhi_epi16(cl, vw);
    \\        __m128i hi_u = _mm_mulhi_epu16(vx, vw);
    \\        __m128i lo_w = _mm_mullo_epi16(hi_s, hi_u);
    \\        acc32 = _mm_add_epi32(acc32, _mm_add_epi32(md, lo_w));
    \\        __m128i prod64 = _mm_mul_epu32(md, _mm_srli_si128(vw, 4));
    \\        __m128i vp = _mm_loadu_si128((const __m128i *)(p + i * 16));
    \\        __m128i vq = _mm_loadu_si128((const __m128i *)(q + i * 16));
    \\        __m128i sad = _mm_sad_epu8(vp, vq);
    \\        acc64 = _mm_add_epi64(acc64, _mm_add_epi64(prod64, sad));
    \\    }
    \\    __m128i shuf = _mm_shuffle_epi32(acc32, 0x4E);
    \\    __m128i sum32 = _mm_add_epi32(acc32, shuf);
    \\    sum32 = _mm_add_epi32(sum32, _mm_slli_si128(sum32, 4));
    \\    uint64_t r64 = (uint64_t)_mm_cvtsi128_si64(acc64) ^ (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(acc64, 8));
    \\    return r64 + (uint64_t)(uint32_t)_mm_cvtsi128_si32(sum32);
    \\}
    \\
    \\uint32_t simd_pack_shift_mask(const int32_t *in32, uint8_t *out16, size_t n8) {
    \\    uint32_t mask_acc = 0;
    \\    for (size_t i = 0; i < n8; i++) {
    \\        __m128i a = _mm_loadu_si128((const __m128i *)(in32 + i * 8));
    \\        __m128i b = _mm_loadu_si128((const __m128i *)(in32 + i * 8 + 4));
    \\        __m128i sa = _mm_xor_si128(_mm_slli_epi32(a, 3), _mm_srai_epi32(b, 5));
    \\        __m128i sb = _mm_xor_si128(_mm_srli_epi32(b, 2), _mm_slli_epi64(a, 7));
    \\        __m128i p16 = _mm_packs_epi32(sa, sb);
    \\        __m128i q16 = _mm_xor_si128(_mm_slli_epi16(p16, 2), _mm_srai_epi16(p16, 4));
    \\        __m128i r16 = _mm_srli_epi16(_mm_srli_epi64(q16, 1), 1);
    \\        __m128i pk_s = _mm_packs_epi16(p16, q16);
    \\        __m128i pk_u = _mm_packus_epi16(q16, r16);
    \\        __m128i eq8 = _mm_cmpeq_epi8(pk_s, pk_u);
    \\        __m128i gt8 = _mm_cmpgt_epi8(pk_s, _mm_cmplt_epi8(pk_u, pk_s));
    \\        __m128i eq16 = _mm_cmpeq_epi16(p16, q16);
    \\        __m128i gt16 = _mm_cmpgt_epi16(q16, r16);
    \\        __m128i eq32 = _mm_cmpeq_epi32(sa, sb);
    \\        __m128i gt32 = _mm_cmpgt_epi32(sa, sb);
    \\        __m128i mix = _mm_xor_si128(_mm_or_si128(eq8, gt8), _mm_xor_si128(_mm_and_si128(eq16, gt16), _mm_andnot_si128(eq32, gt32)));
    \\        __m128i res = _mm_xor_si128(pk_u, mix);
    \\        _mm_storeu_si128((__m128i *)(out16 + i * 16), res);
    \\        mask_acc = (mask_acc * 131u) ^ (uint32_t)_mm_movemask_epi8(res) ^ (uint32_t)_mm_movemask_epi8(gt8);
    \\    }
    \\    return mask_acc;
    \\}
    \\
    \\uint32_t simd_float_sse_pipe(const float *fa, const float *fb, float *fout, size_t n4) {
    \\    uint32_t fmask = 0;
    \\    for (size_t i = 0; i < n4; i++) {
    \\        __m128 a = _mm_loadu_ps(fa + i * 4);
    \\        __m128 b = _mm_loadu_ps(fb + i * 4);
    \\        __m128 pos = _mm_max_ps(_mm_add_ps(_mm_mul_ps(a, a), _mm_set1_ps(0.25f)), _mm_set1_ps(0.0625f));
    \\        __m128 rt = _mm_sqrt_ps(pos);
    \\        __m128 cl = _mm_min_ps(rt, _mm_max_ps(b, _mm_set1_ps(-50.0f)));
    \\        __m128i i32v = _mm_cvttps_epi32(cl);
    \\        __m128 back = _mm_cvtepi32_ps(i32v);
    \\        __m128 diff = _mm_sub_ps(rt, back);
    \\        __m128 m_lt = _mm_cmplt_ps(diff, _mm_set1_ps(0.5f));
    \\        __m128 m_ge = _mm_cmpge_ps(cl, _mm_set1_ps(0.0f));
    \\        _mm_storeu_ps(fout + i * 4, diff);
    \\        fmask = (fmask * 257u) ^ (uint32_t)_mm_movemask_ps(m_lt) ^ ((uint32_t)_mm_movemask_ps(m_ge) << 4);
    \\    }
    \\    return fmask;
    \\}
;

const SIMD_DRIVER_C =
    \\#include <stdio.h>
    \\#include <stdlib.h>
    \\#include <stdint.h>
    \\
    \\extern void simd_sat_blend_u8(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n16);
    \\extern uint64_t simd_fir_dot_sad(const int16_t *x, const int16_t *w, const uint8_t *p, const uint8_t *q, size_t n8);
    \\extern uint32_t simd_pack_shift_mask(const int32_t *in32, uint8_t *out16, size_t n8);
    \\extern uint32_t simd_float_sse_pipe(const float *fa, const float *fb, float *fout, size_t n4);
    \\
    \\static uint64_t fnv1a(const void *vp, size_t n) {
    \\    const uint8_t *p = (const uint8_t *)vp;
    \\    uint64_t h = 14695981039346656037ULL;
    \\    for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    \\    return h;
    \\}
    \\
    \\int main(void) {
    \\    const size_t BLOCKS = 256;
    \\    uint8_t *ba = (uint8_t *)malloc(BLOCKS * 16);
    \\    uint8_t *bb = (uint8_t *)malloc(BLOCKS * 16);
    \\    uint8_t *bout1 = (uint8_t *)malloc(BLOCKS * 16);
    \\    uint8_t *bout3 = (uint8_t *)malloc(BLOCKS * 16);
    \\    int16_t *sx = (int16_t *)malloc(BLOCKS * 8 * sizeof(int16_t));
    \\    int16_t *sw = (int16_t *)malloc(BLOCKS * 8 * sizeof(int16_t));
    \\    int32_t *s32 = (int32_t *)malloc((BLOCKS * 8 + 4) * sizeof(int32_t));
    \\    float *fa = (float *)malloc(BLOCKS * 4 * sizeof(float));
    \\    float *fb = (float *)malloc(BLOCKS * 4 * sizeof(float));
    \\    float *fout = (float *)malloc(BLOCKS * 4 * sizeof(float));
    \\    uint32_t rng = 0xC0FFEE66u;
    \\    for (size_t i = 0; i < BLOCKS * 16; i++) {
    \\        rng = rng * 1664525u + 1013904223u;
    \\        ba[i] = (i % 17 == 0) ? 0xFFu : (i % 19 == 0) ? 0x80u : (uint8_t)(rng >> 24);
    \\        rng = rng * 1664525u + 1013904223u;
    \\        bb[i] = (i % 13 == 0) ? 0x7Fu : (i % 23 == 0) ? 0x00u : (uint8_t)(rng >> 24);
    \\    }
    \\    for (size_t i = 0; i < BLOCKS * 8; i++) {
    \\        rng = rng * 1664525u + 1013904223u;
    \\        sx[i] = (int16_t)(rng >> 16);
    \\        rng = rng * 1664525u + 1013904223u;
    \\        sw[i] = (int16_t)((int32_t)(rng >> 17) - 16384);
    \\    }
    \\    for (size_t i = 0; i < BLOCKS * 8 + 4; i++) {
    \\        rng = rng * 1664525u + 1013904223u;
    \\        s32[i] = (int32_t)rng >> (i % 11);
    \\    }
    \\    for (size_t i = 0; i < BLOCKS * 4; i++) {
    \\        rng = rng * 1664525u + 1013904223u;
    \\        fa[i] = ((float)(int32_t)(rng >> 9) / 65536.0f);
    \\        rng = rng * 1664525u + 1013904223u;
    \\        fb[i] = ((float)(int32_t)(rng >> 9) / 32768.0f) - 40.0f;
    \\    }
    \\    simd_sat_blend_u8(ba, bb, bout1, BLOCKS);
    \\    uint64_t dot = simd_fir_dot_sad(sx, sw, ba, bb, BLOCKS);
    \\    uint32_t m3 = simd_pack_shift_mask(s32, bout3, BLOCKS);
    \\    uint32_t m4 = simd_float_sse_pipe(fa, fb, fout, BLOCKS);
    \\    printf("K1=%016llx K2=%016llx K3=%016llx:%08x K4=%016llx:%08x\n",
    \\        (unsigned long long)fnv1a(bout1, BLOCKS * 16),
    \\        (unsigned long long)dot,
    \\        (unsigned long long)fnv1a(bout3, BLOCKS * 16), m3,
    \\        (unsigned long long)fnv1a(fout, BLOCKS * 4 * sizeof(float)), m4);
    \\    return 0;
    \\}
;

fn exitedOk(term: anytype) bool {
    return switch (term) {
        .exited => |c| c == 0,
        else => false,
    };
}

test "SSE/SSE2 intrinsics lifted to cross-ISA @Vector with bit-exact parity" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const zig_exe = build_options.zig_exe;
    const c2zig_bin = build_options.c2zig_bin;

    const work = "/tmp/c2zig_simd_test_work";
    std.Io.Dir.cwd().deleteTree(io, work) catch {};
    try std.Io.Dir.cwd().createDirPath(io, work);
    defer std.Io.Dir.cwd().deleteTree(io, work) catch {};

    const kern_c = work ++ "/simd_kernel.c";
    const kern_zig = work ++ "/simd_kernel.zig";
    const drv_c = work ++ "/simd_driver.c";
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = kern_c, .data = SIMD_KERNEL_C });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = drv_c, .data = SIMD_DRIVER_C });

    // 1. Transpile x86 SSE/SSE2 C into target-agnostic Zig @Vector
    const r_tr = try std.process.run(gpa, io, .{
        .argv = &.{
            c2zig_bin,       kern_c,
            "--natural-zig", "--target",
            "x86_64-linux-gnu",
            "--zig-bin",     zig_exe,
            "--work-dir",    work ++ "/tr_w",
            "-o",            kern_zig,
        },
        .stderr_limit = .limited(2 << 20),
    });
    defer gpa.free(r_tr.stdout);
    defer gpa.free(r_tr.stderr);
    if (!exitedOk(r_tr.term)) {
        std.debug.print("SIMD TRANSPILE FAILED:\n{s}\n{s}\n", .{ r_tr.stdout, r_tr.stderr });
        return error.SimdTranspileFailed;
    }

    const z_bytes = try std.Io.Dir.cwd().readFileAlloc(io, kern_zig, gpa, .limited(16 << 20));
    defer gpa.free(z_bytes);
    try std.testing.expect(std.mem.indexOf(u8, z_bytes, "pub extern fn _mm_") == null);
    try std.testing.expect(std.mem.indexOf(u8, z_bytes, "pub const _mm_") == null);
    try std.testing.expect(std.mem.indexOf(u8, z_bytes, "C2zCStruct") == null);
    try std.testing.expect(std.mem.indexOf(u8, z_bytes, "@Vector(") != null);

    // 2. Cross-ISA compilation proofs: ARM64 NEON, RISC-V 64, and Wasm32 +simd128
    for ([_][]const u8{ "aarch64-linux-musl", "riscv64-linux-musl" }) |xt| {
        const r_xt = try std.process.run(gpa, io, .{
            .argv = &.{ zig_exe, "build-obj", "-OReleaseFast", "-fno-emit-bin", "-target", xt, kern_zig },
            .stderr_limit = .limited(2 << 20),
        });
        defer gpa.free(r_xt.stdout);
        defer gpa.free(r_xt.stderr);
        if (!exitedOk(r_xt.term)) {
            std.debug.print("CROSS-ISA {s} FAILED:\n{s}\n", .{ xt, r_xt.stderr });
            return error.CrossIsaFailed;
        }
    }
    {
        const r_w32 = try std.process.run(gpa, io, .{
            .argv = &.{
                zig_exe,             "build-obj",
                "-OReleaseFast",     "-fno-emit-bin",
                "-target",           "wasm32-freestanding",
                "-mcpu=generic+simd128", kern_zig,
            },
            .stderr_limit = .limited(2 << 20),
        });
        defer gpa.free(r_w32.stdout);
        defer gpa.free(r_w32.stderr);
        if (!exitedOk(r_w32.term)) {
            std.debug.print("WASM32 SIMD128 FAILED:\n{s}\n", .{r_w32.stderr});
            return error.WasmSimdFailed;
        }
    }

    // 3. Compile lifted @Vector Zig natively on the host CPU and execute
    const zig_obj = work ++ "/simd_zig.o";
    const r_zo = try std.process.run(gpa, io, .{
        .argv = &.{ zig_exe, "build-obj", "-OReleaseFast", "-fsingle-threaded", "-femit-bin=" ++ zig_obj, kern_zig },
        .stderr_limit = .limited(2 << 20),
    });
    defer gpa.free(r_zo.stdout);
    defer gpa.free(r_zo.stderr);
    if (!exitedOk(r_zo.term)) {
        std.debug.print("SIMD ZIG OBJ FAILED:\n{s}\n", .{r_zo.stderr});
        return error.SimdZigObjFailed;
    }

    const zig_bin = work ++ "/simd_zig";
    const r_ld = try std.process.run(gpa, io, .{
        .argv = &.{ zig_exe, "cc", "-O3", drv_c, zig_obj, "-o", zig_bin, "-lm" },
        .stderr_limit = .limited(2 << 20),
    });
    defer gpa.free(r_ld.stdout);
    defer gpa.free(r_ld.stderr);
    if (!exitedOk(r_ld.term)) {
        std.debug.print("SIMD LINK FAILED:\n{s}\n", .{r_ld.stderr});
        return error.SimdLinkFailed;
    }

    const out_zig = try std.process.run(gpa, io, .{ .argv = &.{zig_bin} });
    defer gpa.free(out_zig.stdout);
    defer gpa.free(out_zig.stderr);
    try std.testing.expect(exitedOk(out_zig.term));

    // 4. Bit-exact verification: live zig cc -O3 comparison on x86_64, golden x86_64 digest on non-x86_64
    if (builtin.cpu.arch == .x86_64) {
        const ref_bin = work ++ "/simd_ref";
        const r_ref = try std.process.run(gpa, io, .{
            .argv = &.{ zig_exe, "cc", "-O3", "-msse2", drv_c, kern_c, "-o", ref_bin, "-lm" },
            .stderr_limit = .limited(2 << 20),
        });
        defer gpa.free(r_ref.stdout);
        defer gpa.free(r_ref.stderr);
        if (!exitedOk(r_ref.term)) {
            std.debug.print("SIMD C REF BUILD FAILED:\n{s}\n", .{r_ref.stderr});
            return error.RefBuildFailed;
        }
        const out_ref = try std.process.run(gpa, io, .{ .argv = &.{ref_bin} });
        defer gpa.free(out_ref.stdout);
        defer gpa.free(out_ref.stderr);
        try std.testing.expect(exitedOk(out_ref.term));
        try std.testing.expectEqualStrings(out_ref.stdout, out_zig.stdout);
    }
    try std.testing.expectEqualStrings(GOLDEN_FNV1A_OUT, out_zig.stdout);
}
