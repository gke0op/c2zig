#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

size_t rle_encode(const uint8_t *in, size_t in_len, uint8_t *out, size_t out_cap) {
    size_t i = 0, o = 0;
    while (i < in_len) {
        uint8_t val = in[i];
        size_t run = 1;
        while (i + run < in_len && in[i + run] == val && run < 255u) {
            run++;
        }
        if (o + 2u > out_cap) return 0;
        out[o++] = (uint8_t)run;
        out[o++] = val;
        i += run;
    }
    return o;
}

size_t rle_decode(const uint8_t *in, size_t in_len, uint8_t *out, size_t out_cap) {
    size_t i = 0, o = 0;
    while (i + 1u < in_len) {
        size_t run = in[i];
        uint8_t val = in[i + 1u];
        i += 2u;
        if (o + run > out_cap) return 0;
        for (size_t k = 0; k < run; k++) {
            out[o++] = val;
        }
    }
    return o;
}

uint32_t rle_roundtrip_check(size_t n) {
    uint8_t *src = (uint8_t *)malloc(n);
    uint8_t *enc = (uint8_t *)malloc(n * 2u + 4u);
    uint8_t *dec = (uint8_t *)malloc(n);
    if (!src || !enc || !dec) {
        free(src);
        free(enc);
        free(dec);
        return 0xDEADu;
    }
    uint32_t rng = 0x517CC1B7u;
    for (size_t i = 0; i < n; i++) {
        if ((i & 3u) == 0u) rng = rng * 1664525u + 1013904223u;
        src[i] = (uint8_t)((rng >> 24) & 0x0Fu);
    }
    size_t elen = rle_encode(src, n, enc, n * 2u + 4u);
    size_t dlen = rle_decode(enc, elen, dec, n);
    uint32_t ok = (dlen == n) ? 1u : 0u;
    uint32_t h = (uint32_t)elen ^ (ok << 31);
    for (size_t i = 0; i < n; i++) {
        if (src[i] != dec[i]) ok = 0u;
        h = (h ^ dec[i]) * 16777619u;
    }
    free(src);
    free(enc);
    free(dec);
    return ok ? h : 0xBAD0u;
}
