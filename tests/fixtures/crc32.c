#include <stdint.h>
#include <stddef.h>

uint32_t crc32_ieee(const uint8_t *data, size_t len) {
    uint32_t crc = 0xFFFFFFFFu;
    for (size_t i = 0; i < len; i++) {
        crc ^= (uint32_t)data[i];
        for (int b = 0; b < 8; b++) {
            uint32_t mask = -(crc & 1u);
            crc = (crc >> 1) ^ (0xEDB88320u & mask);
        }
    }
    return ~crc;
}

uint64_t fnv1a_64(const uint8_t *data, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)data[i];
        h *= 1099511628211ULL;
    }
    return h;
}

uint32_t bit_mix_summary(uint32_t seed, uint32_t rounds) {
    uint32_t acc = seed;
    for (uint32_t i = 0; i < rounds; i++) {
        uint32_t v = acc ^ (i * 0x9E3779B9u);
        uint32_t pc = (uint32_t)__builtin_popcount(v);
        uint32_t tz = v ? (uint32_t)__builtin_ctz(v) : 32u;
        uint32_t lz = v ? (uint32_t)__builtin_clz(v) : 32u;
        acc = (acc * 1664525u + 1013904223u) ^ ((pc << 16) | (tz << 8) | lz);
    }
    return acc;
}
