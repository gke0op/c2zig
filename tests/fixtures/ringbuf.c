#include <stdint.h>
#include <stddef.h>

typedef struct {
    uint32_t buf[64];
    uint32_t head;
    uint32_t tail;
    uint32_t count;
} Ring64;

void ring64_init(Ring64 *r) {
    r->head = 0;
    r->tail = 0;
    r->count = 0;
}

int ring64_push(Ring64 *r, uint32_t val) {
    if (r->count >= 64u) return -1;
    r->buf[r->head] = val;
    r->head = (r->head + 1u) & 63u;
    r->count += 1u;
    return 0;
}

int ring64_pop(Ring64 *r, uint32_t *out_val) {
    if (r->count == 0u) return -1;
    uint32_t v = r->buf[r->tail];
    r->tail = (r->tail + 1u) & 63u;
    r->count -= 1u;
    if (out_val != NULL) {
        *out_val = v;
    }
    return 0;
}

uint32_t ring64_checksum(uint32_t ops) {
    Ring64 r;
    ring64_init(&r);
    uint32_t h = 2166136261u;
    uint32_t rng = 0x12345678u;
    for (uint32_t i = 0; i < ops; i++) {
        rng = rng * 1664525u + 1013904223u;
        if ((rng & 3u) != 0u) {
            (void)ring64_push(&r, rng);
        } else {
            uint32_t v = 0;
            if (ring64_pop(&r, &v) == 0) {
                h = (h ^ v) * 16777619u;
            }
        }
    }
    uint32_t rem = 0;
    while (ring64_pop(&r, &rem) == 0) {
        h = (h ^ rem) * 16777619u;
    }
    return h;
}
