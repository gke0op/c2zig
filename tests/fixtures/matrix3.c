#include <stdint.h>

typedef struct {
    double m[9];
} Mat3;

void mat3_mul(const Mat3 *a, const Mat3 *b, Mat3 *out) {
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) {
            double s = 0.0;
            for (int k = 0; k < 3; k++) {
                s += a->m[r * 3 + k] * b->m[k * 3 + c];
            }
            out->m[r * 3 + c] = s;
        }
    }
}

double mat3_det(const Mat3 *a) {
    const double *m = a->m;
    return m[0] * (m[4] * m[8] - m[5] * m[7])
         - m[1] * (m[3] * m[8] - m[5] * m[6])
         + m[2] * (m[3] * m[7] - m[4] * m[6]);
}

uint64_t mat3_workload(uint32_t steps) {
    Mat3 a = {{ 1.01, -0.02, 0.03, 0.04, 0.99, -0.01, -0.02, 0.03, 1.02 }};
    Mat3 b = {{ 0.98, 0.01, -0.02, -0.03, 1.02, 0.01, 0.02, -0.01, 0.99 }};
    Mat3 tmp;
    double acc = 0.0;
    for (uint32_t i = 0; i < steps; i++) {
        mat3_mul(&a, &b, &tmp);
        acc += mat3_det(&tmp);
        a = tmp;
        if ((i & 7u) == 7u) {
            for (int k = 0; k < 9; k++) a.m[k] *= 0.5;
        }
    }
    int64_t q = (int64_t)(acc * 1000000.0);
    return (uint64_t)q;
}
