/*
 * Internal helpers shared between bigint.c and bigint_ops.c.
 */
#ifndef FLICK_BIGINT_INTERNAL_H
#define FLICK_BIGINT_INTERNAL_H

#include "flick_native_bigint.h"

#ifdef __wasm__
static inline void bi_zero(uint32_t *dst, uint32_t n) {
    for (uint32_t i = 0u; i < n; ++i) dst[i] = 0u;
}
static inline void bi_copy(uint32_t *dst, const uint32_t *src, uint32_t n) {
    for (uint32_t i = 0u; i < n; ++i) dst[i] = src[i];
}
#else
#include <string.h>
static inline void bi_zero(uint32_t *dst, uint32_t n) {
    if (n > 0u) memset(dst, 0, (size_t)n * sizeof(uint32_t));
}
static inline void bi_copy(uint32_t *dst, const uint32_t *src, uint32_t n) {
    if (n > 0u) memcpy(dst, src, (size_t)n * sizeof(uint32_t));
}
#endif

static inline uint64_t bi_to_u64_mag(const flick_bigint_t *a) {
    if (a == NULL || a->len == 0u) return 0u;
    uint64_t v = (uint64_t)a->limbs[0];
    if (a->len >= 2u) v |= ((uint64_t)a->limbs[1]) << 32u;
    return v;
}

static inline uint32_t bi_clz32(uint32_t x) {
    uint32_t n = 0u;
    if (x == 0u) return 32u;
    while ((x & 0x80000000u) == 0u) { x <<= 1u; ++n; }
    return n;
}

flick_bigint_t *flick_bi_alloc(uint32_t cap);
flick_bigint_t *flick_bi_trim(flick_bigint_t *b, int32_t sign, uint32_t len);
flick_bigint_t *flick_bi_from_u64_sign(uint64_t mag, int32_t sign);
flick_bigint_t *flick_bi_clone_with_sign(const flick_bigint_t *a, int32_t sign);
int32_t flick_bi_mag_cmp(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen);

#endif /* FLICK_BIGINT_INTERNAL_H */
