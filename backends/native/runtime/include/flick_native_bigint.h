/*
 * Arbitrary-precision signed integer (`BigInt`) C99 runtime for `flick/native`.
 * Freestanding-safe for both x86_64 native and wasm32 targets.
 */
#ifndef FLICK_NATIVE_BIGINT_H
#define FLICK_NATIVE_BIGINT_H

#include "flick_native.h"

#ifdef __cplusplus
extern "C" {
#endif

#define FLICK_TAG_BIGINT 22u

typedef struct flick_bigint {
    flick_header_t header;
    int32_t sign;      /* -1, 0, +1 */
    uint32_t len;      /* number of active 32-bit limbs (0 iff sign == 0) */
    uint32_t limbs[1]; /* little-endian base 2^32 limbs */
} flick_bigint_t;

flick_bigint_t *flick_bigint_from_i64(int64_t value);
flick_bigint_t *flick_bigint_from_u64(uint64_t value);
flick_bigint_t *flick_bigint_from_f64(double value, int32_t *ok_out);
double flick_bigint_to_f64(const flick_bigint_t *a);
float flick_bigint_to_f32(const flick_bigint_t *a);
int64_t flick_bigint_to_i64_wrap(const flick_bigint_t *a);
uint64_t flick_bigint_to_u64_wrap(const flick_bigint_t *a);
flick_utf16_t *flick_bigint_to_utf16(const flick_bigint_t *a);
flick_bigint_t *flick_bigint_parse_utf16(const flick_utf16_t *str);

flick_bigint_t *flick_bigint_neg(const flick_bigint_t *a);
int32_t flick_bigint_cmp(const flick_bigint_t *a, const flick_bigint_t *b);
bool flick_bigint_eq(const flick_bigint_t *a, const flick_bigint_t *b);
int32_t flick_bigint_hash(const flick_bigint_t *a);

flick_bigint_t *flick_bigint_add(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_sub(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_mul(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_div(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_rem(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_pow(const flick_bigint_t *base, const flick_bigint_t *exp);

flick_bigint_t *flick_bigint_bitand(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_bitor(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_bitxor(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_shl(const flick_bigint_t *a, const flick_bigint_t *b);
flick_bigint_t *flick_bigint_shr(const flick_bigint_t *a, const flick_bigint_t *b);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_BIGINT_H */
