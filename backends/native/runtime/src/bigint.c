/*
 * Arbitrary-precision signed integer (`BigInt`) core C99 runtime: allocation,
 * conversions, formatting, comparison, addition, subtraction, and multiplication.
 */
#include "bigint_internal.h"

flick_bigint_t *flick_bi_alloc(uint32_t cap) {
    uint32_t slots = cap > 0u ? cap : 1u;
    uint32_t total = (uint32_t)(sizeof(flick_bigint_t) + (size_t)(slots - 1u) * sizeof(uint32_t));
    flick_bigint_t *b = (flick_bigint_t *)flick_rc_alloc(total, FLICK_TAG_BIGINT, NULL);
    if (b == NULL) return NULL;
    b->sign = 0;
    b->len = 0u;
    b->limbs[0] = 0u;
    return b;
}

flick_bigint_t *flick_bi_trim(flick_bigint_t *b, int32_t sign, uint32_t len) {
    while (len > 0u && b->limbs[len - 1u] == 0u) --len;
    b->len = len;
    b->sign = len == 0u ? 0 : sign;
    return b;
}

flick_bigint_t *flick_bi_from_u64_sign(uint64_t mag, int32_t sign) {
    if (mag == 0u) return flick_bi_alloc(1u);
    uint32_t lo = (uint32_t)mag;
    uint32_t hi = (uint32_t)(mag >> 32u);
    uint32_t len = hi != 0u ? 2u : 1u;
    flick_bigint_t *b = flick_bi_alloc(len);
    if (b == NULL) return NULL;
    b->sign = sign;
    b->len = len;
    b->limbs[0] = lo;
    if (len == 2u) b->limbs[1] = hi;
    return b;
}

flick_bigint_t *flick_bi_clone_with_sign(const flick_bigint_t *a, int32_t sign) {
    if (a == NULL || a->len == 0u) return flick_bi_alloc(1u);
    flick_bigint_t *out = flick_bi_alloc(a->len);
    if (out == NULL) return NULL;
    out->sign = sign;
    out->len = a->len;
    bi_copy(out->limbs, a->limbs, a->len);
    return out;
}

int32_t flick_bi_mag_cmp(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen) {
    if (alen != blen) return alen < blen ? -1 : 1;
    for (uint32_t i = alen; i > 0u; --i) {
        if (a[i - 1u] != b[i - 1u]) return a[i - 1u] < b[i - 1u] ? -1 : 1;
    }
    return 0;
}

static flick_bigint_t *mag_add(
    const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen, int32_t sign
) {
    if (alen < blen) {
        const uint32_t *tp = a; a = b; b = tp;
        uint32_t tl = alen; alen = blen; blen = tl;
    }
    flick_bigint_t *out = flick_bi_alloc(alen + 1u);
    if (out == NULL) return NULL;
    uint64_t carry = 0u;
    uint32_t i = 0u;
    for (; i < blen; ++i) {
        uint64_t sum = (uint64_t)a[i] + (uint64_t)b[i] + carry;
        out->limbs[i] = (uint32_t)sum;
        carry = sum >> 32u;
    }
    for (; i < alen; ++i) {
        uint64_t sum = (uint64_t)a[i] + carry;
        out->limbs[i] = (uint32_t)sum;
        carry = sum >> 32u;
    }
    if (carry != 0u) out->limbs[i++] = (uint32_t)carry;
    return flick_bi_trim(out, sign, i);
}

/* Precondition: |a| >= |b|. */
static flick_bigint_t *mag_sub(
    const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen, int32_t sign
) {
    flick_bigint_t *out = flick_bi_alloc(alen);
    if (out == NULL) return NULL;
    int64_t borrow = 0;
    uint32_t i = 0u;
    for (; i < blen; ++i) {
        int64_t diff = (int64_t)a[i] - (int64_t)b[i] - borrow;
        if (diff < 0) {
            diff += (int64_t)(UINT64_C(1) << 32u);
            borrow = 1;
        } else {
            borrow = 0;
        }
        out->limbs[i] = (uint32_t)diff;
    }
    for (; i < alen; ++i) {
        int64_t diff = (int64_t)a[i] - borrow;
        if (diff < 0) {
            diff += (int64_t)(UINT64_C(1) << 32u);
            borrow = 1;
        } else {
            borrow = 0;
        }
        out->limbs[i] = (uint32_t)diff;
    }
    return flick_bi_trim(out, sign, alen);
}

flick_bigint_t *flick_bigint_from_i64(int64_t value) {
    if (value == 0) return flick_bi_alloc(1u);
    if (value > 0) return flick_bi_from_u64_sign((uint64_t)value, 1);
    uint64_t mag = (uint64_t)(-(value + 1)) + 1u;
    return flick_bi_from_u64_sign(mag, -1);
}

flick_bigint_t *flick_bigint_from_u64(uint64_t value) {
    return flick_bi_from_u64_sign(value, value == 0u ? 0 : 1);
}

flick_bigint_t *flick_bigint_from_f64(double value, int32_t *ok_out) {
    union { double d; uint64_t u; } conv;
    conv.d = value;
    uint64_t abs_bits = conv.u & UINT64_C(0x7FFFFFFFFFFFFFFF);
    if (abs_bits >= UINT64_C(0x7FF0000000000000)) {
        if (ok_out != NULL) *ok_out = 0;
        return NULL;
    }
    if (abs_bits == 0u) {
        if (ok_out != NULL) *ok_out = 1;
        return flick_bi_alloc(1u);
    }
    int32_t sign = (conv.u >> 63u) ? -1 : 1;
    int32_t exp = (int32_t)((abs_bits >> 52u) & 0x7FFu) - 1023;
    if (exp < 0) {
        if (ok_out != NULL) *ok_out = 0;
        return NULL;
    }
    uint64_t mant = (abs_bits & UINT64_C(0x000FFFFFFFFFFFFF)) | UINT64_C(0x0010000000000000);
    if (exp < 52) {
        uint32_t frac_bits = (uint32_t)(52 - exp);
        if ((mant & ((UINT64_C(1) << frac_bits) - 1u)) != 0u) {
            if (ok_out != NULL) *ok_out = 0;
            return NULL;
        }
        if (ok_out != NULL) *ok_out = 1;
        return flick_bi_from_u64_sign(mant >> frac_bits, sign);
    }
    uint32_t shift = (uint32_t)(exp - 52);
    uint32_t limb_shift = shift / 32u;
    uint32_t bit_shift = shift % 32u;
    uint32_t out_len = limb_shift + 3u;
    flick_bigint_t *out = flick_bi_alloc(out_len);
    if (out == NULL) {
        if (ok_out != NULL) *ok_out = 0;
        return NULL;
    }
    bi_zero(out->limbs, out_len);
    uint64_t lo = (uint32_t)mant;
    uint64_t hi = mant >> 32u;
    uint64_t v0 = lo << bit_shift;
    uint64_t v1 = (hi << bit_shift) | (v0 >> 32u);
    out->limbs[limb_shift] = (uint32_t)v0;
    out->limbs[limb_shift + 1u] = (uint32_t)v1;
    out->limbs[limb_shift + 2u] = (uint32_t)(v1 >> 32u);
    if (ok_out != NULL) *ok_out = 1;
    return flick_bi_trim(out, sign, out_len);
}

double flick_bigint_to_f64(const flick_bigint_t *a) {
    if (a == NULL || a->len == 0u) return 0.0;
    double acc = 0.0;
    double scale = 4294967296.0;
    for (uint32_t i = a->len; i > 0u; --i) {
        acc = acc * scale + (double)a->limbs[i - 1u];
    }
    return a->sign < 0 ? -acc : acc;
}

uint64_t flick_bigint_to_u64_wrap(const flick_bigint_t *a) {
    if (a == NULL || a->len == 0u) return 0u;
    uint64_t mag = bi_to_u64_mag(a);
    return a->sign < 0 ? (uint64_t)(0u - mag) : mag;
}

int64_t flick_bigint_to_i64_wrap(const flick_bigint_t *a) {
    return (int64_t)flick_bigint_to_u64_wrap(a);
}

flick_utf16_t *flick_bigint_to_utf16(const flick_bigint_t *a) {
    if (a == NULL || a->len == 0u) return flick_utf16_from_ascii("0", 1u);
    if (a->len <= 2u) {
        uint64_t mag = bi_to_u64_mag(a);
        if (a->sign > 0) return flick_utf16_from_u64(mag);
        char buf[32];
        char rev[24];
        uint32_t rlen = 0u;
        uint32_t pos = 0u;
        do {
            rev[rlen++] = (char)('0' + (mag % 10u));
            mag /= 10u;
        } while (mag != 0u);
        buf[pos++] = '-';
        while (rlen > 0u) buf[pos++] = rev[--rlen];
        return flick_utf16_from_ascii(buf, pos);
    }
    flick_bigint_t *tmp = flick_bi_clone_with_sign(a, 1);
    if (tmp == NULL) return flick_utf16_from_ascii("0", 1u);
    uint32_t max_chunks = a->len * 2u + 2u;
    uint32_t stack_chunks[64];
    flick_bigint_t *chunk_buf = NULL;
    uint32_t *chunks = stack_chunks;
    if (max_chunks > 64u) {
        chunk_buf = flick_bi_alloc(max_chunks);
        if (chunk_buf == NULL) {
            flick_rc_release(&tmp->header);
            return flick_utf16_from_ascii("0", 1u);
        }
        chunks = chunk_buf->limbs;
    }
    uint32_t nchunks = 0u;
    uint32_t cur_len = tmp->len;
    while (cur_len > 0u) {
        uint64_t rem = 0u;
        for (uint32_t i = cur_len; i > 0u; --i) {
            uint64_t cur = (rem << 32u) | (uint64_t)tmp->limbs[i - 1u];
            tmp->limbs[i - 1u] = (uint32_t)(cur / UINT64_C(1000000000));
            rem = cur % UINT64_C(1000000000);
        }
        chunks[nchunks++] = (uint32_t)rem;
        while (cur_len > 0u && tmp->limbs[cur_len - 1u] == 0u) --cur_len;
    }
    uint32_t top = chunks[nchunks - 1u];
    char top_buf[16];
    uint32_t top_len = 0u;
    char rev[16];
    uint32_t rl = 0u;
    do {
        rev[rl++] = (char)('0' + (top % 10u));
        top /= 10u;
    } while (top != 0u);
    if (a->sign < 0) top_buf[top_len++] = '-';
    while (rl > 0u) top_buf[top_len++] = rev[--rl];
    uint32_t total_chars = top_len + (nchunks - 1u) * 9u;
    flick_utf16_t *out = flick_utf16_from_units(NULL, total_chars);
    if (out != NULL) {
        uint32_t pos = 0u;
        for (uint32_t i = 0u; i < top_len; ++i) out->units[pos++] = (uint16_t)(uint8_t)top_buf[i];
        for (uint32_t c = nchunks - 1u; c > 0u; --c) {
            uint32_t val = chunks[c - 1u];
            for (int32_t k = 8; k >= 0; --k) {
                out->units[pos + (uint32_t)k] = (uint16_t)('0' + (val % 10u));
                val /= 10u;
            }
            pos += 9u;
        }
        out->units[total_chars] = 0u;
    }
    if (chunk_buf != NULL) flick_rc_release(&chunk_buf->header);
    flick_rc_release(&tmp->header);
    return out;
}

static bool bi_is_space(uint16_t ch) {
    return ch == 0x20u || ch == 0x09u || ch == 0x0Au || ch == 0x0Du || ch == 0x0Bu || ch == 0x0Cu;
}

flick_bigint_t *flick_bigint_parse_utf16(const flick_utf16_t *str) {
    if (str == NULL) return NULL;
    uint32_t len = str->len;
    const uint16_t *u = str->units;
    uint32_t lo = 0u;
    uint32_t hi = len;
    while (lo < hi && bi_is_space(u[lo])) ++lo;
    while (hi > lo && bi_is_space(u[hi - 1u])) --hi;
    if (lo >= hi) return NULL;
    int32_t sign = 1;
    if (u[lo] == (uint16_t)'-') {
        sign = -1;
        ++lo;
    } else if (u[lo] == (uint16_t)'+') {
        ++lo;
    }
    if (lo >= hi) return NULL;
    uint32_t ndigits = hi - lo;
    if (ndigits <= 18u) {
        uint64_t acc = 0u;
        for (uint32_t i = lo; i < hi; ++i) {
            uint16_t c = u[i];
            if (c < (uint16_t)'0' || c > (uint16_t)'9') return NULL;
            acc = acc * 10u + (uint64_t)(c - (uint16_t)'0');
        }
        return flick_bi_from_u64_sign(acc, acc == 0u ? 0 : sign);
    }
    /* Validate all digits first, skip leading zeros. */
    for (uint32_t i = lo; i < hi; ++i) {
        if (u[i] < (uint16_t)'0' || u[i] > (uint16_t)'9') return NULL;
    }
    while (lo < hi && u[lo] == (uint16_t)'0') ++lo;
    if (lo == hi) return flick_bi_alloc(1u);
    ndigits = hi - lo;
    uint32_t cap = (ndigits / 9u) + 2u;
    flick_bigint_t *out = flick_bi_alloc(cap);
    if (out == NULL) return NULL;
    uint32_t cur_len = 0u;
    uint32_t pos = lo;
    while (pos < hi) {
        uint32_t chunk_digits = hi - pos;
        if (chunk_digits > 9u) chunk_digits = 9u;
        uint64_t mul = 1u;
        uint64_t val = 0u;
        for (uint32_t k = 0u; k < chunk_digits; ++k) {
            mul *= 10u;
            val = val * 10u + (uint64_t)(u[pos + k] - (uint16_t)'0');
        }
        pos += chunk_digits;
        uint64_t carry = val;
        for (uint32_t j = 0u; j < cur_len; ++j) {
            uint64_t prod = (uint64_t)out->limbs[j] * mul + carry;
            out->limbs[j] = (uint32_t)prod;
            carry = prod >> 32u;
        }
        if (carry != 0u) out->limbs[cur_len++] = (uint32_t)carry;
    }
    return flick_bi_trim(out, sign, cur_len);
}

flick_bigint_t *flick_bigint_neg(const flick_bigint_t *a) {
    if (a == NULL || a->len == 0u) return flick_bi_alloc(1u);
    return flick_bi_clone_with_sign(a, -a->sign);
}

int32_t flick_bigint_cmp(const flick_bigint_t *a, const flick_bigint_t *b) {
    int32_t sa = (a != NULL && a->len > 0u) ? a->sign : 0;
    int32_t sb = (b != NULL && b->len > 0u) ? b->sign : 0;
    if (sa != sb) return sa < sb ? -1 : 1;
    if (sa == 0) return 0;
    int32_t mc = flick_bi_mag_cmp(a->limbs, a->len, b->limbs, b->len);
    return sa > 0 ? mc : -mc;
}

bool flick_bigint_eq(const flick_bigint_t *a, const flick_bigint_t *b) {
    if (a == b) return true;
    int32_t sa = (a != NULL && a->len > 0u) ? a->sign : 0;
    int32_t sb = (b != NULL && b->len > 0u) ? b->sign : 0;
    if (sa != sb) return false;
    if (sa == 0) return true;
    if (a->len != b->len) return false;
    for (uint32_t i = 0u; i < a->len; ++i) {
        if (a->limbs[i] != b->limbs[i]) return false;
    }
    return true;
}

int32_t flick_bigint_hash(const flick_bigint_t *a) {
    if (a == NULL || a->len == 0u) return 0;
    uint32_t h = a->sign < 0 ? 2166136261u : 17u;
    for (uint32_t i = 0u; i < a->len; ++i) {
        h = (h * 31u) ^ a->limbs[i];
    }
    return (int32_t)h;
}

flick_bigint_t *flick_bigint_add(const flick_bigint_t *a, const flick_bigint_t *b) {
    if (a == NULL || a->len == 0u) return flick_bi_clone_with_sign(b, b != NULL ? b->sign : 0);
    if (b == NULL || b->len == 0u) return flick_bi_clone_with_sign(a, a->sign);
    if (a->sign == b->sign) {
        if (a->len <= 2u && b->len <= 2u) {
            uint64_t ma = bi_to_u64_mag(a);
            uint64_t mb = bi_to_u64_mag(b);
            uint64_t sum = ma + mb;
            if (sum >= ma) return flick_bi_from_u64_sign(sum, a->sign);
            flick_bigint_t *out = flick_bi_alloc(3u);
            if (out == NULL) return NULL;
            out->sign = a->sign;
            out->len = 3u;
            out->limbs[0] = (uint32_t)sum;
            out->limbs[1] = (uint32_t)(sum >> 32u);
            out->limbs[2] = 1u;
            return out;
        }
        return mag_add(a->limbs, a->len, b->limbs, b->len, a->sign);
    }
    int32_t c = flick_bi_mag_cmp(a->limbs, a->len, b->limbs, b->len);
    if (c == 0) return flick_bi_alloc(1u);
    if (c > 0) return mag_sub(a->limbs, a->len, b->limbs, b->len, a->sign);
    return mag_sub(b->limbs, b->len, a->limbs, a->len, b->sign);
}

flick_bigint_t *flick_bigint_sub(const flick_bigint_t *a, const flick_bigint_t *b) {
    if (b == NULL || b->len == 0u) return flick_bi_clone_with_sign(a, a != NULL ? a->sign : 0);
    if (a == NULL || a->len == 0u) return flick_bi_clone_with_sign(b, -b->sign);
    if (a->sign != b->sign) {
        return mag_add(a->limbs, a->len, b->limbs, b->len, a->sign);
    }
    int32_t c = flick_bi_mag_cmp(a->limbs, a->len, b->limbs, b->len);
    if (c == 0) return flick_bi_alloc(1u);
    if (c > 0) return mag_sub(a->limbs, a->len, b->limbs, b->len, a->sign);
    return mag_sub(b->limbs, b->len, a->limbs, a->len, -a->sign);
}

flick_bigint_t *flick_bigint_mul(const flick_bigint_t *a, const flick_bigint_t *b) {
    if (a == NULL || b == NULL || a->len == 0u || b->len == 0u) return flick_bi_alloc(1u);
    int32_t sign = a->sign == b->sign ? 1 : -1;
#ifndef __wasm__
    if (a->len <= 2u && b->len <= 2u) {
        unsigned __int128 prod = (unsigned __int128)bi_to_u64_mag(a)
            * (unsigned __int128)bi_to_u64_mag(b);
        uint64_t lo = (uint64_t)prod;
        uint64_t hi = (uint64_t)(prod >> 64u);
        if (hi == 0u) return flick_bi_from_u64_sign(lo, sign);
        uint32_t hi_hi = (uint32_t)(hi >> 32u);
        uint32_t len = hi_hi != 0u ? 4u : 3u;
        flick_bigint_t *out = flick_bi_alloc(len);
        if (out == NULL) return NULL;
        out->sign = sign;
        out->len = len;
        out->limbs[0] = (uint32_t)lo;
        out->limbs[1] = (uint32_t)(lo >> 32u);
        out->limbs[2] = (uint32_t)hi;
        if (len == 4u) out->limbs[3] = hi_hi;
        return out;
    }
#endif
    uint32_t out_len = a->len + b->len;
    flick_bigint_t *out = flick_bi_alloc(out_len);
    if (out == NULL) return NULL;
    bi_zero(out->limbs, out_len);
    for (uint32_t i = 0u; i < a->len; ++i) {
        uint64_t carry = 0u;
        uint64_t ai = (uint64_t)a->limbs[i];
        for (uint32_t j = 0u; j < b->len; ++j) {
            uint64_t prod = ai * (uint64_t)b->limbs[j] + (uint64_t)out->limbs[i + j] + carry;
            out->limbs[i + j] = (uint32_t)prod;
            carry = prod >> 32u;
        }
        out->limbs[i + b->len] = (uint32_t)carry;
    }
    return flick_bi_trim(out, sign, out_len);
}
