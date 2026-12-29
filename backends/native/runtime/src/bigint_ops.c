/*
 * Arbitrary-precision signed integer (`BigInt`) division, remainder, exponentiation,
 * bitwise, and shift operations (Knuth Algorithm D + fast 64-bit / pow2 paths).
 */
#include "bigint_internal.h"

/* Returns bit position k if |b| == 2^k, else -1. */
static int32_t bi_pow2_bit(const flick_bigint_t *b) {
    if (b == NULL || b->len == 0u) return -1;
    uint32_t top = b->limbs[b->len - 1u];
    if ((top & (top - 1u)) != 0u) return -1;
    for (uint32_t i = 0u; i + 1u < b->len; ++i) {
        if (b->limbs[i] != 0u) return -1;
    }
    uint32_t bit = 0u;
    while ((top >> bit) > 1u) ++bit;
    return (int32_t)((b->len - 1u) * 32u + bit);
}

static flick_bigint_t *bi_divrem_core(
    const flick_bigint_t *a, const flick_bigint_t *b, bool want_rem
) {
    if (a == NULL || b == NULL || a->len == 0u || b->len == 0u) return flick_bi_alloc(1u);
    int32_t qsign = a->sign == b->sign ? 1 : -1;
    int32_t rsign = a->sign;
    int32_t cmp = flick_bi_mag_cmp(a->limbs, a->len, b->limbs, b->len);
    if (cmp < 0) return want_rem ? flick_bi_clone_with_sign(a, rsign) : flick_bi_alloc(1u);
    if (cmp == 0) return want_rem ? flick_bi_alloc(1u) : flick_bi_from_u64_sign(1u, qsign);

    /* Fast 64-bit path. */
    if (a->len <= 2u && b->len <= 2u) {
        uint64_t ma = bi_to_u64_mag(a);
        uint64_t mb = bi_to_u64_mag(b);
        return want_rem
            ? flick_bi_from_u64_sign(ma % mb, rsign)
            : flick_bi_from_u64_sign(ma / mb, qsign);
    }

    /* Fast single-limb divisor path. */
    if (b->len == 1u) {
        uint64_t d = (uint64_t)b->limbs[0];
        if (want_rem) {
            uint64_t rem = 0u;
            for (uint32_t i = a->len; i > 0u; --i) {
                rem = ((rem << 32u) | (uint64_t)a->limbs[i - 1u]) % d;
            }
            return flick_bi_from_u64_sign(rem, rsign);
        }
        flick_bigint_t *q = flick_bi_alloc(a->len);
        if (q == NULL) return NULL;
        uint64_t rem = 0u;
        for (uint32_t i = a->len; i > 0u; --i) {
            uint64_t cur = (rem << 32u) | (uint64_t)a->limbs[i - 1u];
            q->limbs[i - 1u] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        return flick_bi_trim(q, qsign, a->len);
    }

    /* Fast exact power-of-two divisor path (`2^k`). */
    int32_t p2 = bi_pow2_bit(b);
    if (p2 >= 0) {
        uint32_t k = (uint32_t)p2;
        uint32_t w = k / 32u;
        uint32_t bits = k % 32u;
        if (want_rem) {
            uint32_t rlen = w + (bits > 0u ? 1u : 0u);
            if (rlen > a->len) rlen = a->len;
            flick_bigint_t *r = flick_bi_alloc(rlen);
            if (r == NULL) return NULL;
            bi_copy(r->limbs, a->limbs, rlen);
            if (bits > 0u && w < rlen) {
                r->limbs[w] &= (1u << bits) - 1u;
            }
            return flick_bi_trim(r, rsign, rlen);
        }
        uint32_t qlen = a->len - w;
        flick_bigint_t *q = flick_bi_alloc(qlen);
        if (q == NULL) return NULL;
        if (bits == 0u) {
            bi_copy(q->limbs, a->limbs + w, qlen);
        } else {
            uint32_t carry = 0u;
            for (uint32_t i = qlen; i > 0u; --i) {
                uint32_t limb = a->limbs[w + i - 1u];
                q->limbs[i - 1u] = (limb >> bits) | carry;
                carry = limb << (32u - bits);
            }
        }
        return flick_bi_trim(q, qsign, qlen);
    }

    /* General Knuth Algorithm D multi-limb division. */
    uint32_t n = b->len;
    uint32_t m = a->len - n;
    uint32_t s = bi_clz32(b->limbs[n - 1u]);
    flick_bigint_t *vn = flick_bi_alloc(n);
    flick_bigint_t *un = flick_bi_alloc(a->len + 1u);
    flick_bigint_t *q = want_rem ? NULL : flick_bi_alloc(m + 1u);
    if (vn == NULL || un == NULL || (!want_rem && q == NULL)) {
        if (vn != NULL) flick_rc_release(&vn->header);
        if (un != NULL) flick_rc_release(&un->header);
        if (q != NULL) flick_rc_release(&q->header);
        return NULL;
    }
    if (s == 0u) {
        bi_copy(vn->limbs, b->limbs, n);
        bi_copy(un->limbs, a->limbs, a->len);
        un->limbs[a->len] = 0u;
    } else {
        uint32_t rs = 32u - s;
        for (uint32_t i = n - 1u; i > 0u; --i) {
            vn->limbs[i] = (b->limbs[i] << s) | (b->limbs[i - 1u] >> rs);
        }
        vn->limbs[0] = b->limbs[0] << s;
        un->limbs[a->len] = a->limbs[a->len - 1u] >> rs;
        for (uint32_t i = a->len - 1u; i > 0u; --i) {
            un->limbs[i] = (a->limbs[i] << s) | (a->limbs[i - 1u] >> rs);
        }
        un->limbs[0] = a->limbs[0] << s;
    }
    uint64_t vn1 = (uint64_t)vn->limbs[n - 1u];
    uint64_t vn2 = (uint64_t)vn->limbs[n - 2u];
    for (int32_t j = (int32_t)m; j >= 0; --j) {
        uint32_t uj = (uint32_t)j;
        uint64_t num = (((uint64_t)un->limbs[uj + n]) << 32u) | (uint64_t)un->limbs[uj + n - 1u];
        uint64_t qhat = num / vn1;
        uint64_t rhat = num % vn1;
        while (qhat >= (UINT64_C(1) << 32u)
               || qhat * vn2 > ((rhat << 32u) | (uint64_t)un->limbs[uj + n - 2u])) {
            qhat -= 1u;
            rhat += vn1;
            if (rhat >= (UINT64_C(1) << 32u)) break;
        }
        int64_t k = 0;
        for (uint32_t i = 0u; i < n; ++i) {
            uint64_t p = qhat * (uint64_t)vn->limbs[i];
            int64_t t = (int64_t)un->limbs[uj + i] - k - (int64_t)(uint32_t)p;
            un->limbs[uj + i] = (uint32_t)t;
            k = (int64_t)(p >> 32u) - (t >> 32);
        }
        int64_t t = (int64_t)un->limbs[uj + n] - k;
        un->limbs[uj + n] = (uint32_t)t;
        if (t < 0) {
            qhat -= 1u;
            uint64_t c = 0u;
            for (uint32_t i = 0u; i < n; ++i) {
                uint64_t sum = (uint64_t)un->limbs[uj + i] + (uint64_t)vn->limbs[i] + c;
                un->limbs[uj + i] = (uint32_t)sum;
                c = sum >> 32u;
            }
            un->limbs[uj + n] = (uint32_t)((uint64_t)un->limbs[uj + n] + c);
        }
        if (q != NULL) q->limbs[uj] = (uint32_t)qhat;
    }
    flick_rc_release(&vn->header);
    if (!want_rem) {
        flick_rc_release(&un->header);
        return flick_bi_trim(q, qsign, m + 1u);
    }
    flick_bigint_t *r = flick_bi_alloc(n);
    if (r == NULL) {
        flick_rc_release(&un->header);
        return NULL;
    }
    if (s == 0u) {
        bi_copy(r->limbs, un->limbs, n);
    } else {
        uint32_t rs = 32u - s;
        for (uint32_t i = 0u; i + 1u < n; ++i) {
            r->limbs[i] = (un->limbs[i] >> s) | (un->limbs[i + 1u] << rs);
        }
        r->limbs[n - 1u] = un->limbs[n - 1u] >> s;
    }
    flick_rc_release(&un->header);
    return flick_bi_trim(r, rsign, n);
}

flick_bigint_t *flick_bigint_div(const flick_bigint_t *a, const flick_bigint_t *b) {
    return bi_divrem_core(a, b, false);
}

flick_bigint_t *flick_bigint_rem(const flick_bigint_t *a, const flick_bigint_t *b) {
    return bi_divrem_core(a, b, true);
}

flick_bigint_t *flick_bigint_pow(const flick_bigint_t *base, const flick_bigint_t *exp) {
    if (exp == NULL || exp->sign < 0) return NULL;
    if (exp->len == 0u) return flick_bi_from_u64_sign(1u, 1);
    if (base == NULL || base->len == 0u) return flick_bi_alloc(1u);
    flick_bigint_t *result = flick_bi_from_u64_sign(1u, 1);
    flick_bigint_t *cur = flick_bi_clone_with_sign(base, base->sign);
    for (uint32_t i = 0u; i < exp->len; ++i) {
        uint32_t w = exp->limbs[i];
        uint32_t bits = (i + 1u < exp->len) ? 32u : (32u - bi_clz32(w));
        for (uint32_t b = 0u; b < bits; ++b) {
            if ((w & (1u << b)) != 0u) {
                flick_bigint_t *next = flick_bigint_mul(result, cur);
                flick_rc_release(&result->header);
                result = next;
            }
            if (b + 1u < bits || i + 1u < exp->len) {
                flick_bigint_t *sq = flick_bigint_mul(cur, cur);
                flick_rc_release(&cur->header);
                cur = sq;
            }
        }
    }
    flick_rc_release(&cur->header);
    return result;
}

static uint32_t bi_twos_limb(const flick_bigint_t *a, uint32_t idx, bool *carry_in) {
    uint32_t raw = (a != NULL && idx < a->len) ? a->limbs[idx] : 0u;
    if (a == NULL || a->sign >= 0) return raw;
    uint64_t inv = (uint64_t)(~raw) + (*carry_in ? 1u : 0u);
    *carry_in = (inv >> 32u) != 0u;
    return (uint32_t)inv;
}

static flick_bigint_t *bi_bitwise(const flick_bigint_t *a, const flick_bigint_t *b, int op) {
    uint32_t alen = a != NULL ? a->len : 0u;
    uint32_t blen = b != NULL ? b->len : 0u;
    uint32_t n = alen > blen ? alen : blen;
    uint32_t sa = (a != NULL && a->sign < 0) ? 0xFFFFFFFFu : 0u;
    uint32_t sb = (b != NULL && b->sign < 0) ? 0xFFFFFFFFu : 0u;
    uint32_t res_sign_word = op == 0 ? (sa & sb) : (op == 1 ? (sa | sb) : (sa ^ sb));
    bool neg = res_sign_word != 0u;
    flick_bigint_t *out = flick_bi_alloc(n + 1u);
    if (out == NULL) return NULL;
    bool ca = true, cb = true, cout = true;
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t wa = bi_twos_limb(a, i, &ca);
        uint32_t wb = bi_twos_limb(b, i, &cb);
        uint32_t wr = op == 0 ? (wa & wb) : (op == 1 ? (wa | wb) : (wa ^ wb));
        if (neg) {
            uint64_t inv = (uint64_t)(~wr) + (cout ? 1u : 0u);
            cout = (inv >> 32u) != 0u;
            wr = (uint32_t)inv;
        }
        out->limbs[i] = wr;
    }
    uint32_t len = n;
    if (neg && cout) out->limbs[len++] = 1u;
    return flick_bi_trim(out, neg ? -1 : 1, len);
}

flick_bigint_t *flick_bigint_bitand(const flick_bigint_t *a, const flick_bigint_t *b) {
    return bi_bitwise(a, b, 0);
}
flick_bigint_t *flick_bigint_bitor(const flick_bigint_t *a, const flick_bigint_t *b) {
    return bi_bitwise(a, b, 1);
}
flick_bigint_t *flick_bigint_bitxor(const flick_bigint_t *a, const flick_bigint_t *b) {
    return bi_bitwise(a, b, 2);
}

flick_bigint_t *flick_bigint_shl(const flick_bigint_t *a, const flick_bigint_t *b) {
    if (a == NULL || a->len == 0u) return flick_bi_alloc(1u);
    if (b == NULL || b->len == 0u) return flick_bi_clone_with_sign(a, a->sign);
    if (b->sign < 0) {
        flick_bigint_t *nb = flick_bigint_neg(b);
        flick_bigint_t *r = flick_bigint_shr(a, nb);
        flick_rc_release(&nb->header);
        return r;
    }
    uint32_t shift = (uint32_t)bi_to_u64_mag(b);
    uint32_t w = shift / 32u;
    uint32_t bits = shift % 32u;
    uint32_t out_len = a->len + w + 1u;
    flick_bigint_t *out = flick_bi_alloc(out_len);
    if (out == NULL) return NULL;
    bi_zero(out->limbs, out_len);
    if (bits == 0u) {
        bi_copy(out->limbs + w, a->limbs, a->len);
    } else {
        uint32_t carry = 0u;
        for (uint32_t i = 0u; i < a->len; ++i) {
            uint32_t v = a->limbs[i];
            out->limbs[w + i] = (v << bits) | carry;
            carry = v >> (32u - bits);
        }
        out->limbs[w + a->len] = carry;
    }
    return flick_bi_trim(out, a->sign, out_len);
}

flick_bigint_t *flick_bigint_shr(const flick_bigint_t *a, const flick_bigint_t *b) {
    if (a == NULL || a->len == 0u) return flick_bi_alloc(1u);
    if (b == NULL || b->len == 0u) return flick_bi_clone_with_sign(a, a->sign);
    if (b->sign < 0) {
        flick_bigint_t *nb = flick_bigint_neg(b);
        flick_bigint_t *r = flick_bigint_shl(a, nb);
        flick_rc_release(&nb->header);
        return r;
    }
    uint32_t shift = (uint32_t)bi_to_u64_mag(b);
    uint32_t w = shift / 32u;
    uint32_t bits = shift % 32u;
    if (w >= a->len) return a->sign < 0 ? flick_bi_from_u64_sign(1u, -1) : flick_bi_alloc(1u);
    bool dropped_nonzero = false;
    if (a->sign < 0) {
        for (uint32_t i = 0u; i < w; ++i) {
            if (a->limbs[i] != 0u) { dropped_nonzero = true; break; }
        }
        if (!dropped_nonzero && bits > 0u && (a->limbs[w] & ((1u << bits) - 1u)) != 0u) {
            dropped_nonzero = true;
        }
    }
    uint32_t qlen = a->len - w;
    flick_bigint_t *q = flick_bi_alloc(qlen + 1u);
    if (q == NULL) return NULL;
    if (bits == 0u) {
        bi_copy(q->limbs, a->limbs + w, qlen);
    } else {
        uint32_t carry = 0u;
        for (uint32_t i = qlen; i > 0u; --i) {
            uint32_t v = a->limbs[w + i - 1u];
            q->limbs[i - 1u] = (v >> bits) | carry;
            carry = v << (32u - bits);
        }
    }
    flick_bi_trim(q, a->sign, qlen);
    if (dropped_nonzero) {
        flick_bigint_t *one = flick_bi_from_u64_sign(1u, 1);
        flick_bigint_t *adj = flick_bigint_sub(q, one);
        flick_rc_release(&one->header);
        flick_rc_release(&q->header);
        return adj;
    }
    return q;
}

/* Exact IEEE-754 single-rounding conversion from BigInt to binary32 (round-to-nearest-even). */
float flick_bigint_to_f32(const flick_bigint_t *a) {
    union { uint32_t u; float f; } out;
    if (a == NULL || a->sign == 0 || a->len == 0u) return 0.0f;
    uint32_t sign_bit = a->sign < 0 ? 0x80000000u : 0u;
    uint32_t top = a->limbs[a->len - 1u];
    uint32_t top_bits = 32u - bi_clz32(top);
    uint32_t bit_len = (a->len - 1u) * 32u + top_bits;
    uint32_t exp = bit_len - 1u;
    if (exp > 127u) {
        out.u = sign_bit | 0x7F800000u;
        return out.f;
    }
    if (bit_len <= 24u) {
        float mag = (float)(a->limbs[0]);
        return a->sign < 0 ? -mag : mag;
    }
    uint32_t shift = bit_len - 24u;
    uint32_t w = shift / 32u;
    uint32_t b = shift % 32u;
    uint64_t hi = (uint64_t)a->limbs[w];
    if (w + 1u < a->len) hi |= ((uint64_t)a->limbs[w + 1u]) << 32u;
    uint32_t mant = (uint32_t)(hi >> b) & 0x00FFFFFFu;
    uint32_t rem_bit_idx = shift - 1u;
    uint32_t rw = rem_bit_idx / 32u;
    uint32_t rb = rem_bit_idx % 32u;
    uint32_t half = (a->limbs[rw] >> rb) & 1u;
    uint32_t sticky = (rb > 0u && (a->limbs[rw] & ((1u << rb) - 1u)) != 0u) ? 1u : 0u;
    for (uint32_t i = 0u; i < rw && sticky == 0u; ++i) {
        if (a->limbs[i] != 0u) sticky = 1u;
    }
    if (half != 0u && (sticky != 0u || (mant & 1u) != 0u)) {
        mant += 1u;
        if (mant >= 0x01000000u) {
            mant >>= 1u;
            exp += 1u;
            if (exp > 127u) {
                out.u = sign_bit | 0x7F800000u;
                return out.f;
            }
        }
    }
    out.u = sign_bit | ((exp + 127u) << 23u) | (mant & 0x007FFFFFu);
    return out.f;
}
