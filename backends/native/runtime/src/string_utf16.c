/*
 * Immutable UTF-16 strings (BMP + surrogate code units) matching Flick's
 * cross-target string indexing, slicing, equality, ordering, and hashing.
 */
#include "flick_native.h"

#ifdef __wasm__
static void utf16_copy_units(uint16_t *dst, const uint16_t *src, uint32_t len) {
    for (uint32_t i = 0u; i < len; ++i) {
        dst[i] = src[i];
    }
}

static bool utf16_units_equal(const uint16_t *lhs, const uint16_t *rhs, uint32_t len) {
    for (uint32_t i = 0u; i < len; ++i) {
        if (lhs[i] != rhs[i]) {
            return false;
        }
    }
    return true;
}
#else
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void utf16_copy_units(uint16_t *dst, const uint16_t *src, uint32_t len) {
    memcpy(dst, src, (size_t)len * sizeof(uint16_t));
}

static bool utf16_units_equal(const uint16_t *lhs, const uint16_t *rhs, uint32_t len) {
    return memcmp(lhs, rhs, (size_t)len * sizeof(uint16_t)) == 0;
}
#endif

static uint32_t utf16_total_size(uint32_t len) {
    /* Trailing NUL code unit included in units[0..=len]. */
    return (uint32_t)(sizeof(flick_utf16_t) + (size_t)len * sizeof(uint16_t));
}

flick_utf16_t *flick_utf16_from_units(const uint16_t *units, uint32_t len) {
    uint32_t total = utf16_total_size(len);
    flick_utf16_t *str = (flick_utf16_t *)flick_rc_alloc(total, FLICK_TAG_UTF16, NULL);
    if (str == NULL) {
        return NULL;
    }
    str->len = len;
    str->reserved = 0u;
    if (len > 0u && units != NULL) {
        utf16_copy_units(str->units, units, len);
    }
    str->units[len] = 0u;
    return str;
}

flick_utf16_t *flick_utf16_from_ascii(const char *ascii, uint32_t len) {
    uint32_t total = utf16_total_size(len);
    flick_utf16_t *str = (flick_utf16_t *)flick_rc_alloc(total, FLICK_TAG_UTF16, NULL);
    if (str == NULL) {
        return NULL;
    }
    str->len = len;
    str->reserved = 0u;
    if (ascii != NULL) {
        for (uint32_t i = 0u; i < len; ++i) {
            str->units[i] = (uint16_t)(uint8_t)ascii[i];
        }
    }
    str->units[len] = 0u;
    return str;
}

uint32_t flick_utf16_len(const flick_utf16_t *str) {
    return str != NULL ? str->len : 0u;
}

uint16_t flick_utf16_unit_at(const flick_utf16_t *str, uint32_t index) {
    if (str == NULL || index >= str->len) {
        return 0u;
    }
    return str->units[index];
}

flick_utf16_t *flick_utf16_slice(const flick_utf16_t *str, uint32_t start, uint32_t end) {
    if (str == NULL) {
        return flick_utf16_from_units(NULL, 0u);
    }
    if (start > str->len) {
        start = str->len;
    }
    if (end > str->len) {
        end = str->len;
    }
    if (end <= start) {
        return flick_utf16_from_units(NULL, 0u);
    }
    if (start == 0u && end == str->len && (str->header.flags & FLICK_FLAG_ARENA) == 0u) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    return flick_utf16_from_units(str->units + start, end - start);
}

flick_utf16_t *flick_utf16_slice_i32(const flick_utf16_t *str, int32_t start, int32_t end) {
    if (str == NULL) {
        return flick_utf16_from_units(NULL, 0u);
    }
    int32_t len = (int32_t)str->len;
    if (start < 0) {
        start += len;
        if (start < 0) {
            start = 0;
        }
    } else if (start > len) {
        start = len;
    }
    if (end < 0) {
        end += len;
        if (end < 0) {
            end = 0;
        }
    } else if (end > len) {
        end = len;
    }
    if (end <= start) {
        return flick_utf16_from_units(NULL, 0u);
    }
    if (start == 0 && end == len && (str->header.flags & FLICK_FLAG_ARENA) == 0u) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    return flick_utf16_from_units(str->units + (uint32_t)start, (uint32_t)(end - start));
}

int32_t flick_utf16_index_of(const flick_utf16_t *haystack, const flick_utf16_t *needle) {
    uint32_t hlen = haystack != NULL ? haystack->len : 0u;
    uint32_t nlen = needle != NULL ? needle->len : 0u;
    if (nlen == 0u) {
        return 0;
    }
    if (nlen > hlen) {
        return -1;
    }
    if (nlen == 1u) {
        uint16_t target = needle->units[0];
        const uint16_t *u = haystack->units;
        for (uint32_t i = 0u; i < hlen; ++i) {
            if (u[i] == target) {
                return (int32_t)i;
            }
        }
        return -1;
    }
    uint32_t limit = hlen - nlen;
    uint16_t first = needle->units[0];
    for (uint32_t i = 0u; i <= limit; ++i) {
        if (haystack->units[i] == first && utf16_units_equal(haystack->units + i, needle->units, nlen)) {
            return (int32_t)i;
        }
    }
    return -1;
}

int32_t flick_utf16_last_index_of(const flick_utf16_t *haystack, const flick_utf16_t *needle) {
    uint32_t hlen = haystack != NULL ? haystack->len : 0u;
    uint32_t nlen = needle != NULL ? needle->len : 0u;
    if (nlen == 0u) {
        return (int32_t)hlen;
    }
    if (nlen > hlen) {
        return -1;
    }
    uint32_t i = hlen - nlen;
    for (;;) {
        if (utf16_units_equal(haystack->units + i, needle->units, nlen)) {
            return (int32_t)i;
        }
        if (i == 0u) {
            break;
        }
        i -= 1u;
    }
    return -1;
}

flick_utf16_t *flick_utf16_concat(const flick_utf16_t *lhs, const flick_utf16_t *rhs) {
    uint32_t a_len = lhs != NULL ? lhs->len : 0u;
    uint32_t b_len = rhs != NULL ? rhs->len : 0u;
    uint32_t out_len = a_len + b_len;
    flick_utf16_t *out = (flick_utf16_t *)flick_rc_alloc(
        utf16_total_size(out_len),
        FLICK_TAG_UTF16,
        NULL
    );
    if (out == NULL) {
        return NULL;
    }
    out->len = out_len;
    out->reserved = out_len;
    if (a_len > 0u) {
        utf16_copy_units(out->units, lhs->units, a_len);
    }
    if (b_len > 0u) {
        utf16_copy_units(out->units + a_len, rhs->units, b_len);
    }
    out->units[out_len] = 0u;
    return out;
}

flick_utf16_t *flick_utf16_concat_owned(flick_utf16_t *lhs, const flick_utf16_t *rhs) {
    uint32_t b_len = rhs != NULL ? rhs->len : 0u;
    if (b_len == 0u) {
        if (lhs != NULL) {
            return lhs;
        }
        return flick_utf16_from_units(NULL, 0u);
    }
    uint32_t a_len = lhs != NULL ? lhs->len : 0u;
    if (a_len == 0u) {
        if (lhs != NULL) {
            flick_rc_release(&lhs->header);
        }
        (void)flick_rc_retain(&((flick_utf16_t *)rhs)->header);
        return (flick_utf16_t *)rhs;
    }
    uint32_t out_len = a_len + b_len;
    bool unique_mutable = lhs != rhs
        && (lhs->header.flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) == 0u
        && __atomic_load_n(&lhs->header.rc, __ATOMIC_ACQUIRE) == 1u;
    if (unique_mutable) {
        uint32_t cap = lhs->reserved >= a_len ? lhs->reserved : a_len;
        if (out_len <= cap) {
            utf16_copy_units(lhs->units + a_len, rhs->units, b_len);
            lhs->len = out_len;
            lhs->units[out_len] = 0u;
            return lhs;
        }
        uint32_t new_cap = cap < 32u ? 32u : cap * 2u;
        if (new_cap < out_len) {
            new_cap = out_len;
        }
        flick_utf16_t *out = (flick_utf16_t *)flick_rc_alloc(
            utf16_total_size(new_cap),
            FLICK_TAG_UTF16,
            NULL
        );
        if (out == NULL) {
            flick_rc_release(&lhs->header);
            return NULL;
        }
        out->len = out_len;
        out->reserved = new_cap;
        utf16_copy_units(out->units, lhs->units, a_len);
        utf16_copy_units(out->units + a_len, rhs->units, b_len);
        out->units[out_len] = 0u;
        flick_rc_release(&lhs->header);
        return out;
    }
    if (out_len < 16u) {
        flick_utf16_t *out = (flick_utf16_t *)flick_rc_alloc(
            utf16_total_size(16u), FLICK_TAG_UTF16, NULL
        );
        if (out != NULL) {
            out->len = out_len;
            out->reserved = 16u;
            utf16_copy_units(out->units, lhs->units, a_len);
            utf16_copy_units(out->units + a_len, rhs->units, b_len);
            out->units[out_len] = 0u;
        }
        flick_rc_release(&lhs->header);
        return out;
    }
    flick_utf16_t *out = flick_utf16_concat(lhs, rhs);
    flick_rc_release(&lhs->header);
    return out;
}

bool flick_utf16_eq(const flick_utf16_t *lhs, const flick_utf16_t *rhs) {
    if (lhs == rhs) {
        return true;
    }
    uint32_t a_len = lhs != NULL ? lhs->len : 0u;
    uint32_t b_len = rhs != NULL ? rhs->len : 0u;
    if (a_len != b_len) {
        return false;
    }
    if (a_len == 0u) {
        return true;
    }
    return utf16_units_equal(lhs->units, rhs->units, a_len);
}

int32_t flick_utf16_cmp(const flick_utf16_t *lhs, const flick_utf16_t *rhs) {
    uint32_t a_len = lhs != NULL ? lhs->len : 0u;
    uint32_t b_len = rhs != NULL ? rhs->len : 0u;
    uint32_t min_len = a_len < b_len ? a_len : b_len;
    for (uint32_t i = 0u; i < min_len; ++i) {
        if (lhs->units[i] < rhs->units[i]) {
            return -1;
        }
        if (lhs->units[i] > rhs->units[i]) {
            return 1;
        }
    }
    if (a_len < b_len) {
        return -1;
    }
    if (a_len > b_len) {
        return 1;
    }
    return 0;
}

uint64_t flick_utf16_hash(const flick_utf16_t *str) {
    /* Deterministic FNV-1a 64-bit over UTF-16 code units. */
    uint64_t hash = UINT64_C(14695981039346656037);
    if (str == NULL) {
        return hash;
    }
    for (uint32_t i = 0u; i < str->len; ++i) {
        hash ^= (uint64_t)(str->units[i] & 0xFFu);
        hash *= UINT64_C(1099511628211);
        hash ^= (uint64_t)(str->units[i] >> 8u);
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

static const char g_digit_pairs[201] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static uint32_t format_u64_rev(uint64_t mag, uint16_t *rev) {
    uint32_t rlen = 0u;
    while (mag >= 100u) {
        uint64_t q = mag / 100u;
        uint32_t rem = (uint32_t)(mag - q * 100u) * 2u;
        rev[rlen++] = (uint16_t)(unsigned char)g_digit_pairs[rem + 1u];
        rev[rlen++] = (uint16_t)(unsigned char)g_digit_pairs[rem];
        mag = q;
    }
    if (mag >= 10u) {
        uint32_t rem = (uint32_t)mag * 2u;
        rev[rlen++] = (uint16_t)(unsigned char)g_digit_pairs[rem + 1u];
        rev[rlen++] = (uint16_t)(unsigned char)g_digit_pairs[rem];
    } else {
        rev[rlen++] = (uint16_t)('0' + (uint32_t)mag);
    }
    return rlen;
}

flick_utf16_t *flick_utf16_prefix_i64(const char *prefix, uint32_t prefix_len, int64_t value) {
    bool neg = value < 0;
    uint64_t mag = neg ? ((uint64_t)(-(value + 1)) + 1u) : (uint64_t)value;
    uint16_t rev[24];
    uint32_t rlen = format_u64_rev(mag, rev);
    uint32_t total_len = prefix_len + (neg ? 1u : 0u) + rlen;
    flick_utf16_t *str = (flick_utf16_t *)flick_rc_alloc(
        utf16_total_size(total_len), FLICK_TAG_UTF16, NULL
    );
    if (str == NULL) {
        return NULL;
    }
    str->len = total_len;
    str->reserved = 0u;
    uint32_t pos = 0u;
    for (uint32_t i = 0u; i < prefix_len; ++i) {
        str->units[pos++] = (uint16_t)(unsigned char)prefix[i];
    }
    if (neg) {
        str->units[pos++] = (uint16_t)'-';
    }
    while (rlen > 0u) {
        str->units[pos++] = rev[--rlen];
    }
    str->units[pos] = 0u;
    return str;
}

flick_utf16_t *flick_utf16_from_i64(int64_t value) {
    return flick_utf16_prefix_i64(NULL, 0u, value);
}

flick_utf16_t *flick_utf16_from_u64(uint64_t value) {
    uint16_t rev[24];
    uint32_t rlen = format_u64_rev(value, rev);
    flick_utf16_t *str = (flick_utf16_t *)flick_rc_alloc(
        utf16_total_size(rlen), FLICK_TAG_UTF16, NULL
    );
    if (str == NULL) {
        return NULL;
    }
    str->len = rlen;
    str->reserved = 0u;
    uint32_t pos = 0u;
    while (rlen > 0u) {
        str->units[pos++] = rev[--rlen];
    }
    str->units[pos] = 0u;
    return str;
}

static bool is_js_space_u16(uint16_t u) {
    return u == 0x09u || u == 0x0Au || u == 0x0Bu || u == 0x0Cu || u == 0x0Du
        || u == 0x20u || u == 0xA0u || u == 0xFEFFu || u == 0x1680u
        || (u >= 0x2000u && u <= 0x200Au) || u == 0x2028u || u == 0x2029u
        || u == 0x202Fu || u == 0x205Fu || u == 0x3000u;
}

static bool ascii_eq_u16(const uint16_t *u, uint32_t len, const char *lit) {
    uint32_t i = 0u;
    while (lit[i] != '\0') {
        if (i >= len || u[i] != (uint16_t)(uint8_t)lit[i]) {
            return false;
        }
        ++i;
    }
    return i == len;
}

int32_t flick_utf16_to_f64(const flick_utf16_t *str, double *out) {
    if (str == NULL || out == NULL) {
        return 0;
    }
    uint32_t lo = 0u;
    uint32_t hi = str->len;
    while (lo < hi && is_js_space_u16(str->units[lo])) {
        ++lo;
    }
    while (hi > lo && is_js_space_u16(str->units[hi - 1u])) {
        --hi;
    }
    uint32_t n = hi - lo;
    if (n == 0u) {
        return 0;
    }
    const uint16_t *u = str->units + lo;
    if (ascii_eq_u16(u, n, "NaN")) {
        union { uint64_t bits; double d; } q;
        q.bits = UINT64_C(0x7FF8000000000000);
        *out = q.d;
        return 1;
    }
    if (ascii_eq_u16(u, n, "Infinity") || ascii_eq_u16(u, n, "+Infinity")) {
        union { uint64_t bits; double d; } inf;
        inf.bits = UINT64_C(0x7FF0000000000000);
        *out = inf.d;
        return 1;
    }
    if (ascii_eq_u16(u, n, "-Infinity")) {
        union { uint64_t bits; double d; } inf;
        inf.bits = UINT64_C(0xFFF0000000000000);
        *out = inf.d;
        return 1;
    }
    /* Radix literals: 0x / 0b / 0o (unsigned, no sign per JS Number syntax). */
    if (n >= 3u && u[0] == '0' && (u[1] == 'x' || u[1] == 'X' || u[1] == 'b'
            || u[1] == 'B' || u[1] == 'o' || u[1] == 'O')) {
        uint32_t base = (u[1] == 'x' || u[1] == 'X') ? 16u
            : ((u[1] == 'b' || u[1] == 'B') ? 2u : 8u);
        double acc = 0.0;
        for (uint32_t i = 2u; i < n; ++i) {
            uint16_t c = u[i];
            uint32_t d = 99u;
            if (c >= '0' && c <= '9') d = (uint32_t)(c - '0');
            else if (c >= 'a' && c <= 'f') d = 10u + (uint32_t)(c - 'a');
            else if (c >= 'A' && c <= 'F') d = 10u + (uint32_t)(c - 'A');
            if (d >= base) {
                return 0;
            }
            acc = acc * (double)base + (double)d;
        }
        *out = acc;
        return 1;
    }
    /* Validate JS decimal syntax strictly before parsing. */
    uint32_t i = 0u;
    if (u[i] == '+' || u[i] == '-') {
        ++i;
    }
    uint32_t int_digits = 0u;
    uint32_t frac_digits = 0u;
    while (i < n && u[i] >= '0' && u[i] <= '9') {
        ++int_digits;
        ++i;
    }
    if (i < n && u[i] == '.') {
        ++i;
        while (i < n && u[i] >= '0' && u[i] <= '9') {
            ++frac_digits;
            ++i;
        }
    }
    if (int_digits == 0u && frac_digits == 0u) {
        return 0;
    }
    if (i < n && (u[i] == 'e' || u[i] == 'E')) {
        ++i;
        if (i < n && (u[i] == '+' || u[i] == '-')) {
            ++i;
        }
        uint32_t exp_digits = 0u;
        while (i < n && u[i] >= '0' && u[i] <= '9') {
            ++exp_digits;
            ++i;
        }
        if (exp_digits == 0u) {
            return 0;
        }
    }
    if (i != n) {
        return 0;
    }
#ifdef __wasm__
    double sign = 1.0;
    uint32_t p = 0u;
    if (u[p] == '-') { sign = -1.0; ++p; }
    else if (u[p] == '+') { ++p; }
    double val = 0.0;
    while (p < n && u[p] >= '0' && u[p] <= '9') {
        val = val * 10.0 + (double)(u[p++] - '0');
    }
    int32_t exp10 = 0;
    if (p < n && u[p] == '.') {
        ++p;
        while (p < n && u[p] >= '0' && u[p] <= '9') {
            val = val * 10.0 + (double)(u[p++] - '0');
            exp10 -= 1;
        }
    }
    if (p < n && (u[p] == 'e' || u[p] == 'E')) {
        ++p;
        int32_t esign = 1;
        if (p < n && u[p] == '-') { esign = -1; ++p; }
        else if (p < n && u[p] == '+') { ++p; }
        int32_t ev = 0;
        while (p < n && u[p] >= '0' && u[p] <= '9') {
            if (ev < 10000) ev = ev * 10 + (int32_t)(u[p] - '0');
            ++p;
        }
        exp10 += esign * ev;
    }
    while (exp10 > 0) { val *= 10.0; exp10 -= 1; }
    while (exp10 < 0) { val *= 0.1; exp10 += 1; }
    *out = sign * val;
    return 1;
#else
    char tmp[128];
    char *buf = tmp;
    if (n >= sizeof(tmp)) {
        buf = (char *)malloc((size_t)n + 1u);
        if (buf == NULL) {
            return 0;
        }
    }
    for (uint32_t k = 0u; k < n; ++k) {
        buf[k] = (char)(uint8_t)u[k];
    }
    buf[n] = '\0';
    char *end = NULL;
    double parsed = strtod(buf, &end);
    bool ok = (end == buf + n);
    if (buf != tmp) {
        free(buf);
    }
    if (!ok) {
        return 0;
    }
    *out = parsed;
    return 1;
#endif
}

flick_utf16_t *flick_utf16_from_f64(double value) {
    union { double d; uint64_t u; } conv;
    conv.d = value;
    uint64_t abs_bits = conv.u & UINT64_C(0x7FFFFFFFFFFFFFFF);
    if (abs_bits > UINT64_C(0x7FF0000000000000)) {
        return flick_utf16_from_ascii("NaN", 3u);
    }
    if (abs_bits == UINT64_C(0x7FF0000000000000)) {
        return (conv.u >> 63u) ? flick_utf16_from_ascii("-Infinity", 9u)
                               : flick_utf16_from_ascii("Infinity", 8u);
    }
    if (abs_bits == 0u) {
        return flick_utf16_from_ascii("0", 1u);
    }
    if (value >= -9007199254740992.0 && value <= 9007199254740992.0) {
        int64_t iv = (int64_t)value;
        if ((double)iv == value) {
            return flick_utf16_from_i64(iv);
        }
    }
    double abs_val = value < 0.0 ? -value : value;
    if (abs_val >= 1e-3 && abs_val < 1e12) {
        double scaled = abs_val * 1000.0;
        uint64_t imag = (uint64_t)scaled;
        if ((double)imag == scaled && ((double)imag / 1000.0) == abs_val) {
            uint64_t int_part = imag / 1000u;
            uint32_t frac = (uint32_t)(imag % 1000u);
            if (frac == 0u) {
                return flick_utf16_from_i64(value < 0.0 ? -(int64_t)int_part : (int64_t)int_part);
            }
            uint32_t fdigits = 3u;
            while ((frac % 10u) == 0u) {
                frac /= 10u;
                fdigits -= 1u;
            }
            uint16_t irev[24];
            uint32_t ilen = format_u64_rev(int_part, irev);
            bool neg = value < 0.0;
            uint32_t total_len = (neg ? 1u : 0u) + ilen + 1u + fdigits;
            flick_utf16_t *out = (flick_utf16_t *)flick_rc_alloc(
                utf16_total_size(total_len), FLICK_TAG_UTF16, NULL
            );
            if (out == NULL) {
                return NULL;
            }
            out->len = total_len;
            out->reserved = 0u;
            uint32_t pos = 0u;
            if (neg) {
                out->units[pos++] = (uint16_t)'-';
            }
            while (ilen > 0u) {
                out->units[pos++] = irev[--ilen];
            }
            out->units[pos++] = (uint16_t)'.';
            uint32_t fpos = pos + fdigits;
            for (uint32_t k = 0u; k < fdigits; ++k) {
                out->units[--fpos] = (uint16_t)('0' + (frac % 10u));
                frac /= 10u;
            }
            out->units[total_len] = 0u;
            return out;
        }
    }
#ifdef __wasm__
    return flick_utf16_from_i64((int64_t)value);
#else
    char buf[64];
    int len = snprintf(buf, sizeof(buf), "%.15g", value);
    if (len < 0) {
        return flick_utf16_from_ascii("0", 1u);
    }
    if (strtod(buf, NULL) != value) {
        len = snprintf(buf, sizeof(buf), "%.17g", value);
    }
    return flick_utf16_from_ascii(buf, (uint32_t)len);
#endif
}
