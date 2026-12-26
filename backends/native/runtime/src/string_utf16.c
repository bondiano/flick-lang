/*
 * Immutable UTF-16 strings (BMP + surrogate code units) matching Flick's
 * cross-target string indexing, slicing, equality, ordering, and hashing.
 */
#include "flick_native.h"

#include <string.h>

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
        memcpy(str->units, units, (size_t)len * sizeof(uint16_t));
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
    return flick_utf16_from_units(str->units + start, end - start);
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
    out->reserved = 0u;
    if (a_len > 0u) {
        memcpy(out->units, lhs->units, (size_t)a_len * sizeof(uint16_t));
    }
    if (b_len > 0u) {
        memcpy(out->units + a_len, rhs->units, (size_t)b_len * sizeof(uint16_t));
    }
    out->units[out_len] = 0u;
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
    return memcmp(lhs->units, rhs->units, (size_t)a_len * sizeof(uint16_t)) == 0;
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

flick_utf16_t *flick_utf16_from_i64(int64_t value) {
    char buf[32];
    uint32_t pos = 0u;
    uint64_t mag = 0u;
    bool neg = value < 0;
    if (neg) {
        mag = (uint64_t)(-(value + 1)) + 1u;
    } else {
        mag = (uint64_t)value;
    }
    char rev[24];
    uint32_t rlen = 0u;
    do {
        rev[rlen++] = (char)('0' + (mag % 10u));
        mag /= 10u;
    } while (mag != 0u);
    if (neg) {
        buf[pos++] = '-';
    }
    while (rlen > 0u) {
        buf[pos++] = rev[--rlen];
    }
    return flick_utf16_from_ascii(buf, pos);
}
