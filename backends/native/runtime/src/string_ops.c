/*
 * Linear-time C99 UTF-16 string operations (`join`, `split`, `replace_all`,
 * `trim`, ASCII fast-path `to_upper`/`to_lower`, prefix/suffix/contains/repeat).
 * Freestanding-safe for both native and wasm32 targets.
 */
#include "flick_native_ext.h"

#ifdef __wasm__
static void str_ops_copy(uint16_t *dst, const uint16_t *src, uint32_t len) {
    for (uint32_t i = 0u; i < len; ++i) {
        dst[i] = src[i];
    }
}

static bool str_ops_eq(const uint16_t *a, const uint16_t *b, uint32_t len) {
    for (uint32_t i = 0u; i < len; ++i) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}
#else
#include <string.h>
static void str_ops_copy(uint16_t *dst, const uint16_t *src, uint32_t len) {
    if (len > 0u) {
        memcpy(dst, src, (size_t)len * sizeof(uint16_t));
    }
}

static bool str_ops_eq(const uint16_t *a, const uint16_t *b, uint32_t len) {
    return len == 0u || memcmp(a, b, (size_t)len * sizeof(uint16_t)) == 0;
}
#endif

static flick_utf16_t *str_ops_alloc(uint32_t len) {
    uint32_t total = (uint32_t)(sizeof(flick_utf16_t) + (size_t)len * sizeof(uint16_t));
    flick_utf16_t *out = (flick_utf16_t *)flick_rc_alloc(total, FLICK_TAG_UTF16, NULL);
    if (out == NULL) {
        return NULL;
    }
    out->len = len;
    out->reserved = len;
    out->units[len] = 0u;
    return out;
}

static bool str_ops_is_js_space(uint16_t c) {
    return (c >= 9u && c <= 13u)
        || c == 32u
        || c == 160u
        || c == 5760u
        || (c >= 8192u && c <= 8202u)
        || c == 8232u
        || c == 8233u
        || c == 8239u
        || c == 8287u
        || c == 12288u
        || c == 65279u;
}

flick_utf16_t *flick_utf16_join(const flick_utf16_t *sep, const flick_array_t *list) {
    uint32_t count = list != NULL ? list->len : 0u;
    if (count == 0u) {
        return str_ops_alloc(0u);
    }
    flick_utf16_t *const *elems = (flick_utf16_t *const *)list->data;
    if (count == 1u) {
        flick_utf16_t *only = elems[0];
        if (only == NULL) {
            return str_ops_alloc(0u);
        }
        (void)flick_rc_retain(&only->header);
        return only;
    }
    uint32_t sep_len = sep != NULL ? sep->len : 0u;
    uint64_t total = (uint64_t)(count - 1u) * (uint64_t)sep_len;
    for (uint32_t i = 0u; i < count; ++i) {
        if (elems[i] != NULL) {
            total += (uint64_t)elems[i]->len;
        }
    }
    flick_utf16_t *out = str_ops_alloc((uint32_t)total);
    if (out == NULL) {
        return NULL;
    }
    uint16_t *dst = out->units;
    for (uint32_t i = 0u; i < count; ++i) {
        if (i > 0u && sep_len > 0u) {
            str_ops_copy(dst, sep->units, sep_len);
            dst += sep_len;
        }
        flick_utf16_t *part = elems[i];
        if (part != NULL && part->len > 0u) {
            str_ops_copy(dst, part->units, part->len);
            dst += part->len;
        }
    }
    out->units[out->len] = 0u;
    return out;
}

flick_array_t *flick_utf16_split(const flick_utf16_t *sep, const flick_utf16_t *str) {
    uint32_t slen = str != NULL ? str->len : 0u;
    uint32_t plen = sep != NULL ? sep->len : 0u;
    const uint16_t *su = str != NULL ? str->units : NULL;
    const uint16_t *pu = sep != NULL ? sep->units : NULL;

    if (plen == 0u) {
        if (slen == 0u) {
            flick_array_t *arr = flick_array_new(
                1u, 1u, (uint32_t)sizeof(flick_header_t *), (uint32_t)FLICK_ELEM_PTR, FLICK_TAG_LIST
            );
            if (arr != NULL) {
                flick_utf16_t *empty = str_ops_alloc(0u);
                flick_array_store_ptr(arr, 0u, empty != NULL ? &empty->header : NULL);
            }
            return arr;
        }
        flick_array_t *arr = flick_array_new(
            slen, slen, (uint32_t)sizeof(flick_header_t *), (uint32_t)FLICK_ELEM_PTR, FLICK_TAG_LIST
        );
        if (arr == NULL) {
            return NULL;
        }
        for (uint32_t i = 0u; i < slen; ++i) {
            flick_utf16_t *ch = flick_utf16_from_units(su + i, 1u);
            flick_array_store_ptr(arr, i, ch != NULL ? &ch->header : NULL);
        }
        return arr;
    }

    uint32_t parts = 1u;
    if (plen == 1u) {
        uint16_t c = pu[0];
        for (uint32_t i = 0u; i < slen; ++i) {
            if (su[i] == c) {
                parts += 1u;
            }
        }
    } else if (plen <= slen) {
        uint32_t i = 0u;
        uint32_t limit = slen - plen;
        while (i <= limit) {
            if (su[i] == pu[0] && str_ops_eq(su + i, pu, plen)) {
                parts += 1u;
                i += plen;
            } else {
                i += 1u;
            }
        }
    }

    flick_array_t *arr = flick_array_new(
        parts, parts, (uint32_t)sizeof(flick_header_t *), (uint32_t)FLICK_ELEM_PTR, FLICK_TAG_LIST
    );
    if (arr == NULL) {
        return NULL;
    }
    flick_header_t **slots = (flick_header_t **)arr->data;
    uint32_t out_idx = 0u;
    uint32_t start = 0u;
    if (plen == 1u) {
        uint16_t c = pu[0];
        for (uint32_t i = 0u; i < slen; ++i) {
            if (su[i] == c) {
                flick_utf16_t *piece = flick_utf16_from_units(su + start, i - start);
                slots[out_idx++] = piece != NULL ? &piece->header : NULL;
                start = i + 1u;
            }
        }
    } else if (plen <= slen) {
        uint32_t i = 0u;
        uint32_t limit = slen - plen;
        while (i <= limit) {
            if (su[i] == pu[0] && str_ops_eq(su + i, pu, plen)) {
                flick_utf16_t *piece = flick_utf16_from_units(su + start, i - start);
                slots[out_idx++] = piece != NULL ? &piece->header : NULL;
                i += plen;
                start = i;
            } else {
                i += 1u;
            }
        }
    }
    flick_utf16_t *tail = flick_utf16_from_units(su + start, slen - start);
    slots[out_idx] = tail != NULL ? &tail->header : NULL;
    return arr;
}

flick_utf16_t *flick_utf16_replace_all(
    const flick_utf16_t *pattern,
    const flick_utf16_t *replacement,
    const flick_utf16_t *str
) {
    uint32_t slen = str != NULL ? str->len : 0u;
    uint32_t plen = pattern != NULL ? pattern->len : 0u;
    uint32_t rlen = replacement != NULL ? replacement->len : 0u;
    const uint16_t *su = str != NULL ? str->units : NULL;
    const uint16_t *pu = pattern != NULL ? pattern->units : NULL;
    const uint16_t *ru = replacement != NULL ? replacement->units : NULL;

    if (plen == 0u) {
        uint64_t total = (uint64_t)slen + (uint64_t)(slen + 1u) * (uint64_t)rlen;
        flick_utf16_t *out = str_ops_alloc((uint32_t)total);
        if (out == NULL) {
            return NULL;
        }
        uint16_t *dst = out->units;
        for (uint32_t i = 0u; i < slen; ++i) {
            if (rlen > 0u) {
                str_ops_copy(dst, ru, rlen);
                dst += rlen;
            }
            *dst++ = su[i];
        }
        if (rlen > 0u) {
            str_ops_copy(dst, ru, rlen);
            dst += rlen;
        }
        *dst = 0u;
        return out;
    }

    uint32_t matches = 0u;
    if (plen == 1u) {
        uint16_t c = pu[0];
        for (uint32_t i = 0u; i < slen; ++i) {
            if (su[i] == c) {
                matches += 1u;
            }
        }
    } else if (plen <= slen) {
        uint32_t i = 0u;
        uint32_t limit = slen - plen;
        while (i <= limit) {
            if (su[i] == pu[0] && str_ops_eq(su + i, pu, plen)) {
                matches += 1u;
                i += plen;
            } else {
                i += 1u;
            }
        }
    }
    if (matches == 0u) {
        if (str == NULL) {
            return str_ops_alloc(0u);
        }
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }

    uint64_t total = (uint64_t)slen - (uint64_t)matches * (uint64_t)plen
        + (uint64_t)matches * (uint64_t)rlen;
    flick_utf16_t *out = str_ops_alloc((uint32_t)total);
    if (out == NULL) {
        return NULL;
    }
    uint16_t *dst = out->units;
    uint32_t start = 0u;
    if (plen == 1u) {
        uint16_t c = pu[0];
        for (uint32_t i = 0u; i < slen; ++i) {
            if (su[i] == c) {
                uint32_t chunk = i - start;
                if (chunk > 0u) {
                    str_ops_copy(dst, su + start, chunk);
                    dst += chunk;
                }
                if (rlen > 0u) {
                    str_ops_copy(dst, ru, rlen);
                    dst += rlen;
                }
                start = i + 1u;
            }
        }
    } else {
        uint32_t i = 0u;
        uint32_t limit = slen - plen;
        while (i <= limit) {
            if (su[i] == pu[0] && str_ops_eq(su + i, pu, plen)) {
                uint32_t chunk = i - start;
                if (chunk > 0u) {
                    str_ops_copy(dst, su + start, chunk);
                    dst += chunk;
                }
                if (rlen > 0u) {
                    str_ops_copy(dst, ru, rlen);
                    dst += rlen;
                }
                i += plen;
                start = i;
            } else {
                i += 1u;
            }
        }
    }
    uint32_t tail_len = slen - start;
    if (tail_len > 0u) {
        str_ops_copy(dst, su + start, tail_len);
        dst += tail_len;
    }
    *dst = 0u;
    return out;
}

flick_utf16_t *flick_utf16_trim_start(const flick_utf16_t *str) {
    if (str == NULL || str->len == 0u) {
        return str_ops_alloc(0u);
    }
    uint32_t lo = 0u;
    while (lo < str->len && str_ops_is_js_space(str->units[lo])) {
        lo += 1u;
    }
    if (lo == 0u) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    return flick_utf16_from_units(str->units + lo, str->len - lo);
}

flick_utf16_t *flick_utf16_trim_end(const flick_utf16_t *str) {
    if (str == NULL || str->len == 0u) {
        return str_ops_alloc(0u);
    }
    uint32_t hi = str->len;
    while (hi > 0u && str_ops_is_js_space(str->units[hi - 1u])) {
        hi -= 1u;
    }
    if (hi == str->len) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    return flick_utf16_from_units(str->units, hi);
}

flick_utf16_t *flick_utf16_trim(const flick_utf16_t *str) {
    if (str == NULL || str->len == 0u) {
        return str_ops_alloc(0u);
    }
    uint32_t lo = 0u;
    uint32_t hi = str->len;
    while (lo < hi && str_ops_is_js_space(str->units[lo])) {
        lo += 1u;
    }
    while (hi > lo && str_ops_is_js_space(str->units[hi - 1u])) {
        hi -= 1u;
    }
    if (lo == 0u && hi == str->len) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    return flick_utf16_from_units(str->units + lo, hi - lo);
}

flick_utf16_t *flick_utf16_to_upper_ascii(const flick_utf16_t *str) {
    if (str == NULL || str->len == 0u) {
        return str_ops_alloc(0u);
    }
    uint32_t len = str->len;
    const uint16_t *src = str->units;
    bool has_lower = false;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = src[i];
        if (c >= 0x80u) {
            return NULL;
        }
        if (c >= 'a' && c <= 'z') {
            has_lower = true;
        }
    }
    if (!has_lower) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    flick_utf16_t *out = str_ops_alloc(len);
    if (out == NULL) {
        return NULL;
    }
    uint16_t *dst = out->units;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = src[i];
        dst[i] = (c >= 'a' && c <= 'z') ? (uint16_t)(c - 32u) : c;
    }
    dst[len] = 0u;
    return out;
}

flick_utf16_t *flick_utf16_to_lower_ascii(const flick_utf16_t *str) {
    if (str == NULL || str->len == 0u) {
        return str_ops_alloc(0u);
    }
    uint32_t len = str->len;
    const uint16_t *src = str->units;
    bool has_upper = false;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = src[i];
        if (c >= 0x80u) {
            return NULL;
        }
        if (c >= 'A' && c <= 'Z') {
            has_upper = true;
        }
    }
    if (!has_upper) {
        (void)flick_rc_retain(&((flick_utf16_t *)str)->header);
        return (flick_utf16_t *)str;
    }
    flick_utf16_t *out = str_ops_alloc(len);
    if (out == NULL) {
        return NULL;
    }
    uint16_t *dst = out->units;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = src[i];
        dst[i] = (c >= 'A' && c <= 'Z') ? (uint16_t)(c + 32u) : c;
    }
    dst[len] = 0u;
    return out;
}

bool flick_utf16_starts_with(const flick_utf16_t *prefix, const flick_utf16_t *str) {
    uint32_t plen = prefix != NULL ? prefix->len : 0u;
    uint32_t slen = str != NULL ? str->len : 0u;
    if (plen > slen) {
        return false;
    }
    return plen == 0u || str_ops_eq(str->units, prefix->units, plen);
}

bool flick_utf16_ends_with(const flick_utf16_t *suffix, const flick_utf16_t *str) {
    uint32_t plen = suffix != NULL ? suffix->len : 0u;
    uint32_t slen = str != NULL ? str->len : 0u;
    if (plen > slen) {
        return false;
    }
    return plen == 0u || str_ops_eq(str->units + (slen - plen), suffix->units, plen);
}

bool flick_utf16_contains(const flick_utf16_t *needle, const flick_utf16_t *str) {
    return flick_utf16_index_of(str, needle) >= 0;
}

flick_utf16_t *flick_utf16_repeat(int32_t count, const flick_utf16_t *str) {
    if (count <= 0 || str == NULL || str->len == 0u) {
        return str_ops_alloc(0u);
    }
    uint32_t n = (uint32_t)count;
    uint32_t slen = str->len;
    flick_utf16_t *out = str_ops_alloc(n * slen);
    if (out == NULL) {
        return NULL;
    }
    uint16_t *dst = out->units;
    for (uint32_t i = 0u; i < n; ++i) {
        str_ops_copy(dst, str->units, slen);
        dst += slen;
    }
    *dst = 0u;
    return out;
}

flick_utf16_t *flick_utf16_quote_json(const flick_utf16_t *str) {
    uint32_t len = str != NULL ? str->len : 0u;
    const uint16_t *src = str != NULL ? str->units : NULL;
    uint32_t out_len = 2u;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = src[i];
        if (c == '"' || c == '\\' || c == '\b' || c == '\f' || c == '\n' || c == '\r' || c == '\t') {
            out_len += 2u;
        } else if (c < 0x20u) {
            out_len += 6u;
        } else if (c >= 0xD800u && c <= 0xDBFFu) {
            if (i + 1u < len && src[i + 1u] >= 0xDC00u && src[i + 1u] <= 0xDFFFu) {
                out_len += 2u;
                i += 1u;
            } else {
                out_len += 6u;
            }
        } else if (c >= 0xDC00u && c <= 0xDFFFu) {
            out_len += 6u;
        } else {
            out_len += 1u;
        }
    }
    flick_utf16_t *out = str_ops_alloc(out_len);
    if (out == NULL) {
        return NULL;
    }
    static const char hex[] = "0123456789abcdef";
    uint16_t *dst = out->units;
    *dst++ = '"';
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = src[i];
        if (c == '"' || c == '\\') {
            *dst++ = '\\'; *dst++ = c;
        } else if (c == '\b') {
            *dst++ = '\\'; *dst++ = 'b';
        } else if (c == '\f') {
            *dst++ = '\\'; *dst++ = 'f';
        } else if (c == '\n') {
            *dst++ = '\\'; *dst++ = 'n';
        } else if (c == '\r') {
            *dst++ = '\\'; *dst++ = 'r';
        } else if (c == '\t') {
            *dst++ = '\\'; *dst++ = 't';
        } else if (c < 0x20u) {
            *dst++ = '\\'; *dst++ = 'u'; *dst++ = '0'; *dst++ = '0';
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 4u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[c & 0xFu];
        } else if (c >= 0xD800u && c <= 0xDBFFu) {
            if (i + 1u < len && src[i + 1u] >= 0xDC00u && src[i + 1u] <= 0xDFFFu) {
                *dst++ = c;
                *dst++ = src[i + 1u];
                i += 1u;
            } else {
                *dst++ = '\\'; *dst++ = 'u';
                *dst++ = (uint16_t)(uint8_t)hex[(c >> 12u) & 0xFu];
                *dst++ = (uint16_t)(uint8_t)hex[(c >> 8u) & 0xFu];
                *dst++ = (uint16_t)(uint8_t)hex[(c >> 4u) & 0xFu];
                *dst++ = (uint16_t)(uint8_t)hex[c & 0xFu];
            }
        } else if (c >= 0xDC00u && c <= 0xDFFFu) {
            *dst++ = '\\'; *dst++ = 'u';
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 12u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 8u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 4u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[c & 0xFu];
        } else {
            *dst++ = c;
        }
    }
    *dst++ = '"';
    *dst = 0u;
    return out;
}
