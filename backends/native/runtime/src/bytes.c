/*
 * Immutable packed Bytes slice (`FLICK_TAG_BYTES`), UTF-8 encode/decode,
 * constant-time equality, and List<Int> conversions. Freestanding C99.
 */
#include "flick_native_ext.h"

#ifdef __wasm__
static void bytes_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = s[i];
    }
}
#else
#include <string.h>
static void bytes_memcpy(void *dst, const void *src, size_t n) {
    if (n > 0u) {
        memcpy(dst, src, n);
    }
}
#endif

static uint32_t bytes_total_size(uint32_t len) {
    return (uint32_t)(sizeof(flick_bytes_t) + (size_t)len);
}

flick_bytes_t *flick_bytes_alloc_uninit(uint32_t len) {
    /* a length is an `Int`, and the size of more would wrap */
    if (len > (uint32_t)INT32_MAX) {
        return NULL;
    }
    flick_bytes_t *b = (flick_bytes_t *)flick_rc_alloc(
        bytes_total_size(len),
        FLICK_TAG_BYTES,
        NULL
    );
    if (b == NULL) {
        return NULL;
    }
    b->len = len;
    b->reserved = 0u;
    b->data[len] = 0u;
    return b;
}

flick_bytes_t *flick_bytes_new(const uint8_t *src, uint32_t len) {
    flick_bytes_t *b = flick_bytes_alloc_uninit(len);
    if (b == NULL) {
        return NULL;
    }
    if (len > 0u && src != NULL) {
        bytes_memcpy(b->data, src, (size_t)len);
    }
    return b;
}

uint32_t flick_bytes_len(const flick_bytes_t *b) {
    return b != NULL ? b->len : 0u;
}

const uint8_t *flick_bytes_data(const flick_bytes_t *b) {
    return b != NULL ? b->data : NULL;
}

#ifdef __wasm__
static bool in_memory(uint32_t address, uint32_t len) {
    return (uint64_t)address + len <= (uint64_t)__builtin_wasm_memory_size(0) * 65536u;
}

/* The data of the `Bytes` at `address`, a number of the host; NULL when no live
 * value is there. */
const uint8_t *flick_cabi_bytes_data(uint32_t address) {
    if (address == 0u || address % 4u != 0u || !in_memory(address, sizeof(flick_bytes_t))) {
        return NULL;
    }
    const flick_bytes_t *b = (const flick_bytes_t *)(uintptr_t)address;
    if (b->header.tag != FLICK_TAG_BYTES || b->header.rc == 0u
        || !in_memory((uint32_t)(uintptr_t)b->data, b->len)) {
        return NULL;
    }
    return b->data;
}

/* Room for `len` bytes that the host writes. */
flick_bytes_t *flick_cabi_bytes_new(uint32_t len) {
    flick_bytes_t *b = flick_bytes_alloc_uninit(len);
    if (b == NULL) {
        __builtin_trap();
    }
    return b;
}

/* The `list<u8>` of a WIT caller. The room for it makes memory grow, so the
 * range is checked before. */
flick_bytes_t *flick_cabi_lift_bytes(uint32_t address, uint32_t len) {
    if (!in_memory(address, len)) {
        __builtin_trap();
    }
    flick_bytes_t *b = flick_cabi_bytes_new(len);
    bytes_memcpy(b->data, (const uint8_t *)(uintptr_t)address, len);
    return b;
}
#endif

int32_t flick_bytes_at(const flick_bytes_t *b, uint32_t index) {
    if (b == NULL || index >= b->len) {
        return 0;
    }
    return (int32_t)b->data[index];
}

bool flick_bytes_get(const flick_bytes_t *b, int32_t index, int32_t *out_byte) {
    if (b == NULL || index < 0 || (uint32_t)index >= b->len) {
        if (out_byte != NULL) {
            *out_byte = 0;
        }
        return false;
    }
    if (out_byte != NULL) {
        *out_byte = (int32_t)b->data[(uint32_t)index];
    }
    return true;
}

flick_bytes_t *flick_bytes_slice(const flick_bytes_t *b, int32_t start, int32_t end) {
    if (b == NULL || start < 0 || end < start || (uint32_t)end > b->len) {
        return NULL;
    }
    uint32_t ustart = (uint32_t)start;
    uint32_t ulen = (uint32_t)(end - start);
    return flick_bytes_new(b->data + ustart, ulen);
}

bool flick_bytes_equal_ct(const flick_bytes_t *lhs, const flick_bytes_t *rhs) {
    uint32_t a_len = lhs != NULL ? lhs->len : 0u;
    uint32_t b_len = rhs != NULL ? rhs->len : 0u;
    if (a_len != b_len) {
        return false;
    }
    uint8_t diff = 0u;
    for (uint32_t i = 0u; i < a_len; ++i) {
        diff |= (uint8_t)(lhs->data[i] ^ rhs->data[i]);
    }
    return diff == 0u;
}

flick_bytes_t *flick_bytes_encode_utf8(const flick_utf16_t *str) {
    uint32_t ulen = str != NULL ? str->len : 0u;
    const uint16_t *units = str != NULL ? str->units : NULL;
    uint32_t out_len = 0u;
    for (uint32_t i = 0u; i < ulen; ++i) {
        uint32_t cp = (uint32_t)units[i];
        if (cp >= 0xD800u && cp <= 0xDBFFu && (i + 1u) < ulen) {
            uint32_t lo = (uint32_t)units[i + 1u];
            if (lo >= 0xDC00u && lo <= 0xDFFFu) {
                out_len += 4u;
                i += 1u;
                continue;
            }
            out_len += 3u;
            continue;
        }
        if (cp >= 0xD800u && cp <= 0xDFFFu) {
            out_len += 3u;
        } else if (cp < 0x80u) {
            out_len += 1u;
        } else if (cp < 0x800u) {
            out_len += 2u;
        } else {
            out_len += 3u;
        }
    }
    flick_bytes_t *out = flick_bytes_alloc_uninit(out_len);
    if (out == NULL) {
        return NULL;
    }
    uint32_t pos = 0u;
    for (uint32_t i = 0u; i < ulen; ++i) {
        uint32_t cp = (uint32_t)units[i];
        if (cp >= 0xD800u && cp <= 0xDBFFu && (i + 1u) < ulen) {
            uint32_t lo = (uint32_t)units[i + 1u];
            if (lo >= 0xDC00u && lo <= 0xDFFFu) {
                cp = 0x10000u + (((cp - 0xD800u) << 10u) | (lo - 0xDC00u));
                i += 1u;
            } else {
                cp = 0xFFFDu;
            }
        } else if (cp >= 0xD800u && cp <= 0xDFFFu) {
            cp = 0xFFFDu;
        }
        if (cp < 0x80u) {
            out->data[pos++] = (uint8_t)cp;
        } else if (cp < 0x800u) {
            out->data[pos++] = (uint8_t)(0xC0u | (cp >> 6u));
            out->data[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else if (cp < 0x10000u) {
            out->data[pos++] = (uint8_t)(0xE0u | (cp >> 12u));
            out->data[pos++] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
            out->data[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else {
            out->data[pos++] = (uint8_t)(0xF0u | (cp >> 18u));
            out->data[pos++] = (uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu));
            out->data[pos++] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
            out->data[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        }
    }
    return out;
}

static bool decode_utf8_step(const uint8_t *data, uint32_t len, uint32_t *idx, uint32_t *cp_out) {
    uint32_t i = *idx;
    uint8_t b0 = data[i];
    if (b0 < 0x80u) {
        *cp_out = b0;
        *idx = i + 1u;
        return true;
    }
    if ((b0 & 0xE0u) == 0xC0u) {
        if (i + 1u >= len) {
            return false;
        }
        uint8_t b1 = data[i + 1u];
        if ((b1 & 0xC0u) != 0x80u) {
            return false;
        }
        uint32_t cp = (((uint32_t)(b0 & 0x1Fu)) << 6u) | (uint32_t)(b1 & 0x3Fu);
        if (cp < 0x80u) {
            return false;
        }
        *cp_out = cp;
        *idx = i + 2u;
        return true;
    }
    if ((b0 & 0xF0u) == 0xE0u) {
        if (i + 2u >= len) {
            return false;
        }
        uint8_t b1 = data[i + 1u];
        uint8_t b2 = data[i + 2u];
        if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) {
            return false;
        }
        uint32_t cp = (((uint32_t)(b0 & 0x0Fu)) << 12u)
            | (((uint32_t)(b1 & 0x3Fu)) << 6u)
            | (uint32_t)(b2 & 0x3Fu);
        if (cp < 0x800u || (cp >= 0xD800u && cp <= 0xDFFFu)) {
            return false;
        }
        *cp_out = cp;
        *idx = i + 3u;
        return true;
    }
    if ((b0 & 0xF8u) == 0xF0u) {
        if (i + 3u >= len) {
            return false;
        }
        uint8_t b1 = data[i + 1u];
        uint8_t b2 = data[i + 2u];
        uint8_t b3 = data[i + 3u];
        if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) {
            return false;
        }
        uint32_t cp = (((uint32_t)(b0 & 0x07u)) << 18u)
            | (((uint32_t)(b1 & 0x3Fu)) << 12u)
            | (((uint32_t)(b2 & 0x3Fu)) << 6u)
            | (uint32_t)(b3 & 0x3Fu);
        if (cp < 0x10000u || cp > 0x10FFFFu) {
            return false;
        }
        *cp_out = cp;
        *idx = i + 4u;
        return true;
    }
    return false;
}

static uint32_t utf8_ascii_prefix_len(const uint8_t *data, uint32_t start, uint32_t len) {
    uint32_t i = start;
    while (i + 8u <= len) {
        uint64_t chunk = ((uint64_t)data[i])
            | ((uint64_t)data[i + 1u] << 8u)
            | ((uint64_t)data[i + 2u] << 16u)
            | ((uint64_t)data[i + 3u] << 24u)
            | ((uint64_t)data[i + 4u] << 32u)
            | ((uint64_t)data[i + 5u] << 40u)
            | ((uint64_t)data[i + 6u] << 48u)
            | ((uint64_t)data[i + 7u] << 56u);
        if ((chunk & UINT64_C(0x8080808080808080)) != 0u) {
            break;
        }
        i += 8u;
    }
    while (i < len && data[i] < 0x80u) {
        i += 1u;
    }
    return i - start;
}

flick_utf16_t *flick_bytes_decode_utf8(const flick_bytes_t *b) {
    uint32_t len = b != NULL ? b->len : 0u;
    const uint8_t *data = b != NULL ? b->data : NULL;
    uint32_t units_len = 0u;
    uint32_t i = 0u;
    while (i < len) {
        uint32_t ascii_run = utf8_ascii_prefix_len(data, i, len);
        if (ascii_run > 0u) {
            i += ascii_run;
            units_len += ascii_run;
            if (i >= len) {
                break;
            }
        }
        uint32_t cp = 0u;
        if (!decode_utf8_step(data, len, &i, &cp)) {
            return NULL;
        }
        units_len += cp >= 0x10000u ? 2u : 1u;
    }
    flick_utf16_t *out = flick_utf16_from_units(NULL, units_len);
    if (out == NULL) {
        return NULL;
    }
    if (units_len == len) {
        /* Pure-ASCII fast path: vectorizable 1-to-1 widening copy. */
        for (uint32_t k = 0u; k < len; ++k) {
            out->units[k] = (uint16_t)data[k];
        }
        out->units[units_len] = 0u;
        return out;
    }
    uint32_t pos = 0u;
    i = 0u;
    while (i < len) {
        uint32_t cp = 0u;
        (void)decode_utf8_step(data, len, &i, &cp);
        if (cp < 0x10000u) {
            out->units[pos++] = (uint16_t)cp;
        } else {
            uint32_t adj = cp - 0x10000u;
            out->units[pos++] = (uint16_t)(0xD800u + (adj >> 10u));
            out->units[pos++] = (uint16_t)(0xDC00u + (adj & 0x3FFu));
        }
    }
    out->units[units_len] = 0u;
    return out;
}

flick_array_t *flick_bytes_to_list(const flick_bytes_t *b) {
    uint32_t len = b != NULL ? b->len : 0u;
    flick_array_t *arr = flick_array_new(
        len,
        len,
        (uint32_t)sizeof(int32_t),
        (uint32_t)FLICK_ELEM_SCALAR,
        FLICK_TAG_LIST
    );
    if (arr == NULL) {
        return NULL;
    }
    int32_t *dst = (int32_t *)arr->data;
    for (uint32_t i = 0u; i < len; ++i) {
        dst[i] = (int32_t)b->data[i];
    }
    return arr;
}

flick_bytes_t *flick_bytes_from_list(
    const flick_array_t *list,
    int32_t *err_index_out,
    int32_t *err_val_out
) {
    uint32_t len = list != NULL ? list->len : 0u;
    const int32_t *src = list != NULL ? (const int32_t *)list->data : NULL;
    for (uint32_t i = 0u; i < len; ++i) {
        int32_t v = src[i];
        if (v < 0 || v > 255) {
            if (err_index_out != NULL) {
                *err_index_out = (int32_t)i;
            }
            if (err_val_out != NULL) {
                *err_val_out = v;
            }
            return NULL;
        }
    }
    flick_bytes_t *out = flick_bytes_alloc_uninit(len);
    if (out == NULL) {
        return NULL;
    }
    for (uint32_t i = 0u; i < len; ++i) {
        out->data[i] = (uint8_t)src[i];
    }
    return out;
}

static int b64url_val(uint16_t ch) {
    if (ch >= 'A' && ch <= 'Z') return (int)(ch - 'A');
    if (ch >= 'a' && ch <= 'z') return (int)(ch - 'a') + 26;
    if (ch >= '0' && ch <= '9') return (int)(ch - '0') + 52;
    if (ch == '-') return 62;
    if (ch == '_') return 63;
    return -1;
}

flick_utf16_t *flick_bytes_encode_base64url(const flick_bytes_t *b) {
    static const char tbl[] =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    uint32_t len = b != NULL ? b->len : 0u;
    uint32_t full = len / 3u;
    uint32_t rem = len % 3u;
    uint32_t out_len = full * 4u + (rem == 0u ? 0u : rem + 1u);
    flick_utf16_t *out = flick_utf16_from_units(NULL, out_len);
    if (out == NULL) return NULL;
    uint32_t j = 0u;
    for (uint32_t i = 0u; i < full * 3u; i += 3u) {
        uint32_t v = ((uint32_t)b->data[i] << 16u)
            | ((uint32_t)b->data[i + 1u] << 8u)
            | (uint32_t)b->data[i + 2u];
        out->units[j++] = (uint16_t)tbl[(v >> 18u) & 63u];
        out->units[j++] = (uint16_t)tbl[(v >> 12u) & 63u];
        out->units[j++] = (uint16_t)tbl[(v >> 6u) & 63u];
        out->units[j++] = (uint16_t)tbl[v & 63u];
    }
    if (rem == 1u) {
        uint32_t v = (uint32_t)b->data[full * 3u] << 16u;
        out->units[j++] = (uint16_t)tbl[(v >> 18u) & 63u];
        out->units[j++] = (uint16_t)tbl[(v >> 12u) & 63u];
    } else if (rem == 2u) {
        uint32_t v = ((uint32_t)b->data[full * 3u] << 16u)
            | ((uint32_t)b->data[full * 3u + 1u] << 8u);
        out->units[j++] = (uint16_t)tbl[(v >> 18u) & 63u];
        out->units[j++] = (uint16_t)tbl[(v >> 12u) & 63u];
        out->units[j++] = (uint16_t)tbl[(v >> 6u) & 63u];
    }
    out->units[out_len] = 0u;
    return out;
}

flick_bytes_t *flick_bytes_decode_base64url(const flick_utf16_t *str) {
    uint32_t len = str != NULL ? str->len : 0u;
    const uint16_t *u = str != NULL ? str->units : NULL;
    if (len == 0u) return flick_bytes_alloc_uninit(0u);
    uint32_t pad = 0u;
    while (pad < len && u[len - 1u - pad] == '=') pad++;
    if (pad > 2u) return NULL;
    if (pad > 0u && (len % 4u) != 0u) return NULL;
    uint32_t body = len - pad;
    uint32_t rem = body % 4u;
    if (rem == 1u) return NULL;
    if (pad == 1u && rem != 3u) return NULL;
    if (pad == 2u && rem != 2u) return NULL;
    uint32_t out_len = (body / 4u) * 3u + (rem == 2u ? 1u : (rem == 3u ? 2u : 0u));
    flick_bytes_t *out = flick_bytes_alloc_uninit(out_len);
    if (out == NULL) return NULL;
    uint32_t pos = 0u;
    uint32_t i = 0u;
    while (i + 4u <= body) {
        int a = b64url_val(u[i]);
        int b = b64url_val(u[i + 1u]);
        int c = b64url_val(u[i + 2u]);
        int d = b64url_val(u[i + 3u]);
        if (a < 0 || b < 0 || c < 0 || d < 0) {
            flick_rc_release(&out->header);
            return NULL;
        }
        uint32_t v = ((uint32_t)a << 18u) | ((uint32_t)b << 12u) | ((uint32_t)c << 6u) | (uint32_t)d;
        out->data[pos++] = (uint8_t)((v >> 16u) & 255u);
        out->data[pos++] = (uint8_t)((v >> 8u) & 255u);
        out->data[pos++] = (uint8_t)(v & 255u);
        i += 4u;
    }
    if (rem == 2u) {
        int a = b64url_val(u[i]);
        int b = b64url_val(u[i + 1u]);
        if (a < 0 || b < 0) { flick_rc_release(&out->header); return NULL; }
        out->data[pos++] = (uint8_t)(((uint32_t)a << 2u) | ((uint32_t)b >> 4u));
    } else if (rem == 3u) {
        int a = b64url_val(u[i]);
        int b = b64url_val(u[i + 1u]);
        int c = b64url_val(u[i + 2u]);
        if (a < 0 || b < 0 || c < 0) { flick_rc_release(&out->header); return NULL; }
        uint32_t v = ((uint32_t)a << 12u) | ((uint32_t)b << 6u) | (uint32_t)c;
        out->data[pos++] = (uint8_t)((v >> 10u) & 255u);
        out->data[pos++] = (uint8_t)((v >> 2u) & 255u);
    }
    return out;
}
