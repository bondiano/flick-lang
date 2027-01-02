/*
 * Streaming UTF-16 JSON/FLN output buffer and O(1) `Json.stringify` runtime.
 * Freestanding-safe on both native x86_64 and wasm32.
 */
#include "flick_native_dict.h"
#include "flick_native_schema.h"
#include "flick_native_ext.h"

#ifdef __wasm__
#define abort __builtin_trap
static void *jb_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void jb_free(void *p) { flick_wasm_free(p); }
static void jb_copy_u16(uint16_t *d, const uint16_t *s, uint32_t n) {
    for (uint32_t i = 0u; i < n; ++i) d[i] = s[i];
}
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void *jb_alloc(size_t n) { return malloc(n); }
static void jb_free(void *p) { free(p); }
static void jb_copy_u16(uint16_t *d, const uint16_t *s, uint32_t n) {
    if (n > 0u) memcpy(d, s, (size_t)n * sizeof(uint16_t));
}
#endif

/* Every caller writes what it asked for, so a buffer that cannot grow ends the
 * program. */
static void jbuf_grow(flick_json_buf_t *b, uint32_t extra) {
    uint64_t need = (uint64_t)b->len + extra + 1u;
    if (need <= b->cap) return;
    uint64_t next_cap = b->cap < 256u ? 256u : (uint64_t)b->cap * 2u;
    while (next_cap < need) next_cap *= 2u;
    if (next_cap > (uint64_t)INT32_MAX) next_cap = (uint64_t)INT32_MAX;
    if (next_cap < need) abort();
    uint16_t *next = (uint16_t *)jb_alloc((size_t)next_cap * sizeof(uint16_t));
    if (next == NULL) abort();
    if (b->len > 0u) jb_copy_u16(next, b->data, b->len);
    if (b->heap_owned) jb_free(b->data);
    b->data = next;
    b->cap = (uint32_t)next_cap;
    b->heap_owned = 1u;
}

void flick_jbuf_init(flick_json_buf_t *buf, uint16_t *stack, uint32_t stack_cap) {
    buf->data = stack;
    buf->len = 0u;
    buf->cap = stack_cap;
    buf->heap_owned = 0u;
}

void flick_jbuf_dispose(flick_json_buf_t *buf) {
    if (buf->heap_owned && buf->data != NULL) jb_free(buf->data);
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
    buf->heap_owned = 0u;
}

void flick_jbuf_push_ascii(flick_json_buf_t *buf, const char *s, uint32_t len) {
    if (len == 0u || s == NULL) return;
    jbuf_grow(buf, len);
    uint16_t *dst = buf->data + buf->len;
    for (uint32_t i = 0u; i < len; ++i) dst[i] = (uint16_t)(uint8_t)s[i];
    buf->len += len;
}

void flick_jbuf_push_utf16_raw(flick_json_buf_t *buf, const flick_utf16_t *s) {
    if (s == NULL || s->len == 0u) return;
    jbuf_grow(buf, s->len);
    jb_copy_u16(buf->data + buf->len, s->units, s->len);
    buf->len += s->len;
}

void flick_jbuf_push_bool(flick_json_buf_t *buf, bool val) {
    if (val) flick_jbuf_push_ascii(buf, "true", 4u);
    else flick_jbuf_push_ascii(buf, "false", 5u);
}

void flick_jbuf_push_u64(flick_json_buf_t *buf, uint64_t val) {
    char rev[24];
    uint32_t rlen = 0u;
    do {
        rev[rlen++] = (char)('0' + (val % 10u));
        val /= 10u;
    } while (val != 0u);
    jbuf_grow(buf, rlen);
    uint16_t *dst = buf->data + buf->len;
    for (uint32_t i = 0u; i < rlen; ++i) dst[i] = (uint16_t)(uint8_t)rev[rlen - 1u - i];
    buf->len += rlen;
}

void flick_jbuf_push_i64(flick_json_buf_t *buf, int64_t val) {
    if (val < 0) {
        jbuf_grow(buf, 1u);
        buf->data[buf->len++] = '-';
        uint64_t mag = (uint64_t)(-(val + 1)) + 1u;
        flick_jbuf_push_u64(buf, mag);
    } else {
        flick_jbuf_push_u64(buf, (uint64_t)val);
    }
}

static bool jbuf_push_f64_impl(flick_json_buf_t *buf, double val, bool fln_dot) {
    union { double d; uint64_t u; } conv;
    conv.d = val;
    uint64_t abs_bits = conv.u & UINT64_C(0x7FFFFFFFFFFFFFFF);
    if (abs_bits >= UINT64_C(0x7FF0000000000000)) {
        return false;
    }
    if (abs_bits == 0u) {
        if (fln_dot) flick_jbuf_push_ascii(buf, "0.0", 3u);
        else flick_jbuf_push_ascii(buf, "0", 1u);
        return true;
    }
    if (val >= -9007199254740992.0 && val <= 9007199254740992.0) {
        int64_t iv = (int64_t)val;
        if ((double)iv == val) {
            flick_jbuf_push_i64(buf, iv);
            if (fln_dot) flick_jbuf_push_ascii(buf, ".0", 2u);
            return true;
        }
    }
    uint32_t before = buf->len;
#ifdef __wasm__
    flick_utf16_t *tmp = flick_utf16_from_f64(val);
    if (tmp != NULL) {
        flick_jbuf_push_utf16_raw(buf, tmp);
        flick_rc_release(&tmp->header);
    }
#else
    char tmp[64];
    double av = val < 0.0 ? -val : val;
    int len = 0;
    if (av >= 1e-6 && av < 1e21) {
        len = snprintf(tmp, sizeof(tmp), "%.15g", val);
        if (len > 0 && strtod(tmp, NULL) != val) len = snprintf(tmp, sizeof(tmp), "%.16g", val);
        if (len > 0 && strtod(tmp, NULL) != val) len = snprintf(tmp, sizeof(tmp), "%.17g", val);
        if (len > 0 && strchr(tmp, 'e') != NULL) {
            len = snprintf(tmp, sizeof(tmp), "%.20f", val);
            while (len > 1 && tmp[len - 1] == '0') --len;
            if (len > 1 && tmp[len - 1] == '.') --len;
            tmp[len] = '\0';
        }
    } else {
        len = snprintf(tmp, sizeof(tmp), "%.15g", val);
        if (len > 0 && strtod(tmp, NULL) != val) len = snprintf(tmp, sizeof(tmp), "%.16g", val);
        if (len > 0 && strtod(tmp, NULL) != val) len = snprintf(tmp, sizeof(tmp), "%.17g", val);
    }
    char norm[64];
    int nlen = 0;
    for (int i = 0; i < len && nlen < 62; ++i) {
        norm[nlen++] = tmp[i];
        if ((tmp[i] == 'e' || tmp[i] == 'E') && i + 2 < len
            && (tmp[i + 1] == '+' || tmp[i + 1] == '-')) {
            norm[nlen++] = tmp[i + 1];
            i += 2;
            while (i + 1 < len && tmp[i] == '0') ++i;
            norm[nlen++] = tmp[i];
        }
    }
    if (nlen > 0) flick_jbuf_push_ascii(buf, norm, (uint32_t)nlen);
#endif
    if (fln_dot) {
        bool has_dot_or_exp = false;
        for (uint32_t i = before; i < buf->len; ++i) {
            uint16_t c = buf->data[i];
            if (c == '.' || c == 'e' || c == 'E') { has_dot_or_exp = true; break; }
        }
        if (!has_dot_or_exp) flick_jbuf_push_ascii(buf, ".0", 2u);
    }
    return true;
}

bool flick_jbuf_push_f64(flick_json_buf_t *buf, double val) {
    return jbuf_push_f64_impl(buf, val, false);
}

bool flick_jbuf_push_fln_f64(flick_json_buf_t *buf, double val) {
    return jbuf_push_f64_impl(buf, val, true);
}

void flick_jbuf_push_json_str(flick_json_buf_t *buf, const flick_utf16_t *s) {
    uint32_t len = s != NULL ? s->len : 0u;
    const uint16_t *u = s != NULL ? s->units : NULL;
    jbuf_grow(buf, len + 2u);
    buf->data[buf->len++] = '"';
    uint32_t run_start = 0u;
    static const char hex[] = "0123456789abcdef";
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = u[i];
        bool lone_surr = false;
        if (c >= 0xD800u && c <= 0xDBFFu) {
            if (i + 1u < len && u[i + 1u] >= 0xDC00u && u[i + 1u] <= 0xDFFFu) { ++i; continue; }
            lone_surr = true;
        } else if (c >= 0xDC00u && c <= 0xDFFFu) {
            lone_surr = true;
        }
        if (!lone_surr && c >= 0x20u && c != '"' && c != '\\') continue;
        if (i > run_start) {
            uint32_t chunk = i - run_start;
            jbuf_grow(buf, chunk);
            jb_copy_u16(buf->data + buf->len, u + run_start, chunk);
            buf->len += chunk;
        }
        jbuf_grow(buf, 6u);
        uint16_t *dst = buf->data + buf->len;
        if (c == '"' || c == '\\') { *dst++ = '\\'; *dst++ = c; buf->len += 2u; }
        else if (c == '\b') { *dst++ = '\\'; *dst++ = 'b'; buf->len += 2u; }
        else if (c == '\f') { *dst++ = '\\'; *dst++ = 'f'; buf->len += 2u; }
        else if (c == '\n') { *dst++ = '\\'; *dst++ = 'n'; buf->len += 2u; }
        else if (c == '\r') { *dst++ = '\\'; *dst++ = 'r'; buf->len += 2u; }
        else if (c == '\t') { *dst++ = '\\'; *dst++ = 't'; buf->len += 2u; }
        else {
            *dst++ = '\\'; *dst++ = 'u';
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 12u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 8u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[(c >> 4u) & 0xFu];
            *dst++ = (uint16_t)(uint8_t)hex[c & 0xFu];
            buf->len += 6u;
        }
        run_start = i + 1u;
    }
    if (len > run_start) {
        uint32_t chunk = len - run_start;
        jbuf_grow(buf, chunk + 1u);
        jb_copy_u16(buf->data + buf->len, u + run_start, chunk);
        buf->len += chunk;
    }
    jbuf_grow(buf, 1u);
    buf->data[buf->len++] = '"';
}

void flick_jbuf_push_fln_str(flick_json_buf_t *buf, const flick_utf16_t *s) {
    uint32_t len = s != NULL ? s->len : 0u;
    const uint16_t *u = s != NULL ? s->units : NULL;
    jbuf_grow(buf, len + 2u);
    buf->data[buf->len++] = '"';
    uint32_t run_start = 0u;
    static const char hex[] = "0123456789abcdef";
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = u[i];
        if (c >= 0x20u && c != '"' && c != '\\' && c != 0x7Fu) continue;
        if (i > run_start) {
            uint32_t chunk = i - run_start;
            jbuf_grow(buf, chunk);
            jb_copy_u16(buf->data + buf->len, u + run_start, chunk);
            buf->len += chunk;
        }
        jbuf_grow(buf, 8u);
        uint16_t *dst = buf->data + buf->len;
        if (c == '"' || c == '\\') { *dst++ = '\\'; *dst++ = c; buf->len += 2u; }
        else if (c == '\n') { *dst++ = '\\'; *dst++ = 'n'; buf->len += 2u; }
        else if (c == '\r') { *dst++ = '\\'; *dst++ = 'r'; buf->len += 2u; }
        else if (c == '\t') { *dst++ = '\\'; *dst++ = 't'; buf->len += 2u; }
        else if (c == 0u && !(i + 1u < len && u[i + 1u] >= '0' && u[i + 1u] <= '9')) {
            *dst++ = '\\'; *dst++ = '0'; buf->len += 2u;
        } else {
            *dst++ = '\\'; *dst++ = 'u'; *dst++ = '{';
            if (c >= 16u) {
                *dst++ = (uint16_t)(uint8_t)hex[(c >> 4u) & 0xFu];
                buf->len += 1u;
            }
            *dst++ = (uint16_t)(uint8_t)hex[c & 0xFu];
            *dst++ = '}';
            buf->len += 5u;
        }
        run_start = i + 1u;
    }
    if (len > run_start) {
        uint32_t chunk = len - run_start;
        jbuf_grow(buf, chunk + 1u);
        jb_copy_u16(buf->data + buf->len, u + run_start, chunk);
        buf->len += chunk;
    }
    jbuf_grow(buf, 1u);
    buf->data[buf->len++] = '"';
}

flick_utf16_t *flick_jbuf_finish_utf16(flick_json_buf_t *buf) {
    flick_utf16_t *out = flick_utf16_from_units(buf->data, buf->len);
    flick_jbuf_dispose(buf);
    return out;
}

int32_t flick_json_obj_find_ascii(
    const flick_json_doc_t *doc,
    int32_t node,
    const char *ascii,
    uint32_t len
) {
    int32_t n = flick_json_node_len(doc, node);
    for (int32_t i = 0; i < n; ++i) {
        int32_t k = flick_json_obj_key(doc, node, i);
        if (flick_json_key_eq_ascii(doc, k, ascii, len)) {
            return flick_json_obj_val(doc, node, i);
        }
    }
    return -1;
}

void flick_json_doc_drop(flick_header_t *hdr) {
    flick_json_doc_t *d = (flick_json_doc_t *)hdr;
    if (d->raw != NULL) { flick_rc_release(&d->raw->header); d->raw = NULL; }
    if (d->src != NULL) { flick_rc_release(&d->src->header); d->src = NULL; }
    if (d->nodes != NULL && d->nodes != d->inline_nodes) { jb_free(d->nodes); }
    d->nodes = NULL;
    if (d->children != NULL && d->children != d->inline_children) { jb_free(d->children); }
    d->children = NULL;
}

flick_json_doc_t *flick_jbuf_finish_json(flick_json_buf_t *buf) {
    flick_register_json_eq(flick_json_doc_eq);
    flick_utf16_t *raw = flick_jbuf_finish_utf16(buf);
    flick_json_doc_t *doc = (flick_json_doc_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_json_doc_t), FLICK_TAG_JSON, flick_json_doc_drop
    );
    if (doc == NULL) {
        if (raw != NULL) flick_rc_release(&raw->header);
        return NULL;
    }
    doc->raw = raw;
    doc->src = NULL;
    doc->nodes = NULL;
    doc->node_len = 0u;
    doc->node_cap = 0u;
    doc->children = NULL;
    doc->child_len = 0u;
    doc->child_cap = 0u;
    doc->root = -1;
    return doc;
}

static bool parse_js_idx_key(const flick_utf16_t *k, uint32_t *out) {
    if (k == NULL || k->len == 0u || k->len > 10u) return false;
    if (k->len == 1u && k->units[0] == '0') { *out = 0u; return true; }
    if (k->units[0] < '1' || k->units[0] > '9') return false;
    uint64_t v = 0u;
    for (uint32_t i = 0u; i < k->len; ++i) {
        if (k->units[i] < '0' || k->units[i] > '9') return false;
        v = v * 10u + (uint64_t)(k->units[i] - '0');
    }
    if (v >= UINT64_C(0xFFFFFFFF)) return false;
    *out = (uint32_t)v;
    return true;
}

static void stringify_node(const flick_json_doc_t *doc, int32_t idx, flick_json_buf_t *b) {
    if (idx < 0 || (uint32_t)idx >= doc->node_len) return;
    const flick_json_node_t *nd = &doc->nodes[idx];
    switch (nd->kind) {
        case FLICK_JK_NULL: flick_jbuf_push_ascii(b, "null", 4u); break;
        case FLICK_JK_BOOL: flick_jbuf_push_bool(b, nd->flags != 0u); break;
        case FLICK_JK_NUMBER:
            if (!flick_jbuf_push_f64(b, nd->num)) flick_jbuf_push_ascii(b, "null", 4u);
            break;
        case FLICK_JK_STRING: {
            flick_utf16_t *s = flick_json_node_utf16(doc, idx);
            flick_jbuf_push_json_str(b, s);
            if (s != NULL) flick_rc_release(&s->header);
            break;
        }
        case FLICK_JK_ARRAY:
            flick_jbuf_push_ascii(b, "[", 1u);
            for (uint32_t i = 0u; i < nd->len; ++i) {
                if (i > 0u) flick_jbuf_push_ascii(b, ",", 1u);
                stringify_node(doc, doc->children[nd->start + i], b);
            }
            flick_jbuf_push_ascii(b, "]", 1u);
            break;
        case FLICK_JK_OBJECT: {
            flick_jbuf_push_ascii(b, "{", 1u);
            uint32_t n = nd->len;
            if (n > 0u) {
                flick_utf16_t **ks = (flick_utf16_t **)jb_alloc((size_t)n * sizeof(flick_utf16_t *));
                int32_t *vs = (int32_t *)jb_alloc((size_t)n * sizeof(int32_t));
                uint32_t *ix = (uint32_t *)jb_alloc((size_t)n * sizeof(uint32_t));
                uint8_t *is_ix = (uint8_t *)jb_alloc((size_t)n);
                uint32_t ulen = 0u;
                for (uint32_t i = 0u; i < n; ++i) {
                    flick_utf16_t *k = flick_json_node_utf16(doc, doc->children[nd->start + i * 2u]);
                    int32_t v = doc->children[nd->start + i * 2u + 1u];
                    uint32_t found = ulen;
                    for (uint32_t j = 0u; j < ulen; ++j) if (flick_utf16_eq(ks[j], k)) { found = j; break; }
                    if (found < ulen) { flick_rc_release(&k->header); vs[found] = v; }
                    else { ks[ulen] = k; vs[ulen] = v; is_ix[ulen] = parse_js_idx_key(k, &ix[ulen]) ? 1u : 0u; ulen += 1u; }
                }
                uint32_t *ord = (uint32_t *)jb_alloc((size_t)ulen * sizeof(uint32_t));
                uint32_t olen = 0u;
                for (uint32_t i = 0u; i < ulen; ++i) if (is_ix[i]) ord[olen++] = i;
                for (uint32_t i = 1u; i < olen; ++i) {
                    uint32_t cur = ord[i], j = i;
                    while (j > 0u && ix[ord[j - 1u]] > ix[cur]) { ord[j] = ord[j - 1u]; --j; }
                    ord[j] = cur;
                }
                for (uint32_t i = 0u; i < ulen; ++i) if (!is_ix[i]) ord[olen++] = i;
                for (uint32_t i = 0u; i < olen; ++i) {
                    if (i > 0u) flick_jbuf_push_ascii(b, ",", 1u);
                    flick_jbuf_push_json_str(b, ks[ord[i]]);
                    flick_jbuf_push_ascii(b, ":", 1u);
                    stringify_node(doc, vs[ord[i]], b);
                }
                for (uint32_t i = 0u; i < ulen; ++i) flick_rc_release(&ks[i]->header);
                jb_free(ord); jb_free(is_ix); jb_free(ix); jb_free(vs); jb_free(ks);
            }
            flick_jbuf_push_ascii(b, "}", 1u);
            break;
        }
    }
}

flick_utf16_t *flick_json_stringify(flick_json_doc_t *doc) {
    if (doc == NULL) return flick_utf16_from_ascii("null", 4u);
    if (doc->raw != NULL) {
        (void)flick_rc_retain(&doc->raw->header);
        return doc->raw;
    }
    uint16_t stack[512];
    flick_json_buf_t b;
    flick_jbuf_init(&b, stack, 512u);
    stringify_node(doc, doc->root, &b);
    return flick_jbuf_finish_utf16(&b);
}
