/*
 * Property generators (`Gen.*`), mulberry32 PRNG, and value preview formatter.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_effect.h"
#include "flick_native_ext.h"
#include "flick_native_test.h"

#ifndef __wasm__
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- UTF-16 -> UTF-8 helper ---------------- */

char *flick_test_utf16_to_utf8(const void *u16_ptr) {
    if (u16_ptr == NULL) {
        char *z = (char *)malloc(1u);
        if (z != NULL) z[0] = '\0';
        return z;
    }
    const flick_utf16_t *s = (const flick_utf16_t *)u16_ptr;
    size_t cap = (size_t)s->len * 3u + 1u;
    char *out = (char *)malloc(cap);
    if (out == NULL) abort();
    size_t pos = 0u;
    for (uint32_t i = 0u; i < s->len; ++i) {
        uint32_t cp = s->units[i];
        if (cp >= 0xD800u && cp <= 0xDBFFu && i + 1u < s->len) {
            uint32_t lo = s->units[i + 1u];
            if (lo >= 0xDC00u && lo <= 0xDFFFu) {
                cp = 0x10000u + (((cp - 0xD800u) << 10u) | (lo - 0xDC00u));
                i++;
            }
        }
        if (cp < 0x80u) {
            out[pos++] = (char)cp;
        } else if (cp < 0x800u) {
            out[pos++] = (char)(0xC0u | (cp >> 6u));
            out[pos++] = (char)(0x80u | (cp & 0x3Fu));
        } else if (cp < 0x10000u) {
            out[pos++] = (char)(0xE0u | (cp >> 12u));
            out[pos++] = (char)(0x80u | ((cp >> 6u) & 0x3Fu));
            out[pos++] = (char)(0x80u | (cp & 0x3Fu));
        } else {
            out[pos++] = (char)(0xF0u | (cp >> 18u));
            out[pos++] = (char)(0x80u | ((cp >> 12u) & 0x3Fu));
            out[pos++] = (char)(0x80u | ((cp >> 6u) & 0x3Fu));
            out[pos++] = (char)(0x80u | (cp & 0x3Fu));
        }
    }
    out[pos] = '\0';
    return out;
}

/* ---------------- Mulberry32 PRNG (exact match to JS & Go) ---------------- */

double flick_rng_next(flick_rng_t *rng) {
    rng->state = (uint32_t)(rng->state + UINT32_C(0x6D2B79F5));
    uint32_t t = rng->state;
    t = (uint32_t)((t ^ (t >> 15u)) * (t | 1u));
    t ^= (uint32_t)(t + (uint32_t)((t ^ (t >> 7u)) * (t | 61u)));
    return (double)(t ^ (t >> 14u)) / 4294967296.0;
}

/* ---------------- Boxed cell helpers ---------------- */

typedef struct box32_cell { flick_header_t hdr; int32_t tag; int32_t val; } box32_cell_t;
typedef struct box64_cell { flick_header_t hdr; int32_t tag; double val; } box64_cell_t;
typedef struct adt2_cell { flick_header_t hdr; int32_t tag; void *f0; void *f1; } adt2_cell_t;
typedef struct cl_env_cell { flick_header_t hdr; int32_t tag; void *entry; void *c0; void *c1; int32_t seed; } cl_env_cell_t;

static void *box_i32(int32_t v) {
    box32_cell_t *b = (box32_cell_t *)flick_rc_alloc((uint32_t)sizeof(box32_cell_t), FLICK_TAG_BOX, NULL);
    if (b == NULL) abort();
    b->tag = 0; b->val = v;
    return b;
}

static void *box_bool(int32_t v) {
    box32_cell_t *b = (box32_cell_t *)flick_rc_alloc((uint32_t)sizeof(box32_cell_t), FLICK_TAG_BOX, NULL);
    if (b == NULL) abort();
    b->tag = 0; b->val = v ? 1 : 0;
    return b;
}

static void *box_f64(double v) {
    box64_cell_t *b = (box64_cell_t *)flick_rc_alloc((uint32_t)sizeof(box64_cell_t), FLICK_TAG_BOX, NULL);
    if (b == NULL) abort();
    b->tag = 2; b->val = v;
    return b;
}

static void drop_adt2(flick_header_t *hdr) {
    adt2_cell_t *a = (adt2_cell_t *)hdr;
    if (a->f0 != NULL) flick_rc_release((flick_header_t *)a->f0);
    if (a->f1 != NULL) flick_rc_release((flick_header_t *)a->f1);
}

static void *box_pair(void *a, void *b) {
    adt2_cell_t *p = (adt2_cell_t *)flick_rc_alloc((uint32_t)sizeof(adt2_cell_t), FLICK_TAG_ADT, drop_adt2);
    if (p == NULL) abort();
    p->hdr.flags |= (uint16_t)(1u << 6); /* FLICK_FLAG_ADT_ALL_PTR */
    p->tag = 0; p->f0 = a; p->f1 = b;
    return p;
}

/* ---------------- Gen.* ---------------- */

typedef enum gen_kind {
    GEN_CONST = 0,
    GEN_NUMBER = 1,
    GEN_INT = 2,
    GEN_BOOL = 3,
    GEN_STRING = 4,
    GEN_LIST = 5,
    GEN_ONE_OF = 6,
    GEN_PAIR = 7,
    GEN_MAP = 8,
    GEN_FUNCTION = 9
} gen_kind_t;

typedef struct flick_gen {
    flick_header_t header;
    gen_kind_t kind;
    int32_t lo_i, hi_i;
    double lo_f, hi_f;
    void *p0, *p1;
} flick_gen_t;

static void drop_gen(flick_header_t *hdr) {
    flick_gen_t *g = (flick_gen_t *)hdr;
    if (g->p0 != NULL) flick_rc_release((flick_header_t *)g->p0);
    if (g->p1 != NULL) flick_rc_release((flick_header_t *)g->p1);
}

static flick_gen_t *alloc_gen(gen_kind_t kind) {
    flick_gen_t *g = (flick_gen_t *)flick_rc_alloc((uint32_t)sizeof(flick_gen_t), FLICK_TAG_FOREIGN, drop_gen);
    if (g == NULL) abort();
    g->kind = kind; g->lo_i = 0; g->hi_i = 0; g->lo_f = 0.0; g->hi_f = 0.0;
    g->p0 = NULL; g->p1 = NULL;
    return g;
}

void *flick_gen_constant(void *val_boxed) {
    flick_gen_t *g = alloc_gen(GEN_CONST); g->p0 = val_boxed; return g;
}

void *flick_gen_number(double low, double high) {
    flick_gen_t *g = alloc_gen(GEN_NUMBER); g->lo_f = low; g->hi_f = high; return g;
}

void *flick_gen_int(int32_t low, int32_t high) {
    flick_gen_t *g = alloc_gen(GEN_INT); g->lo_i = low; g->hi_i = high; return g;
}

void *flick_gen_bool(void) { return alloc_gen(GEN_BOOL); }

void *flick_gen_string(int32_t max_len) {
    flick_gen_t *g = alloc_gen(GEN_STRING); g->hi_i = max_len; return g;
}

void *flick_gen_list(int32_t max_len, void *elem_gen) {
    flick_gen_t *g = alloc_gen(GEN_LIST); g->hi_i = max_len; g->p0 = elem_gen; return g;
}

void *flick_gen_one_of(void *values_list) {
    flick_array_t *arr = (flick_array_t *)values_list;
    if (arr == NULL || arr->len == 0u) {
        if (arr != NULL) flick_rc_release(&arr->header);
        flick_effect_die(flick_utf16_from_ascii("RangeError: Gen.one_of needs at least one value", 47u));
    }
    flick_gen_t *g = alloc_gen(GEN_ONE_OF); g->p0 = values_list; return g;
}

void *flick_gen_pair(void *gen_a, void *gen_b) {
    flick_gen_t *g = alloc_gen(GEN_PAIR); g->p0 = gen_a; g->p1 = gen_b; return g;
}

void *flick_gen_map(void *fn_cl, void *gen_a) {
    flick_gen_t *g = alloc_gen(GEN_MAP); g->p0 = fn_cl; g->p1 = gen_a; return g;
}

void *flick_gen_function(void *hash_dict, void *gen_b) {
    flick_gen_t *g = alloc_gen(GEN_FUNCTION); g->p0 = hash_dict; g->p1 = gen_b; return g;
}

static void drop_gen_fn_cl(flick_header_t *hdr) {
    cl_env_cell_t *c = (cl_env_cell_t *)hdr;
    if (c->c0 != NULL) flick_rc_release((flick_header_t *)c->c0);
    if (c->c1 != NULL) flick_rc_release((flick_header_t *)c->c1);
}

static void *gen_fn_entry(void *env_raw, void *arg_boxed) {
    cl_env_cell_t *c = (cl_env_cell_t *)env_raw;
    flick_header_t *hash_fn = flick_dict_get((const flick_dict_t *)c->c0, "hash");
    void *h_boxed = flick_dyn_call_unary1(hash_fn, arg_boxed);
    if (hash_fn != NULL) flick_rc_release(hash_fn);
    int32_t h = h_boxed != NULL ? ((const box32_cell_t *)h_boxed)->val : 0;
    if (h_boxed != NULL) flick_rc_release((flick_header_t *)h_boxed);
    flick_rng_t r;
    r.state = ((uint32_t)c->seed) ^ ((uint32_t)h);
    return flick_gen_sample(c->c1, &r);
}

void *flick_gen_sample(void *gen_ptr, flick_rng_t *rng) {
    flick_gen_t *g = (flick_gen_t *)gen_ptr;
    if (g == NULL) return box_i32(0);
    switch (g->kind) {
    case GEN_CONST:
        if (g->p0 != NULL) (void)flick_rc_retain((flick_header_t *)g->p0);
        return g->p0;
    case GEN_NUMBER:
        return box_f64(g->lo_f + flick_rng_next(rng) * (g->hi_f - g->lo_f));
    case GEN_INT: {
        double span = (double)((int64_t)g->hi_i - (int64_t)g->lo_i + INT64_C(1));
        int32_t v = (int32_t)((int64_t)g->lo_i + (int64_t)floor(flick_rng_next(rng) * span));
        return box_i32(v);
    }
    case GEN_BOOL:
        return box_bool(flick_rng_next(rng) < 0.5 ? 1 : 0);
    case GEN_STRING: {
        double m = (double)g->hi_i;
        int32_t len = (int32_t)floor(flick_rng_next(rng) * (m + 1.0));
        if (len < 0) len = 0;
        char *buf = (char *)malloc((size_t)len + 1u);
        if (buf == NULL) abort();
        for (int32_t i = 0; i < len; ++i) {
            buf[i] = (char)(32 + (int)floor(flick_rng_next(rng) * 95.0));
        }
        buf[len] = '\0';
        flick_utf16_t *s = flick_utf16_from_ascii(buf, (uint32_t)len);
        free(buf);
        return s;
    }
    case GEN_LIST: {
        double m = (double)g->hi_i;
        int32_t len = (int32_t)floor(flick_rng_next(rng) * (m + 1.0));
        if (len < 0) len = 0;
        flick_array_t *arr = flick_array_new(
            (uint32_t)len, (uint32_t)len, (uint32_t)sizeof(void *),
            (uint32_t)FLICK_ELEM_PTR, (uint16_t)FLICK_TAG_LIST);
        for (int32_t i = 0; i < len; ++i) {
            void *el = flick_gen_sample(g->p0, rng);
            flick_array_store_ptr(arr, (uint32_t)i, (flick_header_t *)el);
        }
        return arr;
    }
    case GEN_ONE_OF: {
        const flick_array_t *arr = (const flick_array_t *)g->p0;
        uint32_t idx = (uint32_t)floor(flick_rng_next(rng) * (double)arr->len);
        if (idx >= arr->len) idx = arr->len - 1u;
        return flick_array_load_ptr_retained(arr, idx);
    }
    case GEN_PAIR: {
        void *a = flick_gen_sample(g->p0, rng);
        void *b = flick_gen_sample(g->p1, rng);
        return box_pair(a, b);
    }
    case GEN_MAP: {
        void *a = flick_gen_sample(g->p1, rng);
        return flick_dyn_call_unary1(g->p0, a);
    }
    case GEN_FUNCTION: {
        uint32_t seed = (uint32_t)floor(flick_rng_next(rng) * 4294967296.0);
        cl_env_cell_t *cl = (cl_env_cell_t *)flick_rc_alloc(
            (uint32_t)sizeof(cl_env_cell_t), FLICK_TAG_CLOSURE, drop_gen_fn_cl);
        if (cl == NULL) abort();
        cl->tag = 0;
        cl->entry = (void *)(uintptr_t)gen_fn_entry;
        cl->c0 = g->p0;
        cl->c1 = g->p1;
        if (cl->c0 != NULL) (void)flick_rc_retain((flick_header_t *)cl->c0);
        if (cl->c1 != NULL) (void)flick_rc_retain((flick_header_t *)cl->c1);
        cl->seed = (int32_t)seed;
        return cl;
    }
    }
    return box_i32(0);
}

/* ---------------- Preview formatter ---------------- */

typedef struct strbuf { char *data; size_t len, cap; } strbuf_t;

static void sb_append(strbuf_t *b, const char *s, size_t n) {
    if (b->len + n + 1u > b->cap) {
        size_t nc = b->cap == 0u ? 128u : b->cap * 2u;
        while (nc < b->len + n + 1u) nc *= 2u;
        char *p = (char *)realloc(b->data, nc);
        if (p == NULL) abort();
        b->data = p; b->cap = nc;
    }
    if (n > 0u) memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
}

static void sb_cstr(strbuf_t *b, const char *s) { sb_append(b, s, strlen(s)); }

static void sb_quote_utf8(strbuf_t *b, const char *s) {
    sb_append(b, "\"", 1u);
    for (const unsigned char *p = (const unsigned char *)s; *p != 0u; ++p) {
        unsigned char c = *p;
        if (c == '"') sb_append(b, "\\\"", 2u);
        else if (c == '\\') sb_append(b, "\\\\", 2u);
        else if (c == '\n') sb_append(b, "\\n", 2u);
        else if (c == '\r') sb_append(b, "\\r", 2u);
        else if (c == '\t') sb_append(b, "\\t", 2u);
        else if (c < 0x20u) {
            char esc[8];
            int n = snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)c);
            sb_append(b, esc, (size_t)n);
        } else {
            char ch = (char)c;
            sb_append(b, &ch, 1u);
        }
    }
    sb_append(b, "\"", 1u);
}

static void preview_val(strbuf_t *b, const void *val_ptr, int depth) {
    if (val_ptr == NULL || depth > 8) { sb_cstr(b, "null"); return; }
    const flick_header_t *h = (const flick_header_t *)val_ptr;
    switch (h->tag) {
    case FLICK_TAG_BOX: {
        const box32_cell_t *b32 = (const box32_cell_t *)val_ptr;
        char num[64];
        if (b32->tag == 2) {
            double d = ((const box64_cell_t *)val_ptr)->val;
            if (isnan(d) || isinf(d)) { sb_cstr(b, "null"); return; }
            if (d == 0.0) { sb_cstr(b, "0"); return; }
            int n = snprintf(num, sizeof(num), "%.17g", d);
            sb_append(b, num, (size_t)n);
        } else {
            int n = snprintf(num, sizeof(num), "%d", b32->val);
            sb_append(b, num, (size_t)n);
        }
        return;
    }
    case FLICK_TAG_UTF16: {
        char *u8 = flick_test_utf16_to_utf8(val_ptr);
        sb_quote_utf8(b, u8);
        free(u8);
        return;
    }
    case FLICK_TAG_CLOSURE:
        sb_cstr(b, "\"<function>\"");
        return;
    case FLICK_TAG_LIST:
    case FLICK_TAG_ARRAY: {
        const flick_array_t *arr = (const flick_array_t *)val_ptr;
        sb_append(b, "[", 1u);
        for (uint32_t i = 0u; i < arr->len; ++i) {
            if (i > 0u) sb_append(b, ",", 1u);
            flick_header_t *el = flick_array_load_ptr_retained(arr, i);
            preview_val(b, el, depth + 1);
            if (el != NULL) flick_rc_release(el);
        }
        sb_append(b, "]", 1u);
        return;
    }
    case FLICK_TAG_DICT: {
        const flick_dict_t *d = (const flick_dict_t *)val_ptr;
        uint32_t n = flick_dict_ro_len(d);
        sb_append(b, "{", 1u);
        for (uint32_t i = 0u; i < n; ++i) {
            if (i > 0u) sb_append(b, ",", 1u);
            flick_utf16_t *ku = flick_struct_key_utf16(h, i);
            char *k8 = flick_test_utf16_to_utf8(ku);
            if (ku != NULL) flick_rc_release(&ku->header);
            sb_quote_utf8(b, k8);
            free(k8);
            sb_append(b, ":", 1u);
            flick_header_t *fv = flick_struct_field_at(h, i);
            preview_val(b, fv, depth + 1);
            if (fv != NULL) flick_rc_release(fv);
        }
        sb_append(b, "}", 1u);
        return;
    }
    case FLICK_TAG_ADT: {
        if ((h->flags & (uint16_t)(1u << 6)) != 0u) {
            size_t base_off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
            size_t nfields = h->size > base_off ? (h->size - base_off) / sizeof(void *) : 0u;
            void *const *fs = (void *const *)((const uint8_t *)val_ptr + base_off);
            sb_append(b, "[", 1u);
            for (size_t i = 0u; i < nfields; ++i) {
                if (i > 0u) sb_append(b, ",", 1u);
                preview_val(b, fs[i], depth + 1);
            }
            sb_append(b, "]", 1u);
            return;
        }
        sb_cstr(b, "\"<value>\"");
        return;
    }
    default:
        sb_cstr(b, "\"<value>\"");
        return;
    }
}

char *flick_test_preview_utf8(const void *val_ptr) {
    strbuf_t sb = { NULL, 0u, 0u };
    preview_val(&sb, val_ptr, 0);
    if (sb.data == NULL) { sb.data = (char *)malloc(5u); memcpy(sb.data, "null", 5u); }
    return sb.data;
}
#endif
