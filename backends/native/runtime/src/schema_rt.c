/*
 * Runtime `Schema` constructors and shared path/boxing helpers (`schema_rt.c`).
 * Freestanding-safe on both native and wasm32 targets.
 */
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_ext.h"
#include "flick_native_schema.h"

#ifdef __wasm__
static void *sr_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void sr_free(void *p) { flick_wasm_free(p); }
#else
#include <stdlib.h>
static void *sr_alloc(size_t n) { return calloc(1u, n); }
static void sr_free(void *p) { free(p); }
#endif

typedef struct sr_box32 { flick_header_t h; int32_t tag; int32_t v; } sr_box32_t;
typedef struct sr_boxf32 { flick_header_t h; int32_t tag; float v; } sr_boxf32_t;
typedef struct sr_box64 { flick_header_t h; int32_t tag; int64_t v; } sr_box64_t;
typedef struct sr_boxf64 { flick_header_t h; int32_t tag; double v; } sr_boxf64_t;

int32_t flick_schema_read_i32(const void *p) { return p != NULL ? ((const sr_box32_t *)p)->v : 0; }
int8_t flick_schema_read_i8(const void *p) { return p != NULL ? *(const int8_t *)&((const sr_box32_t *)p)->v : 0; }
uint8_t flick_schema_read_u8(const void *p) { return p != NULL ? *(const uint8_t *)&((const sr_box32_t *)p)->v : 0u; }
int16_t flick_schema_read_i16(const void *p) { return p != NULL ? *(const int16_t *)&((const sr_box32_t *)p)->v : 0; }
uint16_t flick_schema_read_u16(const void *p) { return p != NULL ? *(const uint16_t *)&((const sr_box32_t *)p)->v : 0u; }
int64_t flick_schema_read_i64(const void *p) { return p != NULL ? ((const sr_box64_t *)p)->v : 0; }
float flick_schema_read_f32(const void *p) { return p != NULL ? ((const sr_boxf32_t *)p)->v : 0.0f; }
double flick_schema_read_f64(const void *p) { return p != NULL ? ((const sr_boxf64_t *)p)->v : 0.0; }

bool flick_schema_bi_to_u64(const void *bi_ptr, uint64_t *out) {
    const flick_bigint_t *b = (const flick_bigint_t *)bi_ptr;
    if (b == NULL || b->sign < 0 || b->len > 2u) return false;
    uint64_t mag = b->len >= 1u ? (uint64_t)b->limbs[0] : 0u;
    if (b->len == 2u) mag |= ((uint64_t)b->limbs[1]) << 32u;
    *out = mag;
    return true;
}

bool flick_schema_bi_to_i64(const void *bi_ptr, int64_t *out) {
    const flick_bigint_t *b = (const flick_bigint_t *)bi_ptr;
    if (b == NULL || b->len > 2u) return false;
    if (b->sign == 0) { *out = 0; return true; }
    uint64_t mag = b->len >= 1u ? (uint64_t)b->limbs[0] : 0u;
    if (b->len == 2u) mag |= ((uint64_t)b->limbs[1]) << 32u;
    if (b->sign > 0) {
        if (mag > (uint64_t)INT64_MAX) return false;
        *out = (int64_t)mag;
        return true;
    }
    uint64_t max_neg = ((uint64_t)INT64_MAX) + 1u;
    if (mag > max_neg) return false;
    *out = mag == max_neg ? INT64_MIN : -(int64_t)mag;
    return true;
}

void flick_schema_fmt_arg_key(char *dst, uint32_t idx) {
    dst[0] = '_';
    char rev[12]; uint32_t rn = 0u;
    if (idx == 0u) rev[rn++] = '0';
    else { while (idx > 0u) { rev[rn++] = (char)('0' + (idx % 10u)); idx /= 10u; } }
    uint32_t p = 1u;
    while (rn > 0u) dst[p++] = rev[--rn];
    dst[p] = '\0';
}

static void *sr_cl_entry(void *cl) {
    const uint8_t *base = (const uint8_t *)cl;
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
    return *(void *const *)(base + off);
}

void *flick_schema_call1(void *cl, void *arg) {
    if (cl == NULL) return NULL;
    typedef void *(*u1_fn)(void *, void *);
    return ((u1_fn)(uintptr_t)sr_cl_entry(cl))(cl, arg);
}

void *flick_schema_box_i32(int32_t v) {
    sr_box32_t *b = (sr_box32_t *)flick_rc_alloc((uint32_t)sizeof(sr_box32_t), FLICK_TAG_BOX, NULL);
    b->tag = 0; b->v = v; return b;
}
void *flick_schema_box_f32(float v) {
    sr_boxf32_t *b = (sr_boxf32_t *)flick_rc_alloc((uint32_t)sizeof(sr_boxf32_t), FLICK_TAG_BOX, NULL);
    b->tag = 1; b->v = v; return b;
}
void *flick_schema_box_i64(int64_t v) {
    sr_box64_t *b = (sr_box64_t *)flick_rc_alloc((uint32_t)sizeof(sr_box64_t), FLICK_TAG_BOX, NULL);
    b->tag = 0; b->v = v; return b;
}
void *flick_schema_box_f64(double v) {
    sr_boxf64_t *b = (sr_boxf64_t *)flick_rc_alloc((uint32_t)sizeof(sr_boxf64_t), FLICK_TAG_BOX, NULL);
    b->tag = 2; b->v = v; return b;
}

static void drop_allptr_adt(flick_header_t *hdr) {
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
    if (hdr->size <= (uint32_t)off) return;
    uint32_t nf = (uint32_t)((hdr->size - off) / sizeof(void *));
    void **slots = (void **)((uint8_t *)hdr + off);
    for (uint32_t i = 0u; i < nf; ++i) {
        if (slots[i] != NULL) flick_rc_release((flick_header_t *)slots[i]);
    }
}

void *flick_schema_alloc_adt_ptrs(uint32_t tag, void *const *fields, uint32_t nf) {
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
    size_t sz = off + (size_t)nf * sizeof(void *);
    uint8_t *raw = (uint8_t *)flick_rc_alloc(
        (uint32_t)sz, FLICK_TAG_ADT, nf > 0u ? drop_allptr_adt : NULL
    );
    *(int32_t *)(raw + sizeof(flick_header_t)) = (int32_t)tag;
    if (nf > 0u) {
        ((flick_header_t *)raw)->flags |= (uint16_t)(1u << 6);
        void **slots = (void **)(raw + off);
        for (uint32_t i = 0u; i < nf; ++i) slots[i] = fields[i];
    }
    return raw;
}

flick_utf16_t *flick_schema_path_field(const flick_utf16_t *base, const flick_utf16_t *seg) {
    if (base == NULL || base->len == 0u) {
        return seg != NULL ? (flick_utf16_t *)flick_rc_retain(&((flick_utf16_t *)seg)->header)
                           : flick_utf16_from_ascii("", 0u);
    }
    flick_utf16_t *dot = flick_utf16_from_ascii(".", 1u);
    flick_utf16_t *p1 = flick_utf16_concat(base, dot);
    flick_rc_release(&dot->header);
    flick_utf16_t *out = flick_utf16_concat(p1, seg);
    flick_rc_release(&p1->header);
    return out;
}

flick_utf16_t *flick_schema_path_ascii(const flick_utf16_t *base, const char *seg) {
    uint32_t n = 0u; while (seg[n] != '\0') ++n;
    flick_utf16_t *s = flick_utf16_from_ascii(seg, n);
    flick_utf16_t *out = flick_schema_path_field(base, s);
    flick_rc_release(&s->header);
    return out;
}

flick_utf16_t *flick_schema_path_idx(const flick_utf16_t *base, uint32_t idx) {
    char tmp[24]; char rev[16]; uint32_t rn = 0u; uint32_t x = idx;
    if (x == 0u) rev[rn++] = '0';
    else { while (x > 0u) { rev[rn++] = (char)('0' + (x % 10u)); x /= 10u; } }
    uint32_t n = 0u; tmp[n++] = '[';
    while (rn > 0u) tmp[n++] = rev[--rn];
    tmp[n++] = ']';
    flick_utf16_t *seg = flick_utf16_from_ascii(tmp, n);
    if (base == NULL || base->len == 0u) return seg;
    flick_utf16_t *out = flick_utf16_concat(base, seg);
    flick_rc_release(&seg->header);
    return out;
}

bool flick_schema_set_err(
    flick_utf16_t **pout, flick_utf16_t **mout,
    const flick_utf16_t *path, const char *msg
) {
    uint32_t mlen = 0u; while (msg[mlen] != '\0') ++mlen;
    if (pout != NULL) {
        if (path != NULL && path->len > 0u) {
            *pout = (flick_utf16_t *)flick_rc_retain(&((flick_utf16_t *)path)->header);
        } else {
            *pout = flick_utf16_from_ascii("(root)", 6u);
        }
    }
    if (mout != NULL) *mout = flick_utf16_from_ascii(msg, mlen);
    return false;
}

bool flick_schema_extract_first_issue(
    void *res_err_val, const flick_utf16_t *fallback_path,
    const char *fallback_msg, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (res_err_val != NULL && ((flick_header_t *)res_err_val)->tag == FLICK_TAG_ADT) {
        size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
        void *se = *(void **)((uint8_t *)res_err_val + off);
        if (se != NULL && ((flick_header_t *)se)->tag == FLICK_TAG_ADT) {
            void *list = *(void **)((uint8_t *)se + off);
            if (list != NULL && ((flick_header_t *)list)->tag == FLICK_TAG_LIST
                && flick_array_len((const flick_array_t *)list) > 0u)
            {
                void *iss = flick_array_load_ptr_retained((const flick_array_t *)list, 0u);
                if (iss != NULL) {
                    flick_utf16_t *k_msg = flick_utf16_from_ascii("message", 7u);
                    flick_utf16_t *k_path = flick_utf16_from_ascii("path", 4u);
                    flick_utf16_t *m = NULL; flick_utf16_t *p = NULL;
                    if (((flick_header_t *)iss)->tag == FLICK_TAG_DICT) {
                        m = (flick_utf16_t *)flick_rec_get_utf16((flick_header_t *)iss, k_msg);
                        p = (flick_utf16_t *)flick_rec_get_utf16((flick_header_t *)iss, k_path);
                    } else if (((flick_header_t *)iss)->tag == FLICK_TAG_ADT) {
                        void **slots = (void **)((uint8_t *)iss + off);
                        if (slots[0] != NULL) m = (flick_utf16_t *)flick_rc_retain((flick_header_t *)slots[0]);
                        if (slots[1] != NULL) p = (flick_utf16_t *)flick_rc_retain((flick_header_t *)slots[1]);
                    }
                    flick_rc_release(&k_msg->header); flick_rc_release(&k_path->header);
                    flick_rc_release((flick_header_t *)iss);
                    if (m != NULL) {
                        if (mout != NULL) *mout = m; else flick_rc_release(&m->header);
                        if (pout != NULL) {
                            flick_utf16_t *root_s = flick_utf16_from_ascii("(root)", 6u);
                            bool p_root = p == NULL || p->len == 0u || flick_utf16_eq(p, root_s);
                            flick_rc_release(&root_s->header);
                            if (p_root) {
                                if (p != NULL) flick_rc_release(&p->header);
                                *pout = (fallback_path != NULL && fallback_path->len > 0u)
                                    ? (flick_utf16_t *)flick_rc_retain(&((flick_utf16_t *)fallback_path)->header)
                                    : flick_utf16_from_ascii("(root)", 6u);
                            } else {
                                *pout = flick_schema_path_field(fallback_path, p);
                                flick_rc_release(&p->header);
                            }
                        } else if (p != NULL) flick_rc_release(&p->header);
                        return false;
                    }
                    if (p != NULL) flick_rc_release(&p->header);
                }
            }
        }
    }
    return flick_schema_set_err(pout, mout, fallback_path, fallback_msg);
}

/* ---------------- Schema constructors ---------------- */

static void drop_schema_field(flick_header_t *hdr) {
    flick_schema_field_t *f = (flick_schema_field_t *)hdr;
    if (f->label != NULL) flick_rc_release(&f->label->header);
    if (f->schema != NULL) flick_rc_release(&f->schema->header);
}

static void drop_schema_case(flick_header_t *hdr) {
    flick_schema_case_t *c = (flick_schema_case_t *)hdr;
    if (c->name != NULL) flick_rc_release(&c->name->header);
    for (uint32_t i = 0u; i < c->arity; ++i) {
        if (c->fields[i] != NULL) flick_rc_release(&c->fields[i]->header);
    }
    sr_free(c->fields);
}

static void drop_schema(flick_header_t *hdr) {
    flick_schema_t *s = (flick_schema_t *)hdr;
    if (s->name != NULL) flick_rc_release(&s->name->header);
    if (s->known != NULL) flick_rc_release(&s->known->header);
    if (s->a != NULL && s->kind != FLICK_SK_LAZY) flick_rc_release(&s->a->header);
    if (s->b != NULL) flick_rc_release(&s->b->header);
    if (s->fn_cl != NULL) flick_rc_release((flick_header_t *)s->fn_cl);
    if (s->extra_ptr != NULL) flick_rc_release((flick_header_t *)s->extra_ptr);
    for (uint32_t i = 0u; i < s->count; ++i) {
        if (s->items[i] != NULL) flick_rc_release((flick_header_t *)s->items[i]);
    }
    sr_free(s->items);
}

static flick_schema_t *alloc_schema(uint32_t kind) {
    flick_schema_t *s = (flick_schema_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_schema_t), FLICK_TAG_FOREIGN, drop_schema
    );
    s->kind = kind; s->flags = 0u; s->name = NULL; s->known = NULL;
    s->a = NULL; s->b = NULL; s->fn_cl = NULL; s->extra_ptr = NULL;
    s->pack_fn = NULL; s->unpack_fn = NULL; s->count = 0u; s->items = NULL;
    return s;
}

flick_schema_t *flick_schema_prim(uint32_t kind) { return alloc_schema(kind); }
flick_schema_t *flick_schema_unary(uint32_t kind, flick_schema_t *inner) {
    flick_schema_t *s = alloc_schema(kind); s->a = inner; return s;
}
flick_schema_t *flick_schema_list(flick_schema_t *elem, flick_schema_pack_fn pack_fn) {
    flick_schema_t *s = alloc_schema(FLICK_SK_LIST); s->a = elem; s->pack_fn = pack_fn; return s;
}
flick_schema_t *flick_schema_chunk(
    flick_schema_t *elem, flick_schema_pack_fn from_list_fn, flick_schema_pack_fn to_list_fn
) {
    flick_schema_t *s = alloc_schema(FLICK_SK_CHUNK);
    s->a = elem; s->pack_fn = from_list_fn; s->unpack_fn = to_list_fn; return s;
}
flick_schema_t *flick_schema_from_codec(flick_codec_t *codec) {
    flick_schema_t *s = alloc_schema(FLICK_SK_CODEC); s->extra_ptr = codec; return s;
}
flick_schema_t *flick_schema_result(flick_schema_t *err_s, flick_schema_t *ok_s) {
    flick_schema_t *s = alloc_schema(FLICK_SK_RESULT); s->a = err_s; s->b = ok_s; return s;
}
flick_schema_field_t *flick_schema_field(flick_utf16_t *label, flick_schema_t *s) {
    flick_schema_field_t *f = (flick_schema_field_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_schema_field_t), FLICK_TAG_FOREIGN, drop_schema_field
    );
    f->label = label; f->schema = s; return f;
}

static void copy_ptr_array(const flick_array_t *arr, uint32_t *out_n, void ***out_items) {
    uint32_t n = arr != NULL ? flick_array_len(arr) : 0u;
    *out_n = n;
    if (n == 0u) { *out_items = NULL; return; }
    void **items = (void **)sr_alloc((size_t)n * sizeof(void *));
    for (uint32_t i = 0u; i < n; ++i) items[i] = flick_array_load_ptr_retained(arr, i);
    *out_items = items;
}

flick_schema_t *flick_schema_record(const flick_array_t *fields) {
    flick_schema_t *s = alloc_schema(FLICK_SK_RECORD);
    copy_ptr_array(fields, &s->count, &s->items);
    for (uint32_t i = 1u; i < s->count; ++i) {
        flick_schema_field_t *cur = (flick_schema_field_t *)s->items[i];
        uint32_t j = i;
        while (j > 0u) {
            flick_schema_field_t *prev = (flick_schema_field_t *)s->items[j - 1u];
            if (flick_utf16_cmp(prev->label, cur->label) <= 0) break;
            s->items[j] = s->items[j - 1u]; --j;
        }
        s->items[j] = cur;
    }
    if (fields != NULL) flick_rc_release(&((flick_array_t *)fields)->header);
    return s;
}

flick_schema_t *flick_schema_tuple(const flick_array_t *items) {
    flick_schema_t *s = alloc_schema(FLICK_SK_TUPLE);
    copy_ptr_array(items, &s->count, &s->items);
    if (items != NULL) flick_rc_release(&((flick_array_t *)items)->header);
    return s;
}

flick_schema_case_t *flick_schema_case(
    flick_utf16_t *name, uint32_t tag, uint8_t is_enum, const flick_array_t *items,
    flick_ctor_build_fn build_fn, flick_ctor_extract_fn extract_fn
) {
    flick_schema_case_t *c = (flick_schema_case_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_schema_case_t), FLICK_TAG_FOREIGN, drop_schema_case
    );
    c->name = name; c->tag = tag; c->is_enum = is_enum;
    c->build_fn = build_fn; c->extract_fn = extract_fn;
    void **raw = NULL; copy_ptr_array(items, &c->arity, &raw);
    c->fields = (flick_schema_t **)raw;
    if (items != NULL) flick_rc_release(&((flick_array_t *)items)->header);
    return c;
}

flick_schema_t *flick_schema_adt(flick_utf16_t *name, const flick_array_t *cases) {
    flick_schema_t *s = alloc_schema(FLICK_SK_ADT); s->name = name;
    copy_ptr_array(cases, &s->count, &s->items);
    if (cases != NULL) flick_rc_release(&((flick_array_t *)cases)->header);
    return s;
}

flick_schema_t *flick_schema_lazy(flick_utf16_t *name, void *thunk_cl) {
    flick_schema_t *s = alloc_schema(FLICK_SK_LAZY); s->name = name; s->fn_cl = thunk_cl; return s;
}

flick_schema_t *flick_schema_recursive(flick_utf16_t *name, void *fn_cl) {
    flick_schema_t *s = alloc_schema(FLICK_SK_LAZY); s->name = name; s->flags = 1u;
    if (fn_cl != NULL) {
        (void)flick_rc_retain(&s->header);
        s->a = (flick_schema_t *)flick_schema_call1(fn_cl, s);
        flick_rc_release((flick_header_t *)fn_cl);
    }
    return s;
}

flick_schema_t *flick_schema_literals(flick_schema_t *base, void *val_fn_cl, const flick_array_t *values) {
    flick_schema_t *s = alloc_schema(FLICK_SK_LITERALS); s->a = base; s->fn_cl = val_fn_cl;
    copy_ptr_array(values, &s->count, &s->items);
    if (values != NULL) flick_rc_release(&((flick_array_t *)values)->header);
    return s;
}

flick_schema_t *flick_schema_enum_tags(flick_schema_t *base, const flick_array_t *pairs) {
    flick_schema_t *s = alloc_schema(FLICK_SK_ENUM_TAGS); s->a = base;
    copy_ptr_array(pairs, &s->count, &s->items);
    if (pairs != NULL) flick_rc_release(&((flick_array_t *)pairs)->header);
    return s;
}

flick_schema_t *flick_schema_refined(
    flick_utf16_t *name, flick_utf16_t *known, flick_schema_t *base, void *parse_cl
) {
    flick_schema_t *s = alloc_schema(FLICK_SK_REFINED);
    s->name = name; s->known = known; s->a = base; s->fn_cl = parse_cl; return s;
}

flick_schema_t *flick_schema_with_gen(void *gen_ptr, flick_schema_t *base) {
    flick_schema_t *s = alloc_schema(FLICK_SK_WITH_GEN); s->extra_ptr = gen_ptr; s->a = base; return s;
}

flick_schema_t *flick_schema_resolve(flick_schema_t *s) {
    for (int depth = 0; s != NULL && depth < 16; ++depth) {
        if (s->kind == FLICK_SK_LAZY) {
            if (s->a == NULL && s->fn_cl != NULL) {
                s->a = (flick_schema_t *)flick_schema_call1(s->fn_cl, flick_schema_box_i32(0));
            }
            if (s->a == NULL || s->a == s) break;
            s = s->a;
        } else if (s->kind == FLICK_SK_WITH_GEN) {
            if (s->a == NULL) break;
            s = s->a;
        } else {
            break;
        }
    }
    return s;
}
