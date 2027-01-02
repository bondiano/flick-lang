/*
 * `Schema.arbitrary` & `Arbitrary.*` runtime generators and property runner
 * (`schema_arb_rt.c`, POSIX only; reuses Mulberry32 PRNG and `flick_gen_*`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_effect.h"
#include "flick_native_ext.h"
#include "flick_native_par.h"
#include "flick_native_schema.h"
#include "flick_native_test.h"

#ifndef __wasm__
#include <stdlib.h>

typedef struct arb_box32 { flick_header_t h; int32_t tag; int32_t v; } arb_box32_t;
typedef struct arb_adt2 { flick_header_t h; int32_t tag; void *f0; void *f1; } arb_adt2_t;

static uint32_t rng_u32(flick_rng_t *rng, uint32_t bound) {
    if (bound <= 1u) return 0u;
    uint32_t v = (uint32_t)(flick_rng_next(rng) * (double)bound);
    return v >= bound ? bound - 1u : v;
}

static void *sample_schema_rec(flick_schema_t *s, flick_rng_t *rng, int depth) {
    s = flick_schema_resolve(s);
    if (s == NULL) return flick_schema_box_i32(0);
    if (s->kind == FLICK_SK_WITH_GEN && s->extra_ptr != NULL) {
        return flick_gen_sample(s->extra_ptr, rng);
    }
    switch (s->kind) {
    case FLICK_SK_UNIT: return flick_schema_box_i32(0);
    case FLICK_SK_BOOL: return flick_schema_box_i32(flick_rng_next(rng) < 0.5 ? 0 : 1);
    case FLICK_SK_INT: return flick_schema_box_i32((int32_t)rng_u32(rng, 2001u) - 1000);
    case FLICK_SK_INT8: return flick_schema_box_i32((int32_t)rng_u32(rng, 256u) - 128);
    case FLICK_SK_INT16: return flick_schema_box_i32((int32_t)rng_u32(rng, 65536u) - 32768);
    case FLICK_SK_INT64: {
        int64_t hi = (int64_t)rng_u32(rng, 2000001u) - 1000000;
        int64_t lo = (int64_t)rng_u32(rng, 1000000u);
        return flick_schema_box_i64(hi * 1000000 + lo);
    }
    case FLICK_SK_UINT8: return flick_schema_box_i32((int32_t)rng_u32(rng, 256u));
    case FLICK_SK_UINT16: return flick_schema_box_i32((int32_t)rng_u32(rng, 65536u));
    case FLICK_SK_UINT32: return flick_schema_box_i32((int32_t)rng_u32(rng, 1000000u));
    case FLICK_SK_UINT64: {
        uint64_t hi = (uint64_t)rng_u32(rng, 1000000u);
        uint64_t lo = (uint64_t)rng_u32(rng, 1000000u);
        return flick_schema_box_i64((int64_t)(hi * 1000000u + lo));
    }
    case FLICK_SK_NUMBER: {
        double v = (double)((int32_t)rng_u32(rng, 4001u) - 2000) * 0.25;
        return flick_schema_box_f64(v);
    }
    case FLICK_SK_FLOAT32: {
        float v = (float)((int32_t)rng_u32(rng, 2001u) - 1000) * 0.25f;
        return flick_schema_box_f32(v);
    }
    case FLICK_SK_STRING: {
        uint32_t n = rng_u32(rng, 7u);
        uint16_t buf[8];
        for (uint32_t i = 0u; i < n; ++i) buf[i] = (uint16_t)('a' + rng_u32(rng, 26u));
        return flick_utf16_from_units(buf, n);
    }
    case FLICK_SK_BIGINT: {
        int64_t v = (int64_t)((int32_t)rng_u32(rng, 200001u) - 100000);
        return flick_bigint_from_i64(v);
    }
    case FLICK_SK_LIST: {
        uint32_t n = depth >= 3 ? 0u : rng_u32(rng, 4u);
        flick_array_t *arr = flick_array_new(
            n, n, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST
        );
        for (uint32_t i = 0u; i < n; ++i) {
            flick_array_store_ptr(arr, i, (flick_header_t *)sample_schema_rec(s->a, rng, depth + 1));
        }
        return s->pack_fn != NULL ? s->pack_fn(arr) : (void *)arr;
    }
    case FLICK_SK_OPTION: {
        if (depth >= 3 || flick_rng_next(rng) < 0.4) return flick_schema_alloc_adt_ptrs(0u, NULL, 0u);
        void *v = sample_schema_rec(s->a, rng, depth + 1);
        return flick_schema_alloc_adt_ptrs(1u, &v, 1u);
    }
    case FLICK_SK_RESULT: {
        int is_ok = flick_rng_next(rng) >= 0.5;
        void *v = sample_schema_rec(is_ok ? s->b : s->a, rng, depth + 1);
        return flick_schema_alloc_adt_ptrs(is_ok ? 1u : 0u, &v, 1u);
    }
    case FLICK_SK_RECORD: {
        flick_dict_t *d = flick_dict_ro_new(s->count > 0u ? s->count : 1u);
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            void *fv = sample_schema_rec(f->schema, rng, depth + 1);
            flick_dict_ro_set(d, f->label, (flick_header_t *)fv);
            if (fv != NULL) flick_rc_release((flick_header_t *)fv);
        }
        return d;
    }
    case FLICK_SK_TUPLE: {
        void **vals = (void **)calloc(s->count > 0u ? s->count : 1u, sizeof(void *));
        for (uint32_t i = 0u; i < s->count; ++i) {
            vals[i] = sample_schema_rec((flick_schema_t *)s->items[i], rng, depth + 1);
        }
        void *out = flick_schema_alloc_adt_ptrs(0u, vals, s->count);
        free(vals);
        return out;
    }
    case FLICK_SK_ADT: {
        if (s->count == 0u) return flick_schema_box_i32(0);
        uint32_t pick = rng_u32(rng, s->count);
        if (depth >= 3) {
            for (uint32_t i = 0u; i < s->count; ++i) {
                flick_schema_case_t *c = (flick_schema_case_t *)s->items[i];
                if (c->arity == 0u) { pick = i; break; }
            }
        }
        flick_schema_case_t *c = (flick_schema_case_t *)s->items[pick];
        if (c->build_fn != NULL) {
            void **vals = c->arity > 0u ? (void **)calloc(c->arity, sizeof(void *)) : NULL;
            for (uint32_t i = 0u; i < c->arity; ++i) {
                vals[i] = sample_schema_rec(c->fields[i], rng, depth + 1);
            }
            void *out = c->build_fn(vals);
            free(vals);
            return out;
        }
        if (c->is_enum) return flick_schema_box_i32((int32_t)c->tag);
        if (c->arity == 0u) return flick_schema_alloc_adt_ptrs(c->tag, NULL, 0u);
        void **vals = (void **)calloc(c->arity, sizeof(void *));
        for (uint32_t i = 0u; i < c->arity; ++i) {
            vals[i] = sample_schema_rec(c->fields[i], rng, depth + 1);
        }
        void *out = flick_schema_alloc_adt_ptrs(c->tag, vals, c->arity);
        free(vals);
        return out;
    }
    case FLICK_SK_ENUM_TAGS: {
        if (s->count == 0u) return flick_schema_box_i32(0);
        uint32_t pick = rng_u32(rng, s->count);
        arb_adt2_t *pair = (arb_adt2_t *)s->items[pick];
        if (pair != NULL && pair->f1 != NULL) {
            return (void *)flick_rc_retain((flick_header_t *)pair->f1);
        }
        return flick_schema_box_i32((int32_t)pick);
    }
    case FLICK_SK_LITERALS: {
        if (s->count == 0u) return flick_schema_box_i32(0);
        uint32_t pick = rng_u32(rng, s->count);
        if (s->items[pick] != NULL) return (void *)flick_rc_retain((flick_header_t *)s->items[pick]);
        return flick_schema_box_i32((int32_t)pick);
    }
    case FLICK_SK_UNBOXED: {
        void *inner = sample_schema_rec(s->a, rng, depth + 1);
        return flick_schema_alloc_adt_ptrs(0u, &inner, 1u);
    }
    case FLICK_SK_REFINED: {
        for (int tries = 0; tries < 64; ++tries) {
            void *cand = sample_schema_rec(s->a, rng, depth + 1);
            if (s->fn_cl == NULL) return cand;
            (void)flick_rc_retain((flick_header_t *)cand);
            arb_adt2_t *res = (arb_adt2_t *)flick_dyn_call_unary1(s->fn_cl, cand);
            if (res != NULL && res->tag != 0) {
                void *okv = res->f0 != NULL ? (void *)flick_rc_retain((flick_header_t *)res->f0) : cand;
                flick_rc_release(&res->h);
                if (okv != cand) flick_rc_release((flick_header_t *)cand);
                return okv;
            }
            if (res != NULL) flick_rc_release(&res->h);
            if (cand != NULL) flick_rc_release((flick_header_t *)cand);
        }
        return sample_schema_rec(s->a, rng, depth + 1);
    }
    default:
        return flick_schema_box_i32(0);
    }
}

typedef struct sgen_cl {
    flick_header_t h;
    int32_t abi_tag;
    void *entry;
    flick_schema_t *schema;
} sgen_cl_t;

static void drop_sgen_cl(flick_header_t *hdr) {
    sgen_cl_t *c = (sgen_cl_t *)hdr;
    if (c->schema != NULL) flick_rc_release(&c->schema->header);
}

static void *sgen_entry(void *cl_raw, void *seed_boxed) {
    sgen_cl_t *c = (sgen_cl_t *)cl_raw;
    uint32_t st = seed_boxed != NULL ? (uint32_t)((arb_box32_t *)seed_boxed)->v : 1u;
    if (seed_boxed != NULL) flick_rc_release((flick_header_t *)seed_boxed);
    flick_rng_t rng = { st ^ UINT32_C(0x9E3779B9) };
    return sample_schema_rec(c->schema, &rng, 0);
}

void *flick_schema_arbitrary(flick_schema_t *s) {
    sgen_cl_t *cl = (sgen_cl_t *)flick_rc_alloc((uint32_t)sizeof(sgen_cl_t), FLICK_TAG_CLOSURE, drop_sgen_cl);
    cl->abi_tag = 0;
    cl->entry = (void *)(uintptr_t)sgen_entry;
    cl->schema = s;
    void *seed_gen = flick_gen_int(-2147483647, 2147483647);
    return flick_gen_map(cl, seed_gen);
}

void *flick_arb_from_schema(flick_schema_t *s) { return flick_schema_arbitrary(s); }
void *flick_arb_constant(void *val) { return flick_gen_constant(val); }
void *flick_arb_list(int32_t min_len, int32_t max_len, void *elem_arb) {
    (void)min_len;
    return flick_gen_list(max_len > 0 ? max_len : 6, elem_arb);
}
void *flick_arb_map(void *fn_cl, void *base_arb) { return flick_gen_map(fn_cl, base_arb); }
void *flick_arb_filter(void *pred_cl, void *base_arb) {
    if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
    return base_arb;
}

typedef struct prop_ctx { void *cl; void *arg; void *res; } prop_ctx_t;
static void prop_tramp(void *raw) { prop_ctx_t *c = (prop_ctx_t *)raw; c->res = flick_dyn_call_unary1(c->cl, c->arg); }

static void ro_put_ascii(flick_dict_t *d, const char *k, uint32_t klen, void *v) {
    flick_utf16_t *ks = flick_utf16_from_ascii(k, klen);
    flick_dict_ro_set(d, ks, (flick_header_t *)v);
    flick_rc_release(&ks->header);
}

void *flick_arb_check(
    int32_t runs, int32_t size, int32_t max_discards, int32_t has_seed, double seed,
    void *prop_cl, void *arb, uint32_t passed_tag, uint32_t falsified_tag,
    uint32_t exhausted_tag, uint32_t ret_false_tag, uint32_t prop_err_tag
) {
    (void)size; (void)max_discards; (void)exhausted_tag;
    int32_t total = runs > 0 ? runs : 100;
    flick_rng_t rng = { has_seed ? (uint32_t)(int64_t)seed : UINT32_C(0x5EED1234) };
    for (int32_t i = 0; i < total; ++i) {
        void *sample = flick_gen_sample(arb, &rng);
        (void)flick_rc_retain((flick_header_t *)sample);
        prop_ctx_t pc = { prop_cl, sample, NULL };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int failed = flick_err_try_call(prop_tramp, &pc, &eb, &ef) != 0;
        bool ok = !failed && pc.res != NULL && ((arb_box32_t *)pc.res)->v != 0;
        if (pc.res != NULL) flick_rc_release((flick_header_t *)pc.res);
        if (!ok) {
            void *err_p = (ef & 1u) ? (void *)(uintptr_t)eb : flick_schema_box_i32((int32_t)eb);
            void *fail_obj = failed
                ? flick_schema_alloc_adt_ptrs(prop_err_tag, &err_p, 1u)
                : flick_schema_alloc_adt_ptrs(ret_false_tag, NULL, 0u);
            flick_dict_t *rec = flick_dict_ro_new(7u);
            void *z0 = flick_schema_box_i32(0), *rn = flick_schema_box_i32(i + 1);
            void *rep = flick_utf16_from_ascii("0", 1u);
            ro_put_ascii(rec, "discards", 8u, z0);
            ro_put_ascii(rec, "failure", 7u, fail_obj);
            ro_put_ascii(rec, "initialInput", 12u, sample);
            ro_put_ascii(rec, "replay", 6u, rep);
            ro_put_ascii(rec, "runs", 4u, rn);
            ro_put_ascii(rec, "shrinks", 7u, z0);
            ro_put_ascii(rec, "shrunkInput", 11u, sample);
            flick_rc_release((flick_header_t *)z0);
            flick_rc_release((flick_header_t *)rn);
            flick_rc_release((flick_header_t *)rep);
            flick_rc_release((flick_header_t *)fail_obj);
            flick_rc_release((flick_header_t *)sample);
            if (prop_cl != NULL) flick_rc_release((flick_header_t *)prop_cl);
            if (arb != NULL) flick_rc_release((flick_header_t *)arb);
            void *rec_p = rec;
            return flick_schema_alloc_adt_ptrs(falsified_tag, &rec_p, 1u);
        }
        if (sample != NULL) flick_rc_release((flick_header_t *)sample);
    }
    if (prop_cl != NULL) flick_rc_release((flick_header_t *)prop_cl);
    if (arb != NULL) flick_rc_release((flick_header_t *)arb);
    flick_dict_t *rec = flick_dict_ro_new(2u);
    void *z0 = flick_schema_box_i32(0), *rn = flick_schema_box_i32(total);
    ro_put_ascii(rec, "discards", 8u, z0);
    ro_put_ascii(rec, "runs", 4u, rn);
    flick_rc_release((flick_header_t *)z0);
    flick_rc_release((flick_header_t *)rn);
    void *rec_p = rec;
    return flick_schema_alloc_adt_ptrs(passed_tag, &rec_p, 1u);
}
#endif
