/*
 * Dynamic FLN runtime decoder (`schema_fln_dec.c`). Freestanding-safe.
 */
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_ext.h"
#include "flick_native_schema.h"

#ifdef __wasm__
static void *fd_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void fd_free(void *p) { flick_wasm_free(p); }
#else
#include <stdlib.h>
static void *fd_alloc(size_t n) { return calloc(1u, n); }
static void fd_free(void *p) { free(p); }
#endif

typedef struct fd_adt1 { flick_header_t h; int32_t tag; void *f0; } fd_adt1_t;
typedef struct fd_adt2 { flick_header_t h; int32_t tag; void *f0; void *f1; } fd_adt2_t;

enum {
    FLN_V_UNIT = 0, FLN_V_BOOL = 1, FLN_V_INT = 2, FLN_V_BIGINT = 3,
    FLN_V_FLOAT = 4, FLN_V_STRING = 5, FLN_V_TUPLE = 6, FLN_V_LIST = 7,
    FLN_V_RECORD = 8, FLN_V_CTOR = 9
};
enum {
    FLN_SUF_NONE = -1, FLN_SUF_I8 = 0, FLN_SUF_I16 = 1, FLN_SUF_I32 = 2,
    FLN_SUF_I64 = 3, FLN_SUF_U8 = 4, FLN_SUF_U16 = 5, FLN_SUF_U32 = 6,
    FLN_SUF_U64 = 7, FLN_SUF_F32 = 8
};

static flick_array_t *new_ptr_list(uint32_t n) {
    return flick_array_new(n, n, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST);
}

static bool dec_fln_schema(
    flick_schema_t *s, void *fv, const flick_fln_ops_t *ops,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
);

static bool dec_fln_codec(
    flick_codec_t *c, void *fv, const flick_fln_ops_t *ops,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (c == NULL) return flick_schema_set_err(pout, mout, path, "null codec");
    switch (c->kind) {
    case FLICK_CK_SCHEMA_FLN: case FLICK_CK_SCHEMA_JSON:
        return dec_fln_schema(c->schema, fv, ops, path, out, pout, mout);
    case FLICK_CK_TRANSFORM: {
        void *mid = NULL;
        if (!dec_fln_codec(c->inner, fv, ops, path, &mid, pout, mout)) return false;
        *out = flick_schema_call1(c->dec_cl, mid); return true;
    }
    case FLICK_CK_TRANSFORM_RESULT: {
        void *mid = NULL;
        if (!dec_fln_codec(c->inner, fv, ops, path, &mid, pout, mout)) return false;
        fd_adt1_t *res = (fd_adt1_t *)flick_schema_call1(c->dec_cl, mid);
        if (res != NULL && res->tag != 0) {
            *out = res->f0 != NULL ? (void *)flick_rc_retain((flick_header_t *)res->f0) : flick_schema_box_i32(0);
            flick_rc_release(&res->h); return true;
        }
        flick_schema_extract_first_issue(res, path, "transform failed", pout, mout);
        if (res != NULL) flick_rc_release(&res->h);
        return false;
    }
    case FLICK_CK_CHECK: case FLICK_CK_IGNORE_EXTRA:
        return dec_fln_codec(c->inner, fv, ops, path, out, pout, mout);
    default: return flick_schema_set_err(pout, mout, path, "unsupported FLN codec decode");
    }
}

static bool dec_signed(
    int32_t tag, int32_t suf, int32_t want, void *bi, int64_t lo, int64_t hi,
    const flick_utf16_t *path, int64_t *vout, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (tag != FLN_V_INT || (suf != FLN_SUF_NONE && suf != want)) {
        return flick_schema_set_err(pout, mout, path, "expected an integer");
    }
    int64_t v = 0;
    if (!flick_schema_bi_to_i64(bi, &v) || v < lo || v > hi) {
        return flick_schema_set_err(pout, mout, path, "integer out of range");
    }
    *vout = v; return true;
}

static bool dec_unsigned(
    int32_t tag, int32_t suf, int32_t want, void *bi, uint64_t hi,
    const flick_utf16_t *path, uint64_t *vout, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (tag != FLN_V_INT || (suf != FLN_SUF_NONE && suf != want)) {
        return flick_schema_set_err(pout, mout, path, "expected an unsigned integer");
    }
    uint64_t v = 0u;
    if (!flick_schema_bi_to_u64(bi, &v) || v > hi) {
        return flick_schema_set_err(pout, mout, path, "unsigned integer out of range");
    }
    *vout = v; return true;
}

static bool dec_fln_schema(
    flick_schema_t *s, void *fv, const flick_fln_ops_t *ops,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
) {
    s = flick_schema_resolve(s);
    if (s == NULL) return flick_schema_set_err(pout, mout, path, "missing schema");
    if (s->kind == FLICK_SK_CODEC) return dec_fln_codec((flick_codec_t *)s->extra_ptr, fv, ops, path, out, pout, mout);
    if (s->kind == FLICK_SK_UNBOXED) {
        void *inner = NULL;
        if (!dec_fln_schema(s->a, fv, ops, path, &inner, pout, mout)) return false;
        *out = flick_schema_alloc_adt_ptrs(0u, &inner, 1u);
        return true;
    }
    if (s->kind == FLICK_SK_REFINED) {
        void *base = NULL;
        if (!dec_fln_schema(s->a, fv, ops, path, &base, pout, mout)) return false;
        if (s->fn_cl == NULL) { *out = base; return true; }
        fd_adt1_t *res = (fd_adt1_t *)flick_schema_call1(s->fn_cl, base);
        if (res != NULL && res->tag != 0) {
            *out = res->f0 != NULL ? (void *)flick_rc_retain((flick_header_t *)res->f0) : flick_schema_box_i32(0);
            flick_rc_release(&res->h); return true;
        }
        flick_schema_extract_first_issue(res, path, "refinement failed", pout, mout);
        if (res != NULL) flick_rc_release(&res->h);
        return false;
    }
    if (s->kind == FLICK_SK_LITERALS) {
        void *lit = NULL;
        if (!dec_fln_schema(s->a, fv, ops, path, &lit, pout, mout)) return false;
        for (uint32_t i = 0u; i < s->count; ++i) {
            void *cand = s->items[i];
            if (cand != NULL) (void)flick_rc_retain((flick_header_t *)cand);
            void *cv = s->fn_cl != NULL ? flick_schema_call1(s->fn_cl, cand) : cand;
            bool eq = flick_val_deep_eq((const flick_header_t *)cv, (const flick_header_t *)lit) != 0;
            if (cv != NULL) flick_rc_release((flick_header_t *)cv);
            if (eq) {
                if (lit != NULL) flick_rc_release((flick_header_t *)lit);
                *out = (void *)flick_rc_retain((flick_header_t *)s->items[i]); return true;
            }
        }
        if (lit != NULL) flick_rc_release((flick_header_t *)lit);
        return flick_schema_set_err(pout, mout, path, "unexpected enum literal");
    }
    if (s->kind == FLICK_SK_CHUNK) {
        if (s->pack_fn == NULL) return flick_schema_set_err(pout, mout, path, "missing chunk pack");
        flick_schema_t tmp = *s; tmp.kind = FLICK_SK_LIST; tmp.pack_fn = NULL;
        void *lst = NULL;
        if (!dec_fln_schema(&tmp, fv, ops, path, &lst, pout, mout)) return false;
        *out = s->pack_fn(lst); return true;
    }
    if (s->kind == FLICK_SK_UNKNOWN) { *out = (void *)flick_rc_retain((flick_header_t *)fv); return true; }
    int32_t b = 0, suf = FLN_SUF_NONE; double d = 0.0; void *p0 = NULL, *p1 = NULL;
    int32_t tag = ops->inspect(fv, &b, &d, &suf, &p0, &p1);
    bool ok = false;
    switch (s->kind) {
    case FLICK_SK_UNIT:
        if (tag == FLN_V_UNIT) { *out = flick_schema_box_i32(0); ok = true; }
        else flick_schema_set_err(pout, mout, path, "expected ()");
        break;
    case FLICK_SK_BOOL:
        if (tag == FLN_V_BOOL) { *out = flick_schema_box_i32(b ? 1 : 0); ok = true; }
        else flick_schema_set_err(pout, mout, path, "expected Bool");
        break;
    case FLICK_SK_INT: { int64_t v = 0; ok = dec_signed(tag, suf, FLN_SUF_I32, p0, -2147483648LL, 2147483647LL, path, &v, pout, mout); if (ok) *out = flick_schema_box_i32((int32_t)v); break; }
    case FLICK_SK_INT8: { int64_t v = 0; ok = dec_signed(tag, suf, FLN_SUF_I8, p0, -128LL, 127LL, path, &v, pout, mout); if (ok) *out = flick_schema_box_i32((int32_t)v); break; }
    case FLICK_SK_INT16: { int64_t v = 0; ok = dec_signed(tag, suf, FLN_SUF_I16, p0, -32768LL, 32767LL, path, &v, pout, mout); if (ok) *out = flick_schema_box_i32((int32_t)v); break; }
    case FLICK_SK_INT64: { int64_t v = 0; ok = dec_signed(tag, suf, FLN_SUF_I64, p0, INT64_MIN, INT64_MAX, path, &v, pout, mout); if (ok) *out = flick_schema_box_i64(v); break; }
    case FLICK_SK_UINT8: { uint64_t v = 0u; ok = dec_unsigned(tag, suf, FLN_SUF_U8, p0, 255ULL, path, &v, pout, mout); if (ok) *out = flick_schema_box_i32((int32_t)v); break; }
    case FLICK_SK_UINT16: { uint64_t v = 0u; ok = dec_unsigned(tag, suf, FLN_SUF_U16, p0, 65535ULL, path, &v, pout, mout); if (ok) *out = flick_schema_box_i32((int32_t)v); break; }
    case FLICK_SK_UINT32: { uint64_t v = 0u; ok = dec_unsigned(tag, suf, FLN_SUF_U32, p0, 4294967295ULL, path, &v, pout, mout); if (ok) *out = flick_schema_box_i32((int32_t)(uint32_t)v); break; }
    case FLICK_SK_UINT64: { uint64_t v = 0u; ok = dec_unsigned(tag, suf, FLN_SUF_U64, p0, UINT64_MAX, path, &v, pout, mout); if (ok) *out = flick_schema_box_i64((int64_t)v); break; }
    case FLICK_SK_BIGINT:
        if (tag == FLN_V_BIGINT) { *out = p0; p0 = NULL; ok = true; }
        else flick_schema_set_err(pout, mout, path, "expected BigInt");
        break;
    case FLICK_SK_NUMBER:
        if (tag == FLN_V_FLOAT && suf == FLN_SUF_NONE) { *out = flick_schema_box_f64(d); ok = true; }
        else if (tag == FLN_V_INT && suf == FLN_SUF_NONE) { *out = flick_schema_box_f64(flick_bigint_to_f64((const flick_bigint_t *)p0)); ok = true; }
        else flick_schema_set_err(pout, mout, path, "expected Float");
        break;
    case FLICK_SK_FLOAT32:
        if (tag == FLN_V_FLOAT && (suf == FLN_SUF_NONE || suf == FLN_SUF_F32)) { *out = flick_schema_box_f32((float)d); ok = true; }
        else if (tag == FLN_V_INT && suf == FLN_SUF_NONE) { *out = flick_schema_box_f32((float)flick_bigint_to_f64((const flick_bigint_t *)p0)); ok = true; }
        else flick_schema_set_err(pout, mout, path, "expected Float32");
        break;
    case FLICK_SK_STRING:
        if (tag == FLN_V_STRING) { *out = p0; p0 = NULL; ok = true; }
        else flick_schema_set_err(pout, mout, path, "expected String");
        break;
    case FLICK_SK_LIST: {
        if (tag != FLN_V_LIST) { flick_schema_set_err(pout, mout, path, "expected List"); break; }
        const flick_array_t *src = (const flick_array_t *)p0; uint32_t n = flick_array_len(src);
        flick_array_t *arr = new_ptr_list(n); ok = true;
        for (uint32_t i = 0u; i < n; ++i) {
            void *el = flick_array_load_ptr_retained(src, i); void *dec = NULL;
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            ok = dec_fln_schema(s->a, el, ops, ip, &dec, pout, mout);
            flick_rc_release(&ip->header);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
            if (!ok) { flick_rc_release(&arr->header); break; }
            flick_array_store_ptr(arr, i, (flick_header_t *)dec);
        }
        if (ok) *out = s->pack_fn != NULL ? s->pack_fn(arr) : (void *)arr;
        break;
    }
    case FLICK_SK_TUPLE: {
        if (tag != FLN_V_TUPLE) { flick_schema_set_err(pout, mout, path, "expected Tuple"); break; }
        const flick_array_t *src = (const flick_array_t *)p0;
        if (flick_array_len(src) != s->count) { flick_schema_set_err(pout, mout, path, "wrong tuple length"); break; }
        void **vals = (void **)fd_alloc((size_t)(s->count > 0u ? s->count : 1u) * sizeof(void *));
        ok = true;
        for (uint32_t i = 0u; i < s->count; ++i) {
            void *el = flick_array_load_ptr_retained(src, i);
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            ok = dec_fln_schema((flick_schema_t *)s->items[i], el, ops, ip, &vals[i], pout, mout);
            flick_rc_release(&ip->header);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
            if (!ok) { for (uint32_t j = 0u; j < i; ++j) if (vals[j] != NULL) flick_rc_release((flick_header_t *)vals[j]); break; }
        }
        if (ok) *out = flick_schema_alloc_adt_ptrs(0u, vals, s->count);
        fd_free(vals); break;
    }
    case FLICK_SK_OPTION: {
        if (tag != FLN_V_CTOR) { flick_schema_set_err(pout, mout, path, "expected Option"); break; }
        flick_utf16_t *nm = (flick_utf16_t *)p0; const flick_array_t *args = (const flick_array_t *)p1;
        flick_utf16_t *s_none = flick_utf16_from_ascii("None", 4u);
        flick_utf16_t *s_some = flick_utf16_from_ascii("Some", 4u);
        if (flick_utf16_eq(nm, s_none) && flick_array_len(args) == 0u) {
            *out = flick_schema_alloc_adt_ptrs(0u, NULL, 0u); ok = true;
        } else if (flick_utf16_eq(nm, s_some) && flick_array_len(args) == 1u) {
            void *a0 = flick_array_load_ptr_retained(args, 0u); void *inner = NULL;
            ok = dec_fln_schema(s->a, a0, ops, path, &inner, pout, mout);
            if (a0 != NULL) flick_rc_release((flick_header_t *)a0);
            if (ok) *out = flick_schema_alloc_adt_ptrs(1u, &inner, 1u);
        } else flick_schema_set_err(pout, mout, path, "expected Some or None");
        flick_rc_release(&s_none->header); flick_rc_release(&s_some->header);
        break;
    }
    case FLICK_SK_RESULT: {
        if (tag != FLN_V_CTOR) { flick_schema_set_err(pout, mout, path, "expected Result"); break; }
        flick_utf16_t *nm = (flick_utf16_t *)p0; const flick_array_t *args = (const flick_array_t *)p1;
        flick_utf16_t *s_ok = flick_utf16_from_ascii("Ok", 2u);
        flick_utf16_t *s_err = flick_utf16_from_ascii("Err", 3u);
        bool is_ok = flick_utf16_eq(nm, s_ok), is_err = flick_utf16_eq(nm, s_err);
        flick_rc_release(&s_ok->header); flick_rc_release(&s_err->header);
        if ((!is_ok && !is_err) || flick_array_len(args) != 1u) { flick_schema_set_err(pout, mout, path, "expected Ok or Err"); break; }
        void *a0 = flick_array_load_ptr_retained(args, 0u); void *inner = NULL;
        flick_utf16_t *sub = flick_schema_path_ascii(path, is_ok ? "ok" : "err");
        ok = dec_fln_schema(is_ok ? s->b : s->a, a0, ops, sub, &inner, pout, mout);
        flick_rc_release(&sub->header);
        if (a0 != NULL) flick_rc_release((flick_header_t *)a0);
        if (ok) *out = flick_schema_alloc_adt_ptrs(is_ok ? 1u : 0u, &inner, 1u);
        break;
    }
    case FLICK_SK_RECORD: {
        if (tag != FLN_V_RECORD) { flick_schema_set_err(pout, mout, path, "expected Record"); break; }
        const flick_array_t *ks = (const flick_array_t *)p0, *vs = (const flick_array_t *)p1;
        uint32_t rn = flick_array_len(ks);
        flick_dict_t *d = flick_dict_ro_new(s->count > 0u ? s->count : 1u); ok = true;
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i]; void *hit_v = NULL;
            for (uint32_t j = 0u; j < rn; ++j) {
                flick_utf16_t *rk = (flick_utf16_t *)flick_array_load_ptr_retained(ks, j);
                bool eq = flick_utf16_eq(rk, f->label); flick_rc_release(&rk->header);
                if (eq) { if (hit_v != NULL) flick_rc_release((flick_header_t *)hit_v); hit_v = flick_array_load_ptr_retained(vs, j); }
            }
            flick_utf16_t *fp = flick_schema_path_field(path, f->label);
            if (hit_v == NULL) { flick_schema_set_err(pout, mout, fp, "a missing key"); flick_rc_release(&fp->header); ok = false; break; }
            void *dec = NULL;
            ok = dec_fln_schema(f->schema, hit_v, ops, fp, &dec, pout, mout);
            flick_rc_release(&fp->header); flick_rc_release((flick_header_t *)hit_v);
            if (!ok) break;
            flick_dict_ro_set(d, f->label, (flick_header_t *)dec);
            if (dec != NULL) flick_rc_release((flick_header_t *)dec);
        }
        if (ok) {
            for (uint32_t j = 0u; j < rn; ++j) {
                flick_utf16_t *rk = (flick_utf16_t *)flick_array_load_ptr_retained(ks, j);
                bool known = false;
                for (uint32_t i = 0u; i < s->count; ++i) {
                    if (flick_utf16_eq(rk, ((flick_schema_field_t *)s->items[i])->label)) { known = true; break; }
                }
                if (!known) {
                    flick_utf16_t *kp = flick_schema_path_field(path, rk);
                    flick_schema_set_err(pout, mout, kp, "an unknown key");
                    flick_rc_release(&kp->header); flick_rc_release(&rk->header); ok = false; break;
                }
                flick_rc_release(&rk->header);
            }
        }
        if (ok) *out = d; else flick_rc_release((flick_header_t *)d);
        break;
    }
    case FLICK_SK_ADT: {
        if (tag != FLN_V_CTOR) { flick_schema_set_err(pout, mout, path, "expected constructor"); break; }
        flick_utf16_t *nm = (flick_utf16_t *)p0; const flick_array_t *args = (const flick_array_t *)p1;
        flick_schema_case_t *hit = NULL;
        for (uint32_t ci = 0u; ci < s->count; ++ci) {
            flick_schema_case_t *c = (flick_schema_case_t *)s->items[ci];
            if (flick_utf16_eq(nm, c->name)) { hit = c; break; }
        }
        if (hit == NULL) { flick_schema_set_err(pout, mout, path, "unknown constructor"); break; }
        if (flick_array_len(args) != hit->arity) { flick_schema_set_err(pout, mout, path, "wrong constructor arity"); break; }
        void *vals[32]; ok = true;
        for (uint32_t i = 0u; i < hit->arity; ++i) {
            void *ai = flick_array_load_ptr_retained(args, i);
            char ak[16]; flick_schema_fmt_arg_key(ak, i);
            flick_utf16_t *kp = flick_schema_path_ascii(path, ak);
            ok = dec_fln_schema(hit->fields[i], ai, ops, kp, &vals[i], pout, mout);
            flick_rc_release(&kp->header);
            if (ai != NULL) flick_rc_release((flick_header_t *)ai);
            if (!ok) { for (uint32_t j = 0u; j < i; ++j) if (vals[j] != NULL) flick_rc_release((flick_header_t *)vals[j]); break; }
        }
        if (ok) {
            if (hit->build_fn != NULL) *out = hit->build_fn(vals);
            else if (hit->is_enum) *out = flick_schema_box_i32((int32_t)hit->tag);
            else *out = flick_schema_alloc_adt_ptrs(hit->tag, vals, hit->arity);
        }
        break;
    }
    case FLICK_SK_ENUM_TAGS: {
        if (tag != FLN_V_CTOR || flick_array_len((const flick_array_t *)p1) != 0u) {
            flick_schema_set_err(pout, mout, path, "expected enum tag"); break;
        }
        flick_utf16_t *nm = (flick_utf16_t *)p0;
        for (uint32_t i = 0u; i < s->count; ++i) {
            fd_adt2_t *pair = (fd_adt2_t *)s->items[i];
            if (pair != NULL && flick_utf16_eq(nm, (const flick_utf16_t *)pair->f0)) {
                *out = (void *)flick_rc_retain((flick_header_t *)pair->f1); ok = true; break;
            }
        }
        if (!ok) flick_schema_set_err(pout, mout, path, "unknown enum tag");
        break;
    }
    default: flick_schema_set_err(pout, mout, path, "unsupported FLN schema decode"); break;
    }
    if (p0 != NULL) flick_rc_release((flick_header_t *)p0);
    if (p1 != NULL) flick_rc_release((flick_header_t *)p1);
    return ok;
}

bool flick_codec_rt_decode_fln(
    flick_codec_t *c, void *fln_val, const flick_fln_ops_t *ops,
    void **out_boxed, flick_utf16_t **path_out, flick_utf16_t **msg_out
) {
    return dec_fln_codec(c, fln_val, ops, NULL, out_boxed, path_out, msg_out);
}
