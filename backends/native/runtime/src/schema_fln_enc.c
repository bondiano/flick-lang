/*
 * Dynamic FLN runtime encoder (`schema_fln_enc.c`). Freestanding-safe.
 */
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_schema.h"

#ifdef __wasm__
static bool fe_isnan(double x) { return x != x; }
static bool fe_isinf(double x) { return x > 1.7976931348623157e308 || x < -1.7976931348623157e308; }
#else
#include <math.h>
static bool fe_isnan(double x) { return isnan(x) != 0; }
static bool fe_isinf(double x) { return isinf(x) != 0; }
#endif

typedef struct fe_adt1 { flick_header_t h; int32_t tag; void *f0; } fe_adt1_t;
typedef struct fe_adt2 { flick_header_t h; int32_t tag; void *f0; void *f1; } fe_adt2_t;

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

static bool check_fln_finite(void *fv, const flick_fln_ops_t *ops) {
    int32_t b = 0, suf = -1; double d = 0.0; void *p0 = NULL, *p1 = NULL;
    int32_t tag = ops->inspect(fv, &b, &d, &suf, &p0, &p1);
    bool ok = true;
    if (tag == FLN_V_FLOAT) ok = !fe_isnan(d) && !fe_isinf(d);
    else if (tag == FLN_V_TUPLE || tag == FLN_V_LIST) {
        const flick_array_t *arr = (const flick_array_t *)p0;
        for (uint32_t i = 0u, n = flick_array_len(arr); i < n && ok; ++i) {
            void *el = flick_array_load_ptr_retained(arr, i);
            ok = check_fln_finite(el, ops);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
        }
    } else if (tag == FLN_V_RECORD || tag == FLN_V_CTOR) {
        const flick_array_t *arr = (const flick_array_t *)p1;
        for (uint32_t i = 0u, n = flick_array_len(arr); i < n && ok; ++i) {
            void *el = flick_array_load_ptr_retained(arr, i);
            ok = check_fln_finite(el, ops);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
        }
    }
    if (p0 != NULL) flick_rc_release((flick_header_t *)p0);
    if (p1 != NULL) flick_rc_release((flick_header_t *)p1);
    return ok;
}

static bool enc_fln_schema(
    flick_schema_t *s, void *val, const flick_fln_ops_t *ops,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
);

static bool enc_fln_codec(
    flick_codec_t *c, void *val, const flick_fln_ops_t *ops,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (c == NULL) return flick_schema_set_err(pout, mout, path, "null codec");
    switch (c->kind) {
    case FLICK_CK_SCHEMA_FLN: case FLICK_CK_SCHEMA_JSON:
        return enc_fln_schema(c->schema, val, ops, path, out, pout, mout);
    case FLICK_CK_TRANSFORM: case FLICK_CK_TRANSFORM_RESULT: {
        if (val != NULL) (void)flick_rc_retain((flick_header_t *)val);
        void *mid = flick_schema_call1(c->enc_cl, val);
        bool ok = enc_fln_codec(c->inner, mid, ops, path, out, pout, mout);
        if (mid != NULL) flick_rc_release((flick_header_t *)mid);
        return ok;
    }
    case FLICK_CK_CHECK: case FLICK_CK_IGNORE_EXTRA:
        return enc_fln_codec(c->inner, val, ops, path, out, pout, mout);
    default: return flick_schema_set_err(pout, mout, path, "unsupported FLN codec encode");
    }
}

static bool enc_fln_schema(
    flick_schema_t *s, void *val, const flick_fln_ops_t *ops,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
) {
    s = flick_schema_resolve(s);
    if (s == NULL) return flick_schema_set_err(pout, mout, path, "missing schema");
    switch (s->kind) {
    case FLICK_SK_UNIT: *out = ops->mk_unit(); return true;
    case FLICK_SK_BOOL: *out = ops->mk_bool((flick_schema_read_i32(val) & 1) != 0 ? 1 : 0); return true;
    case FLICK_SK_INT: *out = ops->mk_int(flick_bigint_from_i64((int64_t)flick_schema_read_i32(val)), FLN_SUF_NONE); return true;
    case FLICK_SK_INT8: *out = ops->mk_int(flick_bigint_from_i64((int64_t)flick_schema_read_i8(val)), FLN_SUF_I8); return true;
    case FLICK_SK_INT16: *out = ops->mk_int(flick_bigint_from_i64((int64_t)flick_schema_read_i16(val)), FLN_SUF_I16); return true;
    case FLICK_SK_INT64: *out = ops->mk_int(flick_bigint_from_i64(flick_schema_read_i64(val)), FLN_SUF_I64); return true;
    case FLICK_SK_UINT8: *out = ops->mk_int(flick_bigint_from_u64((uint64_t)flick_schema_read_u8(val)), FLN_SUF_U8); return true;
    case FLICK_SK_UINT16: *out = ops->mk_int(flick_bigint_from_u64((uint64_t)flick_schema_read_u16(val)), FLN_SUF_U16); return true;
    case FLICK_SK_UINT32: *out = ops->mk_int(flick_bigint_from_u64((uint64_t)(uint32_t)flick_schema_read_i32(val)), FLN_SUF_U32); return true;
    case FLICK_SK_UINT64: *out = ops->mk_int(flick_bigint_from_u64((uint64_t)flick_schema_read_i64(val)), FLN_SUF_U64); return true;
    case FLICK_SK_BIGINT: *out = ops->mk_bigint((void *)flick_rc_retain((flick_header_t *)val)); return true;
    case FLICK_SK_NUMBER: case FLICK_SK_FLOAT32: {
        double d = s->kind == FLICK_SK_FLOAT32 ? (double)flick_schema_read_f32(val) : flick_schema_read_f64(val);
        if (fe_isnan(d) || fe_isinf(d)) {
            return flick_schema_set_err(pout, mout, path, "non-finite float has no FLN representation");
        }
        *out = ops->mk_float(d, s->kind == FLICK_SK_FLOAT32 ? FLN_SUF_F32 : FLN_SUF_NONE); return true;
    }
    case FLICK_SK_STRING: *out = ops->mk_string((void *)flick_rc_retain((flick_header_t *)val)); return true;
    case FLICK_SK_UNKNOWN:
        if (!check_fln_finite(val, ops)) {
            return flick_schema_set_err(pout, mout, path, "non-finite float has no FLN representation");
        }
        *out = (void *)flick_rc_retain((flick_header_t *)val); return true;
    case FLICK_SK_LIST: {
        const flick_array_t *src = (const flick_array_t *)val;
        uint32_t n = flick_array_len(src);
        flick_array_t *dst = new_ptr_list(n);
        for (uint32_t i = 0u; i < n; ++i) {
            void *el = flick_array_load_ptr_retained(src, i); void *fv = NULL;
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = enc_fln_schema(s->a, el, ops, ip, &fv, pout, mout);
            flick_rc_release(&ip->header);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
            if (!ok) { flick_rc_release(&dst->header); return false; }
            flick_array_store_ptr(dst, i, (flick_header_t *)fv);
        }
        *out = ops->mk_list(dst); return true;
    }
    case FLICK_SK_CHUNK: {
        if (s->unpack_fn == NULL) return flick_schema_set_err(pout, mout, path, "missing chunk unpack");
        void *lst = s->unpack_fn(val);
        flick_schema_t tmp = *s; tmp.kind = FLICK_SK_LIST;
        bool ok = enc_fln_schema(&tmp, lst, ops, path, out, pout, mout);
        if (lst != NULL) flick_rc_release((flick_header_t *)lst);
        return ok;
    }
    case FLICK_SK_TUPLE: {
        size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
        void *const *slots = (void *const *)((const uint8_t *)val + off);
        flick_array_t *dst = new_ptr_list(s->count);
        for (uint32_t i = 0u; i < s->count; ++i) {
            void *fv = NULL; flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = enc_fln_schema((flick_schema_t *)s->items[i], slots[i], ops, ip, &fv, pout, mout);
            flick_rc_release(&ip->header);
            if (!ok) { flick_rc_release(&dst->header); return false; }
            flick_array_store_ptr(dst, i, (flick_header_t *)fv);
        }
        *out = ops->mk_tuple(dst); return true;
    }
    case FLICK_SK_OPTION: {
        const fe_adt1_t *opt = (const fe_adt1_t *)val;
        if (opt == NULL || opt->tag == 0) {
            *out = ops->mk_ctor(flick_utf16_from_ascii("None", 4u), new_ptr_list(0u)); return true;
        }
        void *fv = NULL;
        if (!enc_fln_schema(s->a, opt->f0, ops, path, &fv, pout, mout)) return false;
        flick_array_t *args = new_ptr_list(1u);
        flick_array_store_ptr(args, 0u, (flick_header_t *)fv);
        *out = ops->mk_ctor(flick_utf16_from_ascii("Some", 4u), args); return true;
    }
    case FLICK_SK_RESULT: {
        const fe_adt1_t *r = (const fe_adt1_t *)val;
        bool is_ok = r != NULL && r->tag != 0; void *fv = NULL;
        if (!enc_fln_schema(is_ok ? s->b : s->a, r != NULL ? r->f0 : NULL, ops, path, &fv, pout, mout)) return false;
        flick_array_t *args = new_ptr_list(1u);
        flick_array_store_ptr(args, 0u, (flick_header_t *)fv);
        *out = ops->mk_ctor(flick_utf16_from_ascii(is_ok ? "Ok" : "Err", is_ok ? 2u : 3u), args);
        return true;
    }
    case FLICK_SK_RECORD: {
        flick_array_t *ks = new_ptr_list(s->count);
        flick_array_t *vs = new_ptr_list(s->count);
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            void *fv = flick_rec_get_utf16((const flick_header_t *)val, f->label);
            void *enc = NULL; flick_utf16_t *fp = flick_schema_path_field(path, f->label);
            bool ok = enc_fln_schema(f->schema, fv, ops, fp, &enc, pout, mout);
            flick_rc_release(&fp->header);
            if (fv != NULL) flick_rc_release((flick_header_t *)fv);
            if (!ok) { flick_rc_release(&ks->header); flick_rc_release(&vs->header); return false; }
            flick_array_store_ptr(ks, i, flick_rc_retain(&f->label->header));
            flick_array_store_ptr(vs, i, (flick_header_t *)enc);
        }
        *out = ops->mk_record(ks, vs); return true;
    }
    case FLICK_SK_ADT: {
        for (uint32_t ci = 0u; ci < s->count; ++ci) {
            flick_schema_case_t *c = (flick_schema_case_t *)s->items[ci];
            void *args_buf[32]; bool matched = false;
            if (c->extract_fn != NULL) matched = c->extract_fn(val, args_buf);
            else if (c->is_enum) matched = val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_BOX
                && flick_schema_read_i32(val) == (int32_t)c->tag;
            else if (val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_ADT
                && ((fe_adt1_t *)val)->tag == (int32_t)c->tag)
            {
                matched = true;
                size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
                void *const *slots = (void *const *)((const uint8_t *)val + off);
                for (uint32_t k = 0u; k < c->arity; ++k) {
                    args_buf[k] = slots[k] != NULL ? (void *)flick_rc_retain((flick_header_t *)slots[k]) : NULL;
                }
            }
            if (!matched) continue;
            flick_array_t *arr = new_ptr_list(c->arity); bool ok = true;
            for (uint32_t k = 0u; k < c->arity; ++k) {
                if (ok) {
                    char ak[16]; flick_schema_fmt_arg_key(ak, k);
                    flick_utf16_t *kp = flick_schema_path_ascii(path, ak);
                    void *ev = NULL;
                    ok = enc_fln_schema(c->fields[k], args_buf[k], ops, kp, &ev, pout, mout);
                    flick_rc_release(&kp->header);
                    if (ok) flick_array_store_ptr(arr, k, (flick_header_t *)ev);
                }
                if (args_buf[k] != NULL) flick_rc_release((flick_header_t *)args_buf[k]);
            }
            if (!ok) { flick_rc_release(&arr->header); return false; }
            *out = ops->mk_ctor((void *)flick_rc_retain(&c->name->header), arr); return true;
        }
        return flick_schema_set_err(pout, mout, path, "unknown variant constructor");
    }
    case FLICK_SK_LITERALS: {
        if (s->fn_cl == NULL) return enc_fln_schema(s->a, val, ops, path, out, pout, mout);
        (void)flick_rc_retain((flick_header_t *)val);
        void *lit = flick_schema_call1(s->fn_cl, val);
        bool ok = enc_fln_schema(s->a, lit, ops, path, out, pout, mout);
        if (lit != NULL) flick_rc_release((flick_header_t *)lit);
        return ok;
    }
    case FLICK_SK_ENUM_TAGS: {
        for (uint32_t i = 0u; i < s->count; ++i) {
            fe_adt2_t *pair = (fe_adt2_t *)s->items[i];
            if (pair != NULL && flick_val_deep_eq((const flick_header_t *)pair->f1, (const flick_header_t *)val) != 0) {
                *out = ops->mk_ctor((void *)flick_rc_retain((flick_header_t *)pair->f0), new_ptr_list(0u));
                return true;
            }
        }
        return flick_schema_set_err(pout, mout, path, "unknown enum tag");
    }
    case FLICK_SK_UNBOXED: {
        void *inner = (val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_ADT)
            ? ((const fe_adt1_t *)val)->f0 : val;
        return enc_fln_schema(s->a, inner, ops, path, out, pout, mout);
    }
    case FLICK_SK_REFINED: {
        flick_schema_t *base = flick_schema_resolve(s->a);
        bool keep_adt = base != NULL && (
            base->kind == FLICK_SK_CHUNK || base->kind == FLICK_SK_ADT
            || base->kind == FLICK_SK_OPTION || base->kind == FLICK_SK_RESULT
            || base->kind == FLICK_SK_TUPLE
        );
        void *inner = (!keep_adt && val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_ADT)
            ? ((const fe_adt1_t *)val)->f0 : val;
        return enc_fln_schema(s->a, inner, ops, path, out, pout, mout);
    }
    case FLICK_SK_CODEC: return enc_fln_codec((flick_codec_t *)s->extra_ptr, val, ops, path, out, pout, mout);
    default: return flick_schema_set_err(pout, mout, path, "schema has no FLN form");
    }
}

bool flick_codec_rt_encode_fln(
    flick_codec_t *c, void *boxed_val, const flick_fln_ops_t *ops,
    void **out_fln, flick_utf16_t **path_out, flick_utf16_t **msg_out
) {
    return enc_fln_codec(c, boxed_val, ops, NULL, out_fln, path_out, msg_out);
}
