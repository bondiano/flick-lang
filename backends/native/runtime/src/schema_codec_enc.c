/*
 * Dynamic JSON runtime encoder (`schema_codec_enc.c`). Freestanding-safe.
 */
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_schema.h"

#ifdef __wasm__
static bool ce_isnan(double x) { return x != x; }
static bool ce_isinf(double x) { return x > 1.7976931348623157e308 || x < -1.7976931348623157e308; }
#else
#include <math.h>
static bool ce_isnan(double x) { return isnan(x) != 0; }
static bool ce_isinf(double x) { return isinf(x) != 0; }
#endif

typedef struct ce_adt1 { flick_header_t h; int32_t tag; void *f0; } ce_adt1_t;
typedef struct ce_adt2 { flick_header_t h; int32_t tag; void *f0; void *f1; } ce_adt2_t;

static void push_lit(flick_json_buf_t *b, const char *s) {
    uint32_t n = 0u; while (s[n] != '\0') ++n;
    flick_jbuf_push_ascii(b, s, n);
}

static bool enc_codec(
    flick_codec_t *c, void *val, flick_json_buf_t *buf,
    const flick_utf16_t *path, flick_utf16_t **pout, flick_utf16_t **mout
);

static bool enc_schema(
    flick_schema_t *s, void *val, flick_json_buf_t *buf,
    const flick_utf16_t *path, flick_utf16_t **pout, flick_utf16_t **mout
) {
    s = flick_schema_resolve(s);
    if (s == NULL) return flick_schema_set_err(pout, mout, path, "missing schema");
    switch (s->kind) {
    case FLICK_SK_UNIT: push_lit(buf, "null"); return true;
    case FLICK_SK_BOOL: flick_jbuf_push_bool(buf, (flick_schema_read_i32(val) & 1) != 0); return true;
    case FLICK_SK_INT: flick_jbuf_push_i64(buf, (int64_t)flick_schema_read_i32(val)); return true;
    case FLICK_SK_INT8: flick_jbuf_push_i64(buf, (int64_t)flick_schema_read_i8(val)); return true;
    case FLICK_SK_INT16: flick_jbuf_push_i64(buf, (int64_t)flick_schema_read_i16(val)); return true;
    case FLICK_SK_UINT8: flick_jbuf_push_u64(buf, (uint64_t)flick_schema_read_u8(val)); return true;
    case FLICK_SK_UINT16: flick_jbuf_push_u64(buf, (uint64_t)flick_schema_read_u16(val)); return true;
    case FLICK_SK_UINT32: flick_jbuf_push_u64(buf, (uint64_t)(uint32_t)flick_schema_read_i32(val)); return true;
    case FLICK_SK_INT64: {
        flick_utf16_t *st = flick_utf16_from_i64(flick_schema_read_i64(val));
        flick_jbuf_push_json_str(buf, st); flick_rc_release(&st->header); return true;
    }
    case FLICK_SK_UINT64: {
        flick_utf16_t *st = flick_utf16_from_u64((uint64_t)flick_schema_read_i64(val));
        flick_jbuf_push_json_str(buf, st); flick_rc_release(&st->header); return true;
    }
    case FLICK_SK_BIGINT: {
        flick_utf16_t *st = flick_bigint_to_utf16((const flick_bigint_t *)val);
        flick_jbuf_push_json_str(buf, st); flick_rc_release(&st->header); return true;
    }
    case FLICK_SK_NUMBER:
    case FLICK_SK_FLOAT32: {
        double d = s->kind == FLICK_SK_FLOAT32
            ? (double)flick_schema_read_f32(val) : flick_schema_read_f64(val);
        if (ce_isnan(d)) return flick_schema_set_err(pout, mout, path, "NaN has no JSON form");
        if (ce_isinf(d)) return flick_schema_set_err(pout, mout, path, d < 0.0 ? "-Infinity has no JSON form" : "Infinity has no JSON form");
        flick_jbuf_push_f64(buf, d); return true;
    }
    case FLICK_SK_STRING: flick_jbuf_push_json_str(buf, (const flick_utf16_t *)val); return true;
    case FLICK_SK_UNKNOWN: {
        if (val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_JSON) {
            flick_utf16_t *st = flick_json_stringify((flick_json_doc_t *)val);
            flick_jbuf_push_utf16_raw(buf, st); flick_rc_release(&st->header); return true;
        }
        push_lit(buf, "null"); return true;
    }
    case FLICK_SK_LIST: {
        const flick_array_t *arr = (const flick_array_t *)val;
        uint32_t n = flick_array_len(arr);
        push_lit(buf, "[");
        for (uint32_t i = 0u; i < n; ++i) {
            if (i > 0u) push_lit(buf, ",");
            void *el = flick_array_load_ptr_retained(arr, i);
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = enc_schema(s->a, el, buf, ip, pout, mout);
            flick_rc_release(&ip->header);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
            if (!ok) return false;
        }
        push_lit(buf, "]"); return true;
    }
    case FLICK_SK_CHUNK: {
        if (s->unpack_fn == NULL) return flick_schema_set_err(pout, mout, path, "missing chunk unpack");
        void *lst = s->unpack_fn(val);
        flick_schema_t tmp = *s; tmp.kind = FLICK_SK_LIST;
        bool ok = enc_schema(&tmp, lst, buf, path, pout, mout);
        if (lst != NULL) flick_rc_release((flick_header_t *)lst);
        return ok;
    }
    case FLICK_SK_OPTION: {
        const ce_adt1_t *opt = (const ce_adt1_t *)val;
        if (opt == NULL || opt->tag == 0) { push_lit(buf, "null"); return true; }
        return enc_schema(s->a, opt->f0, buf, path, pout, mout);
    }
    case FLICK_SK_RESULT: {
        const ce_adt1_t *r = (const ce_adt1_t *)val;
        bool is_ok = r != NULL && r->tag != 0;
        push_lit(buf, is_ok ? "{\"ok\":" : "{\"err\":");
        flick_utf16_t *sub = flick_schema_path_ascii(path, is_ok ? "ok" : "err");
        bool ok = enc_schema(is_ok ? s->b : s->a, r != NULL ? r->f0 : NULL, buf, sub, pout, mout);
        flick_rc_release(&sub->header); push_lit(buf, "}"); return ok;
    }
    case FLICK_SK_RECORD: {
        push_lit(buf, "{");
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            if (i > 0u) push_lit(buf, ",");
            flick_jbuf_push_json_str(buf, f->label); push_lit(buf, ":");
            void *fv = flick_rec_get_utf16((const flick_header_t *)val, f->label);
            flick_utf16_t *fp = flick_schema_path_field(path, f->label);
            bool ok = enc_schema(f->schema, fv, buf, fp, pout, mout);
            flick_rc_release(&fp->header);
            if (fv != NULL) flick_rc_release((flick_header_t *)fv);
            if (!ok) return false;
        }
        push_lit(buf, "}"); return true;
    }
    case FLICK_SK_TUPLE: {
        size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
        void *const *slots = (void *const *)((const uint8_t *)val + off);
        push_lit(buf, "[");
        for (uint32_t i = 0u; i < s->count; ++i) {
            if (i > 0u) push_lit(buf, ",");
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = enc_schema((flick_schema_t *)s->items[i], slots[i], buf, ip, pout, mout);
            flick_rc_release(&ip->header);
            if (!ok) return false;
        }
        push_lit(buf, "]"); return true;
    }
    case FLICK_SK_ADT: {
        for (uint32_t ci = 0u; ci < s->count; ++ci) {
            flick_schema_case_t *c = (flick_schema_case_t *)s->items[ci];
            void *args_buf[32]; bool matched = false;
            if (c->extract_fn != NULL) {
                matched = c->extract_fn(val, args_buf);
            } else if (c->is_enum) {
                matched = val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_BOX
                    && flick_schema_read_i32(val) == (int32_t)c->tag;
            } else if (val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_ADT
                && ((ce_adt1_t *)val)->tag == (int32_t)c->tag)
            {
                matched = true;
                size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
                void *const *slots = (void *const *)((const uint8_t *)val + off);
                for (uint32_t k = 0u; k < c->arity; ++k) {
                    args_buf[k] = slots[k] != NULL ? (void *)flick_rc_retain((flick_header_t *)slots[k]) : NULL;
                }
            }
            if (!matched) continue;
            push_lit(buf, "{\"_tag\":"); flick_jbuf_push_json_str(buf, c->name);
            bool ok = true;
            for (uint32_t k = 0u; k < c->arity; ++k) {
                if (ok) {
                    char key[16]; flick_schema_fmt_arg_key(key, k);
                    push_lit(buf, ",\""); push_lit(buf, key); push_lit(buf, "\":");
                    flick_utf16_t *kp = flick_schema_path_ascii(path, key);
                    ok = enc_schema(c->fields[k], args_buf[k], buf, kp, pout, mout);
                    flick_rc_release(&kp->header);
                }
                if (args_buf[k] != NULL) flick_rc_release((flick_header_t *)args_buf[k]);
            }
            push_lit(buf, "}"); return ok;
        }
        return flick_schema_set_err(pout, mout, path, "unknown variant constructor");
    }
    case FLICK_SK_LITERALS: {
        if (s->fn_cl == NULL) return enc_schema(s->a, val, buf, path, pout, mout);
        (void)flick_rc_retain((flick_header_t *)val);
        void *lit = flick_schema_call1(s->fn_cl, val);
        bool ok = enc_schema(s->a, lit, buf, path, pout, mout);
        if (lit != NULL) flick_rc_release((flick_header_t *)lit);
        return ok;
    }
    case FLICK_SK_ENUM_TAGS: {
        for (uint32_t i = 0u; i < s->count; ++i) {
            ce_adt2_t *pair = (ce_adt2_t *)s->items[i];
            if (pair != NULL && flick_val_deep_eq((const flick_header_t *)pair->f1, (const flick_header_t *)val) != 0) {
                push_lit(buf, "{\"_tag\":");
                flick_jbuf_push_json_str(buf, (const flick_utf16_t *)pair->f0);
                push_lit(buf, "}"); return true;
            }
        }
        return flick_schema_set_err(pout, mout, path, "unknown enum tag");
    }
    case FLICK_SK_UNBOXED: {
        void *inner = (val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_ADT)
            ? ((const ce_adt1_t *)val)->f0 : val;
        return enc_schema(s->a, inner, buf, path, pout, mout);
    }
    case FLICK_SK_REFINED: {
        flick_schema_t *base = flick_schema_resolve(s->a);
        bool keep_adt = base != NULL && (
            base->kind == FLICK_SK_CHUNK || base->kind == FLICK_SK_ADT
            || base->kind == FLICK_SK_OPTION || base->kind == FLICK_SK_RESULT
            || base->kind == FLICK_SK_TUPLE
        );
        void *inner = (!keep_adt && val != NULL && ((flick_header_t *)val)->tag == FLICK_TAG_ADT)
            ? ((const ce_adt1_t *)val)->f0 : val;
        return enc_schema(s->a, inner, buf, path, pout, mout);
    }
    case FLICK_SK_CODEC: return enc_codec((flick_codec_t *)s->extra_ptr, val, buf, path, pout, mout);
    default: return flick_schema_set_err(pout, mout, path, "schema has no JSON form");
    }
}

static bool enc_codec(
    flick_codec_t *c, void *val, flick_json_buf_t *buf,
    const flick_utf16_t *path, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (c == NULL) return flick_schema_set_err(pout, mout, path, "null codec");
    switch (c->kind) {
    case FLICK_CK_SCHEMA_JSON: return enc_schema(c->schema, val, buf, path, pout, mout);
    case FLICK_CK_JSON_RAW: {
        flick_json_doc_t *doc = (flick_json_doc_t *)val;
        if (!flick_json_validate_doc(doc, pout, mout)) return false;
        flick_utf16_t *st = flick_json_stringify(doc);
        flick_jbuf_push_utf16_raw(buf, st); flick_rc_release(&st->header); return true;
    }
    case FLICK_CK_BOOL: flick_jbuf_push_bool(buf, (flick_schema_read_i32(val) & 1) != 0); return true;
    case FLICK_CK_LIST: {
        const flick_array_t *arr = (const flick_array_t *)val;
        uint32_t n = flick_array_len(arr);
        push_lit(buf, "[");
        for (uint32_t i = 0u; i < n; ++i) {
            if (i > 0u) push_lit(buf, ",");
            void *el = flick_array_load_ptr_retained(arr, i);
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = enc_codec(c->inner, el, buf, ip, pout, mout);
            flick_rc_release(&ip->header);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
            if (!ok) return false;
        }
        push_lit(buf, "]"); return true;
    }
    case FLICK_CK_TAGGED_OPTION: {
        const ce_adt1_t *opt = (const ce_adt1_t *)val;
        if (opt == NULL || opt->tag == 0) { push_lit(buf, "{\"_tag\":\"None\"}"); return true; }
        push_lit(buf, "{\"_tag\":\"Some\",\"value\":");
        bool ok = enc_codec(c->inner, opt->f0, buf, path, pout, mout);
        push_lit(buf, "}"); return ok;
    }
    case FLICK_CK_OPTION_NULL: case FLICK_CK_OPTION_NULLISH: {
        const ce_adt1_t *opt = (const ce_adt1_t *)val;
        if (opt == NULL || opt->tag == 0) { push_lit(buf, "null"); return true; }
        return enc_codec(c->inner, opt->f0, buf, path, pout, mout);
    }
    case FLICK_CK_IGNORE_EXTRA: case FLICK_CK_CHECK:
        return enc_codec(c->inner, val, buf, path, pout, mout);
    case FLICK_CK_TRANSFORM: case FLICK_CK_TRANSFORM_RESULT: {
        if (val != NULL) (void)flick_rc_retain((flick_header_t *)val);
        void *mid = flick_schema_call1(c->enc_cl, val);
        bool ok = enc_codec(c->inner, mid, buf, path, pout, mout);
        if (mid != NULL) flick_rc_release((flick_header_t *)mid);
        return ok;
    }
    case FLICK_CK_RECORD: {
        push_lit(buf, "{"); bool first = true;
        for (flick_dsl_field_t *f = c->fields; f != NULL; f = f->next) {
            void *fv = flick_rec_get_utf16((const flick_header_t *)val, f->label);
            if (f->optional && fv != NULL && ((ce_adt1_t *)fv)->tag == 0) {
                flick_rc_release((flick_header_t *)fv); continue;
            }
            if (!first) push_lit(buf, ",");
            first = false;
            flick_jbuf_push_json_str(buf, f->wire); push_lit(buf, ":");
            void *ev = (f->optional && fv != NULL) ? ((ce_adt1_t *)fv)->f0 : fv;
            flick_utf16_t *fp = flick_schema_path_field(path, f->wire);
            bool ok = enc_codec(f->codec, ev, buf, fp, pout, mout);
            flick_rc_release(&fp->header);
            if (fv != NULL) flick_rc_release((flick_header_t *)fv);
            if (!ok) return false;
        }
        push_lit(buf, "}"); return true;
    }
    default: return flick_schema_set_err(pout, mout, path, "unsupported codec encode");
    }
}

bool flick_codec_rt_encode_json(
    flick_codec_t *c, void *boxed_val, flick_json_buf_t *buf,
    flick_utf16_t **path_out, flick_utf16_t **msg_out
) {
    return enc_codec(c, boxed_val, buf, NULL, path_out, msg_out);
}
