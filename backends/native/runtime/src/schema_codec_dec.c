/*
 * Dynamic JSON runtime schema decoder (`schema_codec_dec.c`). Freestanding-safe.
 */
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_ext.h"
#include "flick_native_schema.h"

#ifdef __wasm__
static void *cd_alloc(size_t n) { return flick_wasm_calloc(1u, n); }
static void cd_free(void *p) { flick_wasm_free(p); }
static bool cd_isnan(double x) { return x != x; }
static bool cd_isinf(double x) { return x > 1.7976931348623157e308 || x < -1.7976931348623157e308; }
#else
#include <math.h>
#include <stdlib.h>
static void *cd_alloc(size_t n) { return calloc(1u, n); }
static void cd_free(void *p) { free(p); }
static bool cd_isnan(double x) { return isnan(x) != 0; }
static bool cd_isinf(double x) { return isinf(x) != 0; }
#endif

typedef struct cd_adt1 { flick_header_t h; int32_t tag; void *f0; } cd_adt1_t;

static void push_lit(flick_json_buf_t *b, const char *s) {
    uint32_t n = 0u; while (s[n] != '\0') ++n;
    flick_jbuf_push_ascii(b, s, n);
}

static const char *jnode_desc(const flick_json_doc_t *doc, int32_t node) {
    switch (flick_json_node_kind(doc, node)) {
    case FLICK_JK_NULL: return "null";
    case FLICK_JK_BOOL: return "boolean";
    case FLICK_JK_NUMBER: {
        double d = flick_json_node_f64(doc, node);
        if (cd_isnan(d)) return "NaN";
        if (cd_isinf(d)) return d < 0.0 ? "-Infinity" : "Infinity";
        return "number";
    }
    case FLICK_JK_STRING: return "string";
    case FLICK_JK_ARRAY: return "an array";
    case FLICK_JK_OBJECT: return "an object";
    default: return "unknown";
    }
}

bool flick_codec_fail_exp_got(
    const char *exp, const flick_json_doc_t *doc, int32_t node,
    const flick_utf16_t *path, flick_utf16_t **pout, flick_utf16_t **mout
) {
    const char *got = jnode_desc(doc, node);
    char tmp[160]; uint32_t pos = 0u;
    for (const char *p = exp; *p && pos < 120u; ++p) tmp[pos++] = *p;
    for (const char *p = ", got "; *p && pos < 130u; ++p) tmp[pos++] = *p;
    for (const char *p = got; *p && pos < 159u; ++p) tmp[pos++] = *p;
    tmp[pos] = '\0';
    return flick_schema_set_err(pout, mout, path, tmp);
}

int32_t flick_codec_obj_find_utf16(
    const flick_json_doc_t *doc, int32_t obj, const flick_utf16_t *key
) {
    uint32_t n = (uint32_t)flick_json_node_len(doc, obj);
    int32_t hit = -1;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_utf16_t *ks = flick_json_node_utf16(doc, flick_json_obj_key(doc, obj, i));
        bool eq = flick_utf16_eq(ks, key);
        flick_rc_release(&ks->header);
        if (eq) hit = flick_json_obj_val(doc, obj, i);
    }
    return hit;
}

static bool is_digits_utf16(const flick_utf16_t *s) {
    if (s == NULL || s->len == 0u) return false;
    uint32_t i = (s->units[0] == (uint16_t)'-') ? 1u : 0u;
    if (i >= s->len) return false;
    for (; i < s->len; ++i) {
        if (s->units[i] < (uint16_t)'0' || s->units[i] > (uint16_t)'9') return false;
    }
    return true;
}

static bool dec_int_rng(
    const flick_json_doc_t *doc, int32_t node, double lo, double hi,
    const char *label, const char *rmsg,
    const flick_utf16_t *path, int64_t *vout, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (flick_json_node_kind(doc, node) != FLICK_JK_NUMBER) {
        return flick_codec_fail_exp_got(label, doc, node, path, pout, mout);
    }
    double d = flick_json_node_f64(doc, node);
    if (cd_isnan(d) || cd_isinf(d) || d < lo || d > hi || (double)(int64_t)d != d) {
        return flick_schema_set_err(pout, mout, path, rmsg);
    }
    *vout = (int64_t)d; return true;
}

bool flick_codec_dec_schema_impl(
    flick_schema_t *s, flick_json_doc_t *doc, int32_t node, bool ign,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
) {
    s = flick_schema_resolve(s);
    if (s == NULL) return flick_schema_set_err(pout, mout, path, "missing schema");
    int32_t k = flick_json_node_kind(doc, node);
    switch (s->kind) {
    case FLICK_SK_UNIT:
        if (k != FLICK_JK_NULL) return flick_codec_fail_exp_got("expected null", doc, node, path, pout, mout);
        *out = flick_schema_box_i32(0); return true;
    case FLICK_SK_BOOL:
        if (k != FLICK_JK_BOOL) return flick_codec_fail_exp_got("expected a Bool", doc, node, path, pout, mout);
        *out = flick_schema_box_i32(flick_json_node_bool(doc, node) ? 1 : 0); return true;
    case FLICK_SK_INT: {
        int64_t v = 0;
        if (!dec_int_rng(doc, node, -2147483648.0, 2147483647.0, "expected an Int",
            "expected an Int, an integer from -2147483648 to 2147483647", path, &v, pout, mout)) return false;
        *out = flick_schema_box_i32((int32_t)v); return true;
    }
    case FLICK_SK_INT8: {
        int64_t v = 0;
        if (!dec_int_rng(doc, node, -128.0, 127.0, "expected an Int8",
            "expected an Int8, an integer from -128 to 127", path, &v, pout, mout)) return false;
        *out = flick_schema_box_i32((int32_t)v); return true;
    }
    case FLICK_SK_INT16: {
        int64_t v = 0;
        if (!dec_int_rng(doc, node, -32768.0, 32767.0, "expected an Int16",
            "expected an Int16, an integer from -32768 to 32767", path, &v, pout, mout)) return false;
        *out = flick_schema_box_i32((int32_t)v); return true;
    }
    case FLICK_SK_UINT8: {
        int64_t v = 0;
        if (!dec_int_rng(doc, node, 0.0, 255.0, "expected a UInt8",
            "expected a UInt8, an integer from 0 to 255", path, &v, pout, mout)) return false;
        *out = flick_schema_box_i32((int32_t)v); return true;
    }
    case FLICK_SK_UINT16: {
        int64_t v = 0;
        if (!dec_int_rng(doc, node, 0.0, 65535.0, "expected a UInt16",
            "expected a UInt16, an integer from 0 to 65535", path, &v, pout, mout)) return false;
        *out = flick_schema_box_i32((int32_t)v); return true;
    }
    case FLICK_SK_UINT32: {
        int64_t v = 0;
        if (!dec_int_rng(doc, node, 0.0, 4294967295.0, "expected a UInt32",
            "expected a UInt32, an integer from 0 to 4294967295", path, &v, pout, mout)) return false;
        *out = flick_schema_box_i32((int32_t)(uint32_t)v); return true;
    }
    case FLICK_SK_INT64: case FLICK_SK_UINT64: case FLICK_SK_BIGINT: {
        if (k != FLICK_JK_STRING) return flick_codec_fail_exp_got("expected a string of digits", doc, node, path, pout, mout);
        flick_utf16_t *st = flick_json_node_utf16(doc, node);
        if (!is_digits_utf16(st)) {
            flick_rc_release(&st->header);
            return flick_schema_set_err(pout, mout, path, "expected a string of digits");
        }
        flick_bigint_t *bi = flick_bigint_parse_utf16(st);
        flick_rc_release(&st->header);
        if (bi == NULL) return flick_schema_set_err(pout, mout, path, "expected a string of digits");
        if (s->kind == FLICK_SK_BIGINT) { *out = bi; return true; }
        int64_t iv = 0; uint64_t uv = 0u;
        bool ok = s->kind == FLICK_SK_INT64 ? flick_schema_bi_to_i64(bi, &iv) : flick_schema_bi_to_u64(bi, &uv);
        flick_rc_release(&bi->header);
        if (!ok) return flick_schema_set_err(pout, mout, path, "integer out of range");
        *out = flick_schema_box_i64(s->kind == FLICK_SK_INT64 ? iv : (int64_t)uv); return true;
    }
    case FLICK_SK_NUMBER: case FLICK_SK_FLOAT32: {
        if (k != FLICK_JK_NUMBER) return flick_codec_fail_exp_got("expected a number", doc, node, path, pout, mout);
        double d = flick_json_node_f64(doc, node);
        if (cd_isnan(d) || cd_isinf(d)) return flick_schema_set_err(pout, mout, path, "expected a finite number");
        *out = s->kind == FLICK_SK_FLOAT32 ? flick_schema_box_f32((float)d) : flick_schema_box_f64(d);
        return true;
    }
    case FLICK_SK_STRING:
        if (k != FLICK_JK_STRING) return flick_codec_fail_exp_got("expected a string", doc, node, path, pout, mout);
        *out = flick_json_node_utf16(doc, node); return true;
    case FLICK_SK_UNKNOWN:
        *out = (void *)flick_rc_retain(&doc->header); return true;
    case FLICK_SK_LIST: {
        if (k != FLICK_JK_ARRAY) return flick_codec_fail_exp_got("expected an array", doc, node, path, pout, mout);
        uint32_t n = (uint32_t)flick_json_node_len(doc, node);
        flick_array_t *arr = flick_array_new(n, n, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST);
        for (uint32_t i = 0u; i < n; ++i) {
            void *el = NULL; flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = flick_codec_dec_schema_impl(s->a, doc, flick_json_array_elem(doc, node, i), false, ip, &el, pout, mout);
            flick_rc_release(&ip->header);
            if (!ok) { flick_rc_release(&arr->header); return false; }
            flick_array_store_ptr(arr, i, (flick_header_t *)el);
        }
        *out = s->pack_fn != NULL ? s->pack_fn(arr) : (void *)arr; return true;
    }
    case FLICK_SK_CHUNK: {
        if (s->pack_fn == NULL) return flick_schema_set_err(pout, mout, path, "missing chunk pack");
        flick_schema_t tmp = *s; tmp.kind = FLICK_SK_LIST; tmp.pack_fn = NULL;
        void *lst = NULL;
        if (!flick_codec_dec_schema_impl(&tmp, doc, node, false, path, &lst, pout, mout)) return false;
        *out = s->pack_fn(lst); return true;
    }
    case FLICK_SK_OPTION: {
        if (k == FLICK_JK_NULL) { *out = flick_schema_alloc_adt_ptrs(0u, NULL, 0u); return true; }
        void *inner = NULL;
        if (!flick_codec_dec_schema_impl(s->a, doc, node, false, path, &inner, pout, mout)) return false;
        *out = flick_schema_alloc_adt_ptrs(1u, &inner, 1u); return true;
    }
    case FLICK_SK_RESULT: {
        if (k != FLICK_JK_OBJECT) {
            return flick_codec_fail_exp_got("expected an object with `ok` or `err`", doc, node, path, pout, mout);
        }
        int32_t ok_n = flick_json_obj_find_ascii(doc, node, "ok", 2u);
        int32_t err_n = flick_json_obj_find_ascii(doc, node, "err", 3u);
        if ((ok_n >= 0) == (err_n >= 0)) {
            return flick_schema_set_err(pout, mout, path, "expected an object with `ok` or `err`");
        }
        bool is_ok = ok_n >= 0; void *inner = NULL;
        flick_utf16_t *sub = flick_schema_path_ascii(path, is_ok ? "ok" : "err");
        bool ok = flick_codec_dec_schema_impl(is_ok ? s->b : s->a, doc, is_ok ? ok_n : err_n, false, sub, &inner, pout, mout);
        flick_rc_release(&sub->header);
        if (!ok) return false;
        *out = flick_schema_alloc_adt_ptrs(is_ok ? 1u : 0u, &inner, 1u); return true;
    }
    case FLICK_SK_RECORD: {
        if (k != FLICK_JK_OBJECT) return flick_codec_fail_exp_got("expected an object", doc, node, path, pout, mout);
        flick_dict_t *d = flick_dict_ro_new(s->count > 0u ? s->count : 1u);
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            int32_t vn = flick_codec_obj_find_utf16(doc, node, f->label);
            flick_utf16_t *fp = flick_schema_path_field(path, f->label);
            if (vn < 0) {
                flick_schema_set_err(pout, mout, fp, "a missing key");
                flick_rc_release(&fp->header); flick_rc_release((flick_header_t *)d); return false;
            }
            void *fv = NULL;
            bool ok = flick_codec_dec_schema_impl(f->schema, doc, vn, false, fp, &fv, pout, mout);
            flick_rc_release(&fp->header);
            if (!ok) { flick_rc_release((flick_header_t *)d); return false; }
            flick_dict_ro_set(d, f->label, (flick_header_t *)fv);
            if (fv != NULL) flick_rc_release((flick_header_t *)fv);
        }
        if (!ign) {
            uint32_t on = (uint32_t)flick_json_node_len(doc, node);
            for (uint32_t i = 0u; i < on; ++i) {
                flick_utf16_t *ks = flick_json_node_utf16(doc, flick_json_obj_key(doc, node, i));
                bool found = false;
                for (uint32_t j = 0u; j < s->count; ++j) {
                    if (flick_utf16_eq(ks, ((flick_schema_field_t *)s->items[j])->label)) { found = true; break; }
                }
                if (!found) {
                    flick_utf16_t *kp = flick_schema_path_field(path, ks);
                    flick_schema_set_err(pout, mout, kp, "an unknown key");
                    flick_rc_release(&kp->header); flick_rc_release(&ks->header);
                    flick_rc_release((flick_header_t *)d); return false;
                }
                flick_rc_release(&ks->header);
            }
        }
        *out = d; return true;
    }
    case FLICK_SK_TUPLE: {
        if (k != FLICK_JK_ARRAY) return flick_codec_fail_exp_got("expected an array", doc, node, path, pout, mout);
        if ((uint32_t)flick_json_node_len(doc, node) != s->count) {
            return flick_schema_set_err(pout, mout, path, "wrong tuple length");
        }
        void **vals = (void **)cd_alloc((size_t)(s->count > 0u ? s->count : 1u) * sizeof(void *));
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = flick_codec_dec_schema_impl((flick_schema_t *)s->items[i], doc, flick_json_array_elem(doc, node, i), false, ip, &vals[i], pout, mout);
            flick_rc_release(&ip->header);
            if (!ok) {
                for (uint32_t j = 0u; j < i; ++j) if (vals[j] != NULL) flick_rc_release((flick_header_t *)vals[j]);
                cd_free(vals); return false;
            }
        }
        *out = flick_schema_alloc_adt_ptrs(0u, vals, s->count);
        cd_free(vals); return true;
    }
    case FLICK_SK_ADT: {
        if (k != FLICK_JK_OBJECT) return flick_codec_fail_exp_got("expected an object", doc, node, path, pout, mout);
        int32_t tn = flick_json_obj_find_ascii(doc, node, "_tag", 4u);
        flick_utf16_t *tp = flick_schema_path_ascii(path, "_tag");
        if (tn < 0) { flick_schema_set_err(pout, mout, tp, "a missing key"); flick_rc_release(&tp->header); return false; }
        if (flick_json_node_kind(doc, tn) != FLICK_JK_STRING) {
            flick_codec_fail_exp_got("expected a string", doc, tn, tp, pout, mout); flick_rc_release(&tp->header); return false;
        }
        flick_utf16_t *tstr = flick_json_node_utf16(doc, tn);
        flick_schema_case_t *hit = NULL;
        for (uint32_t ci = 0u; ci < s->count; ++ci) {
            flick_schema_case_t *c = (flick_schema_case_t *)s->items[ci];
            if (flick_utf16_eq(tstr, c->name)) { hit = c; break; }
        }
        flick_rc_release(&tstr->header);
        if (hit == NULL) {
            uint16_t stk[256]; flick_json_buf_t b; flick_jbuf_init(&b, stk, 256u);
            push_lit(&b, "expected one of ");
            for (uint32_t ci = 0u; ci < s->count; ++ci) {
                if (ci > 0u) push_lit(&b, ", ");
                flick_jbuf_push_utf16_raw(&b, ((flick_schema_case_t *)s->items[ci])->name);
            }
            if (pout != NULL) *pout = tp; else flick_rc_release(&tp->header);
            if (mout != NULL) *mout = flick_jbuf_finish_utf16(&b); else flick_jbuf_dispose(&b);
            return false;
        }
        flick_rc_release(&tp->header);
        void *args[32];
        for (uint32_t i = 0u; i < hit->arity; ++i) {
            char key[16]; flick_schema_fmt_arg_key(key, i);
            uint32_t klen = 0u; while (key[klen] != '\0') ++klen;
            int32_t vn = flick_json_obj_find_ascii(doc, node, key, klen);
            flick_utf16_t *kp = flick_schema_path_ascii(path, key);
            if (vn < 0) {
                flick_schema_set_err(pout, mout, kp, "a missing key"); flick_rc_release(&kp->header);
                for (uint32_t j = 0u; j < i; ++j) if (args[j] != NULL) flick_rc_release((flick_header_t *)args[j]);
                return false;
            }
            bool ok = flick_codec_dec_schema_impl(hit->fields[i], doc, vn, false, kp, &args[i], pout, mout);
            flick_rc_release(&kp->header);
            if (!ok) {
                for (uint32_t j = 0u; j < i; ++j) if (args[j] != NULL) flick_rc_release((flick_header_t *)args[j]);
                return false;
            }
        }
        if (hit->build_fn != NULL) *out = hit->build_fn(args);
        else if (hit->is_enum) *out = flick_schema_box_i32((int32_t)hit->tag);
        else *out = flick_schema_alloc_adt_ptrs(hit->tag, args, hit->arity);
        return true;
    }
    case FLICK_SK_UNBOXED: {
        void *inner = NULL;
        if (!flick_codec_dec_schema_impl(s->a, doc, node, ign, path, &inner, pout, mout)) return false;
        *out = flick_schema_alloc_adt_ptrs(0u, &inner, 1u);
        return true;
    }
    case FLICK_SK_REFINED: {
        void *base = NULL;
        if (!flick_codec_dec_schema_impl(s->a, doc, node, ign, path, &base, pout, mout)) return false;
        if (s->fn_cl == NULL) { *out = base; return true; }
        cd_adt1_t *res = (cd_adt1_t *)flick_schema_call1(s->fn_cl, base);
        if (res != NULL && res->tag != 0) {
            *out = res->f0 != NULL ? (void *)flick_rc_retain((flick_header_t *)res->f0) : flick_schema_box_i32(0);
            flick_rc_release(&res->h); return true;
        }
        flick_schema_extract_first_issue(res, path, "refinement failed", pout, mout);
        if (res != NULL) flick_rc_release(&res->h);
        return false;
    }
    case FLICK_SK_CODEC: return flick_codec_dec_codec_impl((flick_codec_t *)s->extra_ptr, doc, node, ign, path, out, pout, mout);
    default: return flick_schema_set_err(pout, mout, path, "unsupported schema decode");
    }
}
