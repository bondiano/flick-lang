/*
 * Runtime `Codec` & `Codec.Derive` constructors plus codec combinator JSON decoder
 * (`schema_codec_ctor.c`). Freestanding-safe on native & wasm32.
 */
#include "flick_native_dict.h"
#include "flick_native_schema.h"

typedef struct cc_adt1 { flick_header_t h; int32_t tag; void *f0; } cc_adt1_t;

static void drop_dsl_field(flick_header_t *hdr) {
    flick_dsl_field_t *f = (flick_dsl_field_t *)hdr;
    if (f->label != NULL) flick_rc_release(&f->label->header);
    if (f->wire != NULL) flick_rc_release(&f->wire->header);
    if (f->codec != NULL) flick_rc_release(&f->codec->header);
    if (f->on_missing_cl != NULL) flick_rc_release((flick_header_t *)f->on_missing_cl);
    if (f->next != NULL) flick_rc_release(&f->next->header);
}

static void drop_codec(flick_header_t *hdr) {
    flick_codec_t *c = (flick_codec_t *)hdr;
    if (c->schema != NULL) flick_rc_release(&c->schema->header);
    if (c->inner != NULL) flick_rc_release(&c->inner->header);
    if (c->dec_cl != NULL) flick_rc_release((flick_header_t *)c->dec_cl);
    if (c->enc_cl != NULL) flick_rc_release((flick_header_t *)c->enc_cl);
    if (c->msg != NULL) flick_rc_release(&c->msg->header);
    if (c->fields != NULL) flick_rc_release(&c->fields->header);
}

static flick_codec_t *alloc_codec(int32_t kind) {
    flick_codec_t *c = (flick_codec_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_codec_t), FLICK_TAG_FOREIGN, drop_codec
    );
    c->kind = kind; c->enc_fn = NULL; c->dec_fn = NULL;
    c->schema = NULL; c->inner = NULL; c->dec_cl = NULL; c->enc_cl = NULL;
    c->msg = NULL; c->fields = NULL; c->flags = 0u;
    return c;
}

flick_codec_t *flick_codec_of_schema_json(flick_schema_t *s, void *fast_codec) {
    flick_codec_t *c = alloc_codec(FLICK_CK_SCHEMA_JSON);
    c->schema = s;
    if (fast_codec != NULL) {
        flick_codec_t *fc = (flick_codec_t *)fast_codec;
        c->enc_fn = fc->enc_fn; c->dec_fn = fc->dec_fn;
    }
    return c;
}

flick_codec_t *flick_codec_of_schema_fln(flick_schema_t *s) {
    flick_codec_t *c = alloc_codec(FLICK_CK_SCHEMA_FLN); c->schema = s; return c;
}

flick_codec_t *flick_codec_json_raw(void) { return alloc_codec(FLICK_CK_JSON_RAW); }

flick_codec_t *flick_codec_prim_json(uint32_t sk) {
    return flick_codec_of_schema_json(flick_schema_prim(sk), NULL);
}

flick_codec_t *flick_codec_list(flick_codec_t *elem) {
    flick_codec_t *c = alloc_codec(FLICK_CK_LIST); c->inner = elem; return c;
}

flick_codec_t *flick_codec_bool(void) { return alloc_codec(FLICK_CK_BOOL); }

flick_codec_t *flick_codec_tagged_option(flick_codec_t *inner) {
    flick_codec_t *c = alloc_codec(FLICK_CK_TAGGED_OPTION); c->inner = inner; return c;
}

flick_codec_t *flick_codec_option_null(flick_codec_t *inner, int32_t nullish) {
    flick_codec_t *c = alloc_codec(nullish ? FLICK_CK_OPTION_NULLISH : FLICK_CK_OPTION_NULL);
    c->inner = inner; return c;
}

flick_codec_t *flick_codec_ignore_extra(flick_codec_t *inner) {
    flick_codec_t *c = alloc_codec(FLICK_CK_IGNORE_EXTRA); c->inner = inner; return c;
}

flick_codec_t *flick_codec_transform(
    void *dec_cl, void *enc_cl, flick_codec_t *base, int32_t is_result
) {
    flick_codec_t *c = alloc_codec(is_result ? FLICK_CK_TRANSFORM_RESULT : FLICK_CK_TRANSFORM);
    c->dec_cl = dec_cl; c->enc_cl = enc_cl; c->inner = base; return c;
}

flick_codec_t *flick_codec_check(void *pred_cl, flick_utf16_t *msg, flick_codec_t *base) {
    flick_codec_t *c = alloc_codec(FLICK_CK_CHECK);
    c->dec_cl = pred_cl; c->msg = msg; c->inner = base; return c;
}

flick_dsl_field_t *flick_codec_dsl_field(
    flick_utf16_t *wire, flick_codec_t *codec, int32_t optional
) {
    flick_dsl_field_t *f = (flick_dsl_field_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_dsl_field_t), FLICK_TAG_FOREIGN, drop_dsl_field
    );
    f->label = NULL; f->wire = wire; f->codec = codec;
    f->on_missing_cl = NULL; f->optional = optional; f->next = NULL; return f;
}

flick_dsl_field_t *flick_codec_dsl_on_missing(void *thunk_cl, flick_dsl_field_t *fd) {
    flick_dsl_field_t *f = (flick_dsl_field_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_dsl_field_t), FLICK_TAG_FOREIGN, drop_dsl_field
    );
    f->label = fd->label != NULL ? (flick_utf16_t *)flick_rc_retain(&fd->label->header) : NULL;
    f->wire = fd->wire != NULL ? (flick_utf16_t *)flick_rc_retain(&fd->wire->header) : NULL;
    f->codec = fd->codec != NULL ? (flick_codec_t *)flick_rc_retain(&fd->codec->header) : NULL;
    f->on_missing_cl = thunk_cl; f->optional = fd->optional; f->next = NULL;
    flick_rc_release(&fd->header); return f;
}

flick_dsl_field_t *flick_codec_fields_empty(void) { return NULL; }

flick_dsl_field_t *flick_codec_fields_push(
    flick_utf16_t *label, flick_dsl_field_t *fd, flick_dsl_field_t *rest
) {
    flick_dsl_field_t *f = (flick_dsl_field_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_dsl_field_t), FLICK_TAG_FOREIGN, drop_dsl_field
    );
    f->label = label;
    f->wire = fd->wire != NULL ? (flick_utf16_t *)flick_rc_retain(&fd->wire->header) : NULL;
    f->codec = fd->codec != NULL ? (flick_codec_t *)flick_rc_retain(&fd->codec->header) : NULL;
    f->on_missing_cl = fd->on_missing_cl != NULL
        ? (void *)flick_rc_retain((flick_header_t *)fd->on_missing_cl) : NULL;
    f->optional = fd->optional; f->next = rest;
    flick_rc_release(&fd->header); return f;
}

flick_codec_t *flick_codec_record(
    flick_utf16_t *name, flick_schema_t *schema, flick_dsl_field_t *fields
) {
    flick_codec_t *c = alloc_codec(FLICK_CK_RECORD);
    c->msg = name; c->schema = schema; c->fields = fields; return c;
}

/* ---------------- Codec combinator JSON decode ---------------- */

bool flick_codec_dec_codec_impl(
    flick_codec_t *c, flick_json_doc_t *doc, int32_t node, bool ign,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
) {
    if (c == NULL) return flick_schema_set_err(pout, mout, path, "null codec");
    switch (c->kind) {
    case FLICK_CK_SCHEMA_JSON:
        return flick_codec_dec_schema_impl(c->schema, doc, node, ign, path, out, pout, mout);
    case FLICK_CK_JSON_RAW:
        if (!flick_json_validate_doc(doc, pout, mout)) return false;
        *out = (void *)flick_rc_retain(&doc->header); return true;
    case FLICK_CK_BOOL:
        if (flick_json_node_kind(doc, node) != FLICK_JK_BOOL) {
            return flick_codec_fail_exp_got("expected a Bool", doc, node, path, pout, mout);
        }
        *out = flick_schema_box_i32(flick_json_node_bool(doc, node) ? 1 : 0); return true;
    case FLICK_CK_LIST: {
        if (flick_json_node_kind(doc, node) != FLICK_JK_ARRAY) {
            return flick_codec_fail_exp_got("expected an array", doc, node, path, pout, mout);
        }
        uint32_t n = (uint32_t)flick_json_node_len(doc, node);
        flick_array_t *arr = flick_array_new(n, n, (uint32_t)sizeof(void *), FLICK_ELEM_PTR, FLICK_TAG_LIST);
        for (uint32_t i = 0u; i < n; ++i) {
            void *el = NULL; flick_utf16_t *ip = flick_schema_path_idx(path, i);
            bool ok = flick_codec_dec_codec_impl(c->inner, doc, flick_json_array_elem(doc, node, i), false, ip, &el, pout, mout);
            flick_rc_release(&ip->header);
            if (!ok) { flick_rc_release(&arr->header); return false; }
            flick_array_store_ptr(arr, i, (flick_header_t *)el);
        }
        *out = arr; return true;
    }
    case FLICK_CK_TAGGED_OPTION: {
        if (flick_json_node_kind(doc, node) != FLICK_JK_OBJECT) {
            return flick_codec_fail_exp_got("expected an object", doc, node, path, pout, mout);
        }
        int32_t tn = flick_json_obj_find_ascii(doc, node, "_tag", 4u);
        if (tn >= 0 && flick_json_key_eq_ascii(doc, tn, "None", 4u)) {
            *out = flick_schema_alloc_adt_ptrs(0u, NULL, 0u); return true;
        }
        if (tn >= 0 && flick_json_key_eq_ascii(doc, tn, "Some", 4u)) {
            int32_t vn = flick_json_obj_find_ascii(doc, node, "value", 5u);
            if (vn < 0) return flick_schema_set_err(pout, mout, path, "a missing key");
            void *inner = NULL;
            if (!flick_codec_dec_codec_impl(c->inner, doc, vn, false, path, &inner, pout, mout)) return false;
            *out = flick_schema_alloc_adt_ptrs(1u, &inner, 1u); return true;
        }
        return flick_schema_set_err(pout, mout, path, "expected tagged Option");
    }
    case FLICK_CK_OPTION_NULL: case FLICK_CK_OPTION_NULLISH: {
        if (flick_json_node_kind(doc, node) == FLICK_JK_NULL) {
            *out = flick_schema_alloc_adt_ptrs(0u, NULL, 0u); return true;
        }
        void *inner = NULL;
        if (!flick_codec_dec_codec_impl(c->inner, doc, node, false, path, &inner, pout, mout)) return false;
        *out = flick_schema_alloc_adt_ptrs(1u, &inner, 1u); return true;
    }
    case FLICK_CK_IGNORE_EXTRA:
        return flick_codec_dec_codec_impl(c->inner, doc, node, true, path, out, pout, mout);
    case FLICK_CK_TRANSFORM: {
        void *mid = NULL;
        if (!flick_codec_dec_codec_impl(c->inner, doc, node, ign, path, &mid, pout, mout)) return false;
        *out = flick_schema_call1(c->dec_cl, mid); return true;
    }
    case FLICK_CK_TRANSFORM_RESULT: {
        void *mid = NULL;
        if (!flick_codec_dec_codec_impl(c->inner, doc, node, ign, path, &mid, pout, mout)) return false;
        cc_adt1_t *res = (cc_adt1_t *)flick_schema_call1(c->dec_cl, mid);
        if (res != NULL && res->tag != 0) {
            *out = res->f0 != NULL ? (void *)flick_rc_retain((flick_header_t *)res->f0) : flick_schema_box_i32(0);
            flick_rc_release(&res->h); return true;
        }
        flick_schema_extract_first_issue(res, path, "transform failed", pout, mout);
        if (res != NULL) flick_rc_release(&res->h);
        return false;
    }
    case FLICK_CK_CHECK: {
        void *v = NULL;
        if (!flick_codec_dec_codec_impl(c->inner, doc, node, ign, path, &v, pout, mout)) return false;
        if (v != NULL) (void)flick_rc_retain((flick_header_t *)v);
        void *pb = flick_schema_call1(c->dec_cl, v);
        bool ok = pb != NULL && (flick_schema_read_i32(pb) & 1) != 0;
        if (pb != NULL) flick_rc_release((flick_header_t *)pb);
        if (!ok) {
            if (v != NULL) flick_rc_release((flick_header_t *)v);
            if (pout != NULL) *pout = (path != NULL && path->len > 0u)
                ? (flick_utf16_t *)flick_rc_retain(&((flick_utf16_t *)path)->header)
                : flick_utf16_from_ascii("(root)", 6u);
            if (mout != NULL) *mout = c->msg != NULL
                ? (flick_utf16_t *)flick_rc_retain(&c->msg->header) : flick_utf16_from_ascii("check failed", 12u);
            return false;
        }
        *out = v; return true;
    }
    case FLICK_CK_RECORD: {
        if (flick_json_node_kind(doc, node) != FLICK_JK_OBJECT) {
            return flick_codec_fail_exp_got("expected an object", doc, node, path, pout, mout);
        }
        flick_dict_t *d = flick_dict_ro_new(4u);
        for (flick_dsl_field_t *f = c->fields; f != NULL; f = f->next) {
            int32_t vn = flick_codec_obj_find_utf16(doc, node, f->wire);
            flick_utf16_t *fp = flick_schema_path_field(path, f->wire);
            void *fv = NULL;
            if (vn < 0) {
                if (f->on_missing_cl != NULL) fv = flick_schema_call1(f->on_missing_cl, flick_schema_box_i32(0));
                else if (f->optional || (f->codec != NULL && f->codec->kind == FLICK_CK_OPTION_NULLISH)) {
                    fv = flick_schema_alloc_adt_ptrs(0u, NULL, 0u);
                } else {
                    flick_schema_set_err(pout, mout, fp, "a missing key");
                    flick_rc_release(&fp->header); flick_rc_release((flick_header_t *)d); return false;
                }
            } else {
                if (!flick_codec_dec_codec_impl(f->codec, doc, vn, false, fp, &fv, pout, mout)) {
                    flick_rc_release(&fp->header); flick_rc_release((flick_header_t *)d); return false;
                }
                if (f->optional) { void *w = fv; fv = flick_schema_alloc_adt_ptrs(1u, &w, 1u); }
            }
            flick_rc_release(&fp->header);
            flick_dict_ro_set(d, f->label, (flick_header_t *)fv);
            if (fv != NULL) flick_rc_release((flick_header_t *)fv);
        }
        *out = d; return true;
    }
    default: return flick_schema_set_err(pout, mout, path, "unsupported codec decode");
    }
}

bool flick_codec_rt_decode_json(
    flick_codec_t *c, flick_json_doc_t *doc, int32_t node, void **out_boxed,
    flick_utf16_t **path_out, flick_utf16_t **msg_out
) {
    return flick_codec_dec_codec_impl(c, doc, node, false, NULL, out_boxed, path_out, msg_out);
}
