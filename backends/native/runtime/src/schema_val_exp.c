/*
 * `Schema.validate` and `Codec.json_schema` Draft 2020-12 exporter
 * (`schema_val_exp.c`). Freestanding-safe on native & wasm32.
 */
#include "flick_native_bigint.h"
#include "flick_native_dict.h"
#include "flick_native_schema.h"

typedef struct sv_adt1 { flick_header_t h; int32_t tag; void *f0; } sv_adt1_t;

bool flick_schema_validate(
    flick_schema_t *s, void *val, flick_utf16_t **path_out, flick_utf16_t **msg_out
) {
    s = flick_schema_resolve(s);
    if (s == NULL || s->kind == FLICK_SK_UNKNOWN || s->kind == FLICK_SK_OPAQUE) return true;
    if (s->kind == FLICK_SK_NEVER) return flick_schema_set_err(path_out, msg_out, NULL, "expected nothing");
    if (val == NULL) return flick_schema_set_err(path_out, msg_out, NULL, "expected a value");
    const flick_header_t *h = (const flick_header_t *)val;
    switch (s->kind) {
    case FLICK_SK_UNIT: case FLICK_SK_BOOL: case FLICK_SK_INT:
    case FLICK_SK_INT8: case FLICK_SK_INT16: case FLICK_SK_INT64:
    case FLICK_SK_UINT8: case FLICK_SK_UINT16: case FLICK_SK_UINT32:
    case FLICK_SK_UINT64: case FLICK_SK_NUMBER: case FLICK_SK_FLOAT32:
        return h->tag == FLICK_TAG_BOX || flick_schema_set_err(path_out, msg_out, NULL, "expected a scalar value");
    case FLICK_SK_STRING:
        return h->tag == FLICK_TAG_UTF16 || flick_schema_set_err(path_out, msg_out, NULL, "expected a string");
    case FLICK_SK_BIGINT:
        return h->tag == FLICK_TAG_BIGINT || flick_schema_set_err(path_out, msg_out, NULL, "expected a BigInt");
    case FLICK_SK_LIST: {
        if (h->tag != FLICK_TAG_LIST) return flick_schema_set_err(path_out, msg_out, NULL, "expected a list");
        const flick_array_t *a = (const flick_array_t *)val;
        uint32_t n = flick_array_len(a);
        for (uint32_t i = 0u; i < n; ++i) {
            void *el = flick_array_load_ptr_retained(a, i);
            bool ok = flick_schema_validate(s->a, el, path_out, msg_out);
            if (el != NULL) flick_rc_release((flick_header_t *)el);
            if (!ok) return false;
        }
        return true;
    }
    case FLICK_SK_OPTION: {
        if (h->tag != FLICK_TAG_ADT) return flick_schema_set_err(path_out, msg_out, NULL, "expected Option");
        const sv_adt1_t *a = (const sv_adt1_t *)val;
        return a->tag == 0 || flick_schema_validate(s->a, a->f0, path_out, msg_out);
    }
    case FLICK_SK_RESULT: {
        if (h->tag != FLICK_TAG_ADT) return flick_schema_set_err(path_out, msg_out, NULL, "expected Result");
        const sv_adt1_t *a = (const sv_adt1_t *)val;
        return flick_schema_validate(a->tag == 0 ? s->a : s->b, a->f0, path_out, msg_out);
    }
    case FLICK_SK_RECORD: {
        if (h->tag != FLICK_TAG_DICT) return flick_schema_set_err(path_out, msg_out, NULL, "expected a record");
        if (flick_dict_ro_len((const flick_dict_t *)val) != s->count) {
            return flick_schema_set_err(path_out, msg_out, NULL, "record fields mismatch");
        }
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            void *fv = flick_rec_get_utf16(h, f->label);
            if (fv == NULL) return flick_schema_set_err(path_out, msg_out, f->label, "a missing key");
            bool ok = flick_schema_validate(f->schema, fv, path_out, msg_out);
            flick_rc_release((flick_header_t *)fv);
            if (!ok) return false;
        }
        return true;
    }
    case FLICK_SK_TUPLE:
        return h->tag == FLICK_TAG_ADT || flick_schema_set_err(path_out, msg_out, NULL, "expected a tuple");
    case FLICK_SK_ADT:
        return (h->tag == FLICK_TAG_ADT || h->tag == FLICK_TAG_BOX)
            || flick_schema_set_err(path_out, msg_out, NULL, "expected a variant");
    case FLICK_SK_UNBOXED: {
        void *inner = (h->tag == FLICK_TAG_ADT) ? ((const sv_adt1_t *)val)->f0 : val;
        return flick_schema_validate(s->a, inner, path_out, msg_out);
    }
    case FLICK_SK_REFINED: {
        if (!flick_schema_validate(s->a, val, path_out, msg_out)) return false;
        if (s->fn_cl != NULL) {
            (void)flick_rc_retain((flick_header_t *)val);
            sv_adt1_t *res = (sv_adt1_t *)flick_schema_call1(s->fn_cl, val);
            bool ok = res != NULL && res->tag != 0;
            if (!ok) flick_schema_extract_first_issue(res, NULL, "refinement failed", path_out, msg_out);
            if (res != NULL) flick_rc_release(&res->h);
            return ok;
        }
        return true;
    }
    default:
        return true;
    }
}

static void push_str(flick_json_buf_t *b, const char *s) {
    uint32_t n = 0u; while (s[n] != '\0') ++n;
    flick_jbuf_push_ascii(b, s, n);
}

static bool write_schema_json(flick_schema_t *s, flick_json_buf_t *b, const char **refuse) {
    s = flick_schema_resolve(s);
    if (s == NULL) { *refuse = "unknown schema"; return false; }
    switch (s->kind) {
    case FLICK_SK_UNIT: push_str(b, "\"type\": \"null\""); return true;
    case FLICK_SK_BOOL: push_str(b, "\"type\": \"boolean\""); return true;
    case FLICK_SK_STRING: push_str(b, "\"type\": \"string\""); return true;
    case FLICK_SK_NUMBER:
    case FLICK_SK_FLOAT32: push_str(b, "\"type\": \"number\""); return true;
    case FLICK_SK_INT:
        push_str(b, "\"type\": \"integer\", \"minimum\": -2147483648, \"maximum\": 2147483647"); return true;
    case FLICK_SK_INT8:
        push_str(b, "\"type\": \"integer\", \"minimum\": -128, \"maximum\": 127"); return true;
    case FLICK_SK_INT16:
        push_str(b, "\"type\": \"integer\", \"minimum\": -32768, \"maximum\": 32767"); return true;
    case FLICK_SK_UINT8:
        push_str(b, "\"type\": \"integer\", \"minimum\": 0, \"maximum\": 255"); return true;
    case FLICK_SK_UINT16:
        push_str(b, "\"type\": \"integer\", \"minimum\": 0, \"maximum\": 65535"); return true;
    case FLICK_SK_UINT32:
        push_str(b, "\"type\": \"integer\", \"minimum\": 0, \"maximum\": 4294967295"); return true;
    case FLICK_SK_INT64: case FLICK_SK_UINT64: case FLICK_SK_BIGINT:
        push_str(b, "\"type\": \"string\", \"pattern\": \"^-?[0-9]+$\""); return true;
    case FLICK_SK_UNKNOWN:
        *refuse = "an Unknown value accepts anything, which strict export does not write"; return false;
    case FLICK_SK_LIST: case FLICK_SK_CHUNK:
        push_str(b, "\"type\": \"array\", \"items\": { ");
        if (!write_schema_json(s->a, b, refuse)) return false;
        push_str(b, " }"); return true;
    case FLICK_SK_UNBOXED:
    case FLICK_SK_REFINED:
        return write_schema_json(s->a, b, refuse);
    case FLICK_SK_OPTION:
        push_str(b, "\"anyOf\": [{ ");
        if (!write_schema_json(s->a, b, refuse)) return false;
        push_str(b, " }, { \"type\": \"null\" }]"); return true;
    case FLICK_SK_RECORD:
        push_str(b, "\"type\": \"object\", \"properties\": {");
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            if (i > 0u) push_str(b, ", ");
            flick_jbuf_push_json_str(b, f->label);
            push_str(b, ": { ");
            if (!write_schema_json(f->schema, b, refuse)) return false;
            push_str(b, " }");
        }
        push_str(b, "}, \"required\": [");
        for (uint32_t i = 0u; i < s->count; ++i) {
            flick_schema_field_t *f = (flick_schema_field_t *)s->items[i];
            if (i > 0u) push_str(b, ", ");
            flick_jbuf_push_json_str(b, f->label);
        }
        push_str(b, "], \"additionalProperties\": false");
        return true;
    default:
        push_str(b, "\"type\": \"object\""); return true;
    }
}

flick_utf16_t *flick_codec_json_schema_export(
    const flick_utf16_t *root_name, flick_codec_t *codec, int32_t *is_err_out
) {
    uint16_t stack[512]; flick_json_buf_t b; flick_jbuf_init(&b, stack, 512u);
    const char *refuse = NULL;
    if (codec == NULL || codec->kind == FLICK_CK_JSON_RAW) {
        refuse = "JSON value has no JSON form";
    } else if (codec->kind == FLICK_CK_SCHEMA_JSON && codec->schema != NULL) {
        push_str(&b, "{\n  \"$schema\": \"https://json-schema.org/draft/2020-12/schema\",\n  ");
        if (!write_schema_json(codec->schema, &b, &refuse)) {
            flick_jbuf_dispose(&b);
            flick_jbuf_init(&b, stack, 512u);
        } else {
            push_str(&b, "\n}");
            *is_err_out = 0;
            return flick_jbuf_finish_utf16(&b);
        }
    } else if (codec->kind == FLICK_CK_BOOL) {
        push_str(&b, "{\n  \"$schema\": \"https://json-schema.org/draft/2020-12/schema\",\n  \"type\": \"boolean\"\n}");
        *is_err_out = 0;
        return flick_jbuf_finish_utf16(&b);
    } else {
        refuse = "this codec has no JSON Schema form";
    }
    *is_err_out = 1;
    if (root_name != NULL) flick_jbuf_push_utf16_raw(&b, root_name);
    push_str(&b, " -> JSON Schema: ");
    push_str(&b, refuse != NULL ? refuse : "cannot export");
    return flick_jbuf_finish_utf16(&b);
}
