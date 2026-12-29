/*
 * Runtime Schema, Codec, JsonPointer, JsonPatch, and Arbitrary descriptors
 * and C99 APIs for `flick/native`.
 */
#ifndef FLICK_NATIVE_SCHEMA_H
#define FLICK_NATIVE_SCHEMA_H

#include "flick_native.h"
#include "flick_native_json.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef enum flick_schema_kind {
    FLICK_SK_UNIT = 0,
    FLICK_SK_BOOL = 1,
    FLICK_SK_INT = 2,
    FLICK_SK_INT8 = 3,
    FLICK_SK_INT16 = 4,
    FLICK_SK_INT64 = 5,
    FLICK_SK_UINT8 = 6,
    FLICK_SK_UINT16 = 7,
    FLICK_SK_UINT32 = 8,
    FLICK_SK_UINT64 = 9,
    FLICK_SK_NUMBER = 10,
    FLICK_SK_FLOAT32 = 11,
    FLICK_SK_STRING = 12,
    FLICK_SK_BIGINT = 13,
    FLICK_SK_NEVER = 14,
    FLICK_SK_UNKNOWN = 15,
    FLICK_SK_LIST = 16,
    FLICK_SK_OPTION = 17,
    FLICK_SK_RESULT = 18,
    FLICK_SK_REDACTED = 19,
    FLICK_SK_RECORD = 20,
    FLICK_SK_TUPLE = 21,
    FLICK_SK_ADT = 22,
    FLICK_SK_LAZY = 23,
    FLICK_SK_UNBOXED = 24,
    FLICK_SK_LITERALS = 25,
    FLICK_SK_ENUM_TAGS = 26,
    FLICK_SK_REFINED = 27,
    FLICK_SK_OPAQUE = 28,
    FLICK_SK_WITH_GEN = 29,
    FLICK_SK_CODEC = 30,
    FLICK_SK_CHUNK = 31
} flick_schema_kind_t;

typedef struct flick_schema flick_schema_t;
typedef struct flick_codec flick_codec_t;

typedef void *(*flick_ctor_build_fn)(void *const *boxed_args);
typedef bool (*flick_ctor_extract_fn)(void *adt_val, void **out_boxed_args);
typedef void *(*flick_schema_pack_fn)(void *ptr_val);

typedef struct flick_schema_field {
    flick_header_t header;
    flick_utf16_t *label;
    flick_schema_t *schema;
} flick_schema_field_t;

typedef struct flick_schema_case {
    flick_header_t header;
    flick_utf16_t *name;
    uint32_t tag;
    uint8_t is_enum;
    uint32_t arity;
    flick_schema_t **fields;
    flick_ctor_build_fn build_fn;
    flick_ctor_extract_fn extract_fn;
} flick_schema_case_t;

struct flick_schema {
    flick_header_t header;
    uint32_t kind;
    uint32_t flags;
    flick_utf16_t *name;
    flick_utf16_t *known;
    flick_schema_t *a;
    flick_schema_t *b;
    void *fn_cl;
    void *extra_ptr;
    flick_schema_pack_fn pack_fn;
    flick_schema_pack_fn unpack_fn;
    uint32_t count;
    void **items;
};

typedef enum flick_codec_kind {
    FLICK_CK_STATIC_JSON = 0,
    FLICK_CK_SCHEMA_JSON = 1,
    FLICK_CK_SCHEMA_FLN = 2,
    FLICK_CK_JSON_RAW = 3,
    FLICK_CK_LIST = 4,
    FLICK_CK_BOOL = 5,
    FLICK_CK_TAGGED_OPTION = 6,
    FLICK_CK_OPTION_NULL = 7,
    FLICK_CK_OPTION_NULLISH = 8,
    FLICK_CK_TRANSFORM = 9,
    FLICK_CK_TRANSFORM_RESULT = 10,
    FLICK_CK_CHECK = 11,
    FLICK_CK_RECORD = 12,
    FLICK_CK_IGNORE_EXTRA = 13,
    FLICK_CK_NUMBER_LOSSLESS = 14
} flick_codec_kind_t;

typedef struct flick_dsl_field {
    flick_header_t header;
    flick_utf16_t *label;
    flick_utf16_t *wire;
    flick_codec_t *codec;
    void *on_missing_cl;
    int32_t optional;
    struct flick_dsl_field *next;
} flick_dsl_field_t;

/*
 * Runtime codec object. NOTE: The first 4 words match the legacy static
 * `{ %flick_header, i32 tag, ptr enc_fn, ptr dec_fn }` layout so existing
 * compiled `@__flick_jcodec_*` static globals keep working transparently
 * (their `tag == 0` identifies legacy static globals with no `self` arg).
 */
struct flick_codec {
    flick_header_t header;
    int32_t kind;
    void *enc_fn;
    void *dec_fn;
    flick_schema_t *schema;
    flick_codec_t *inner;
    void *dec_cl;
    void *enc_cl;
    flick_utf16_t *msg;
    flick_dsl_field_t *fields;
    uint32_t flags;
};

/* Native bridge table generated once per module for exact `Fln.Value` ABI. */
typedef struct flick_fln_ops {
    void *(*mk_unit)(void);
    void *(*mk_bool)(int32_t b);
    void *(*mk_int)(void *bigint_ptr, int32_t suffix_id);
    void *(*mk_bigint)(void *bigint_ptr);
    void *(*mk_float)(double d, int32_t suffix_id);
    void *(*mk_string)(void *utf16_ptr);
    void *(*mk_tuple)(void *ptr_list);
    void *(*mk_list)(void *ptr_list);
    void *(*mk_record)(void *keys_ptr_list, void *vals_ptr_list);
    void *(*mk_ctor)(void *name_utf16, void *args_ptr_list);
    int32_t (*inspect)(
        void *fln_val,
        int32_t *b_out,
        double *d_out,
        int32_t *suf_out,
        void **p0_out,
        void **p1_out
    );
} flick_fln_ops_t;

/* V8-compatible JSON parse error formatting & doc validation (in json_v8_err.c). */
flick_utf16_t *flick_json_v8_err(
    const uint16_t *u, uint32_t len, uint32_t pos, const char *problem
);
bool flick_json_validate_doc(
    flick_json_doc_t *doc, flick_utf16_t **path_out, flick_utf16_t **msg_out
);
int32_t flick_json_doc_eq(const flick_header_t *a, const flick_header_t *b);

/* JsonPointer & JsonPatch (in json_patch.c). */
flick_utf16_t *flick_json_ptr_escape(const flick_utf16_t *tok);
flick_utf16_t *flick_json_ptr_unescape(const flick_utf16_t *tok);
void *flick_json_ptr_parse_uri_fragment(const flick_utf16_t *frag);
flick_utf16_t *flick_json_ptr_format_uri_fragment(const flick_array_t *tokens);
void *flick_json_patch_get(
    flick_json_doc_t *old_doc, flick_json_doc_t *new_doc,
    uint32_t add_tag, uint32_t rem_tag, uint32_t rep_tag
);
flick_json_doc_t *flick_json_patch_apply(
    const flick_array_t *ops, flick_json_doc_t *doc,
    uint32_t add_tag, uint32_t rem_tag, uint32_t rep_tag,
    flick_utf16_t **err_out
);

/* Schema constructors, validation, and JSON Schema export (in schema_rt.c). */
flick_schema_t *flick_schema_prim(uint32_t kind);
flick_schema_t *flick_schema_unary(uint32_t kind, flick_schema_t *inner);
flick_schema_t *flick_schema_list(flick_schema_t *elem, flick_schema_pack_fn pack_fn);
flick_schema_t *flick_schema_chunk(
    flick_schema_t *elem, flick_schema_pack_fn from_list_fn, flick_schema_pack_fn to_list_fn
);
flick_schema_t *flick_schema_from_codec(flick_codec_t *codec);
flick_schema_t *flick_schema_result(flick_schema_t *err_s, flick_schema_t *ok_s);
flick_schema_field_t *flick_schema_field(flick_utf16_t *label, flick_schema_t *s);
flick_schema_t *flick_schema_record(const flick_array_t *fields);
flick_schema_t *flick_schema_tuple(const flick_array_t *items);
flick_schema_case_t *flick_schema_case(
    flick_utf16_t *name, uint32_t tag, uint8_t is_enum, const flick_array_t *items,
    flick_ctor_build_fn build_fn, flick_ctor_extract_fn extract_fn
);
flick_schema_t *flick_schema_adt(flick_utf16_t *name, const flick_array_t *cases);
flick_schema_t *flick_schema_lazy(flick_utf16_t *name, void *thunk_cl);
flick_schema_t *flick_schema_recursive(flick_utf16_t *name, void *fn_cl);
flick_schema_t *flick_schema_literals(flick_schema_t *base, void *val_fn_cl, const flick_array_t *values);
flick_schema_t *flick_schema_enum_tags(flick_schema_t *base, const flick_array_t *pairs);
flick_schema_t *flick_schema_refined(
    flick_utf16_t *name, flick_utf16_t *known, flick_schema_t *base, void *parse_cl
);
flick_schema_t *flick_schema_with_gen(void *gen_ptr, flick_schema_t *base);
flick_schema_t *flick_schema_resolve(flick_schema_t *s);
bool flick_schema_validate(
    flick_schema_t *s, void *val, flick_utf16_t **path_out, flick_utf16_t **msg_out
);
flick_utf16_t *flick_codec_json_schema_export(
    const flick_utf16_t *root_name, flick_codec_t *codec, int32_t *is_err_out
);

/* Shared schema/codec helpers exported by schema_rt.c for schema_codec_rt.c & schema_fln_rt.c. */
void *flick_schema_call1(void *cl, void *arg);
void *flick_schema_box_i32(int32_t v);
void *flick_schema_box_i64(int64_t v);
void *flick_schema_box_f32(float v);
void *flick_schema_box_f64(double v);
void *flick_schema_alloc_adt_ptrs(uint32_t tag, void *const *fields, uint32_t nf);
flick_utf16_t *flick_schema_path_field(const flick_utf16_t *base, const flick_utf16_t *seg);
flick_utf16_t *flick_schema_path_ascii(const flick_utf16_t *base, const char *seg);
flick_utf16_t *flick_schema_path_idx(const flick_utf16_t *base, uint32_t idx);
bool flick_schema_set_err(
    flick_utf16_t **pout, flick_utf16_t **mout,
    const flick_utf16_t *path, const char *msg
);
bool flick_schema_extract_first_issue(
    void *res_err_val, const flick_utf16_t *fallback_path,
    const char *fallback_msg, flick_utf16_t **pout, flick_utf16_t **mout
);
bool flick_schema_bi_to_i64(const void *bi_ptr, int64_t *out);
bool flick_schema_bi_to_u64(const void *bi_ptr, uint64_t *out);
void flick_schema_fmt_arg_key(char *dst, uint32_t idx);
int32_t flick_schema_read_i32(const void *p);
int8_t flick_schema_read_i8(const void *p);
uint8_t flick_schema_read_u8(const void *p);
int16_t flick_schema_read_i16(const void *p);
uint16_t flick_schema_read_u16(const void *p);
int64_t flick_schema_read_i64(const void *p);
float flick_schema_read_f32(const void *p);
double flick_schema_read_f64(const void *p);

/* Runtime Codec constructors & JSON drivers (in schema_codec_rt.c). */
flick_codec_t *flick_codec_of_schema_json(flick_schema_t *s, void *fast_codec);
flick_codec_t *flick_codec_of_schema_fln(flick_schema_t *s);
flick_codec_t *flick_codec_json_raw(void);
flick_codec_t *flick_codec_prim_json(uint32_t sk);
flick_codec_t *flick_codec_list(flick_codec_t *elem);
flick_codec_t *flick_codec_bool(void);
flick_codec_t *flick_codec_tagged_option(flick_codec_t *inner);
flick_codec_t *flick_codec_option_null(flick_codec_t *inner, int32_t nullish);
flick_codec_t *flick_codec_ignore_extra(flick_codec_t *inner);
flick_codec_t *flick_codec_transform(
    void *dec_cl, void *enc_cl, flick_codec_t *base, int32_t is_result
);
flick_codec_t *flick_codec_check(void *pred_cl, flick_utf16_t *msg, flick_codec_t *base);
flick_dsl_field_t *flick_codec_dsl_field(
    flick_utf16_t *wire, flick_codec_t *codec, int32_t optional
);
flick_dsl_field_t *flick_codec_dsl_on_missing(void *thunk_cl, flick_dsl_field_t *field_desc);
flick_dsl_field_t *flick_codec_fields_empty(void);
flick_dsl_field_t *flick_codec_fields_push(
    flick_utf16_t *label, flick_dsl_field_t *field_desc, flick_dsl_field_t *rest
);
flick_codec_t *flick_codec_record(
    flick_utf16_t *name, flick_schema_t *schema, flick_dsl_field_t *fields
);
bool flick_codec_rt_encode_json(
    flick_codec_t *c, void *boxed_val, flick_json_buf_t *buf,
    flick_utf16_t **path_out, flick_utf16_t **msg_out
);
bool flick_codec_rt_decode_json(
    flick_codec_t *c, flick_json_doc_t *doc, int32_t node, void **out_boxed,
    flick_utf16_t **path_out, flick_utf16_t **msg_out
);
bool flick_codec_dec_codec_impl(
    flick_codec_t *c, flick_json_doc_t *doc, int32_t node, bool ign,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
);
bool flick_codec_dec_schema_impl(
    flick_schema_t *s, flick_json_doc_t *doc, int32_t node, bool ign,
    const flick_utf16_t *path, void **out, flick_utf16_t **pout, flick_utf16_t **mout
);
bool flick_codec_fail_exp_got(
    const char *exp, const flick_json_doc_t *doc, int32_t node,
    const flick_utf16_t *path, flick_utf16_t **pout, flick_utf16_t **mout
);
int32_t flick_codec_obj_find_utf16(
    const flick_json_doc_t *doc, int32_t obj, const flick_utf16_t *key
);

/* Runtime FLN Codec drivers (in schema_fln_rt.c). */
bool flick_codec_rt_encode_fln(
    flick_codec_t *c, void *boxed_val, const flick_fln_ops_t *ops,
    void **out_fln, flick_utf16_t **path_out, flick_utf16_t **msg_out
);
bool flick_codec_rt_decode_fln(
    flick_codec_t *c, void *fln_val, const flick_fln_ops_t *ops,
    void **out_boxed, flick_utf16_t **path_out, flick_utf16_t **msg_out
);

/* Schema.arbitrary & Arbitrary.* (in schema_arb_rt.c, POSIX only). */
void *flick_schema_arbitrary(flick_schema_t *s);
void *flick_arb_from_schema(flick_schema_t *s);
void *flick_arb_constant(void *val);
void *flick_arb_list(int32_t min_len, int32_t max_len, void *elem_arb);
void *flick_arb_map(void *fn_cl, void *base_arb);
void *flick_arb_filter(void *pred_cl, void *base_arb);
void *flick_arb_check(
    int32_t runs, int32_t size, int32_t max_discards, int32_t has_seed, double seed,
    void *prop_cl, void *arb, uint32_t passed_tag, uint32_t falsified_tag,
    uint32_t exhausted_tag, uint32_t ret_false_tag, uint32_t prop_err_tag
);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_SCHEMA_H */
