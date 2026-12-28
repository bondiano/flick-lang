/*
 * High-performance flat-arena JSON & canonical FLN parsers, streaming UTF-16
 * JSON/FLN builder, and Schema/Codec runtime primitives for `flick/native`.
 */
#ifndef FLICK_NATIVE_JSON_H
#define FLICK_NATIVE_JSON_H

#include "flick_native.h"

#ifdef __cplusplus
extern "C" {
#endif

#define FLICK_TAG_JSON 24u
#define FLICK_TAG_FLN  25u

typedef enum flick_json_kind {
    FLICK_JK_NULL = 0,
    FLICK_JK_BOOL = 1,
    FLICK_JK_NUMBER = 2,
    FLICK_JK_STRING = 3,
    FLICK_JK_ARRAY = 4,
    FLICK_JK_OBJECT = 5
} flick_json_kind_t;

typedef enum flick_fln_kind {
    FLICK_FK_UNIT = 0,
    FLICK_FK_BOOL = 1,
    FLICK_FK_INT = 2,
    FLICK_FK_FLOAT = 3,
    FLICK_FK_STRING = 4,
    FLICK_FK_LIST = 5,
    FLICK_FK_TUPLE = 6,
    FLICK_FK_RECORD = 7,
    FLICK_FK_CON = 8
} flick_fln_kind_t;

typedef struct flick_json_buf {
    uint16_t *data;
    uint32_t len;
    uint32_t cap;
    uint32_t heap_owned;
} flick_json_buf_t;

typedef struct flick_json_node {
    uint8_t kind;
    uint8_t flags;
    uint16_t pad;
    uint32_t start;
    uint32_t len;
    double num;
} flick_json_node_t;

#define FLICK_JSON_INLINE_NODES 48u
#define FLICK_JSON_INLINE_CHILDREN 96u

typedef struct flick_json_doc {
    flick_header_t header;
    flick_utf16_t *raw;
    flick_utf16_t *src;
    flick_json_node_t *nodes;
    uint32_t node_len;
    uint32_t node_cap;
    int32_t *children;
    uint32_t child_len;
    uint32_t child_cap;
    int32_t root;
    flick_json_node_t inline_nodes[FLICK_JSON_INLINE_NODES];
    int32_t inline_children[FLICK_JSON_INLINE_CHILDREN];
} flick_json_doc_t;

typedef struct flick_fln_node {
    uint8_t kind;
    uint8_t flags;
    uint16_t name_len;
    uint32_t start;
    uint32_t len;
    uint32_t name_start;
    union {
        int64_t i64;
        double f64;
    } val;
} flick_fln_node_t;

typedef struct flick_fln_doc {
    flick_header_t header;
    flick_utf16_t *src;
    flick_fln_node_t *nodes;
    uint32_t node_len;
    uint32_t node_cap;
    int32_t *children;
    uint32_t child_len;
    uint32_t child_cap;
    int32_t root;
} flick_fln_doc_t;

/* Streaming UTF-16 JSON / FLN encoder buffer (zero intermediate AST). */
void flick_jbuf_init(flick_json_buf_t *buf, uint16_t *stack, uint32_t stack_cap);
void flick_jbuf_dispose(flick_json_buf_t *buf);
void flick_jbuf_push_ascii(flick_json_buf_t *buf, const char *s, uint32_t len);
void flick_jbuf_push_i64(flick_json_buf_t *buf, int64_t val);
void flick_jbuf_push_u64(flick_json_buf_t *buf, uint64_t val);
bool flick_jbuf_push_f64(flick_json_buf_t *buf, double val);
bool flick_jbuf_push_fln_f64(flick_json_buf_t *buf, double val);
void flick_jbuf_push_bool(flick_json_buf_t *buf, bool val);
void flick_jbuf_push_json_str(flick_json_buf_t *buf, const flick_utf16_t *s);
void flick_jbuf_push_fln_str(flick_json_buf_t *buf, const flick_utf16_t *s);
void flick_jbuf_push_utf16_raw(flick_json_buf_t *buf, const flick_utf16_t *s);
flick_utf16_t *flick_jbuf_finish_utf16(flick_json_buf_t *buf);
flick_json_doc_t *flick_jbuf_finish_json(flick_json_buf_t *buf);

/* Flat-arena JSON parser, serializer, and zero-copy node accessors. */
void flick_json_doc_drop(flick_header_t *hdr);
flick_json_doc_t *flick_json_parse(const flick_utf16_t *text, flick_utf16_t **err_out);
flick_utf16_t *flick_json_stringify(flick_json_doc_t *doc);
int32_t flick_json_root(flick_json_doc_t *doc);
int32_t flick_json_node_kind(const flick_json_doc_t *doc, int32_t node);
bool flick_json_node_bool(const flick_json_doc_t *doc, int32_t node);
double flick_json_node_f64(const flick_json_doc_t *doc, int32_t node);
bool flick_json_node_i32(const flick_json_doc_t *doc, int32_t node, int32_t *out);
bool flick_json_node_i64(const flick_json_doc_t *doc, int32_t node, int64_t *out);
flick_utf16_t *flick_json_node_utf16(const flick_json_doc_t *doc, int32_t node);
int32_t flick_json_node_len(const flick_json_doc_t *doc, int32_t node);
int32_t flick_json_array_elem(const flick_json_doc_t *doc, int32_t node, int32_t idx);
int32_t flick_json_obj_key(const flick_json_doc_t *doc, int32_t node, int32_t pair_idx);
int32_t flick_json_obj_val(const flick_json_doc_t *doc, int32_t node, int32_t pair_idx);
bool flick_json_key_eq_ascii(
    const flick_json_doc_t *doc, int32_t key_node, const char *ascii, uint32_t len
);
int32_t flick_json_obj_find_ascii(
    const flick_json_doc_t *doc, int32_t node, const char *ascii, uint32_t len
);

/* Flat-arena canonical FLN fast parser and zero-copy node accessors. */
void flick_fln_doc_drop(flick_header_t *hdr);
flick_fln_doc_t *flick_fln_parse(const flick_utf16_t *text);
int32_t flick_fln_root(const flick_fln_doc_t *doc);
int32_t flick_fln_node_kind(const flick_fln_doc_t *doc, int32_t node);
bool flick_fln_node_bool(const flick_fln_doc_t *doc, int32_t node);
int64_t flick_fln_node_i64(const flick_fln_doc_t *doc, int32_t node);
double flick_fln_node_f64(const flick_fln_doc_t *doc, int32_t node);
flick_utf16_t *flick_fln_node_utf16(const flick_fln_doc_t *doc, int32_t node);
int32_t flick_fln_node_len(const flick_fln_doc_t *doc, int32_t node);
int32_t flick_fln_child(const flick_fln_doc_t *doc, int32_t node, int32_t idx);
int32_t flick_fln_rec_key(const flick_fln_doc_t *doc, int32_t node, int32_t pair_idx);
int32_t flick_fln_rec_val(const flick_fln_doc_t *doc, int32_t node, int32_t pair_idx);
bool flick_fln_key_eq_ascii(
    const flick_fln_doc_t *doc, int32_t key_node, const char *ascii, uint32_t len
);
bool flick_fln_con_eq_ascii(
    const flick_fln_doc_t *doc, int32_t con_node, const char *ascii, uint32_t len
);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_JSON_H */
