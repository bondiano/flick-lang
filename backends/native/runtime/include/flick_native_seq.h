/* Lazy multi-shot `Seq` pull-iterator C99 runtime (`seq.c`, `seq_cur.c`). */
#ifndef FLICK_NATIVE_SEQ_H
#define FLICK_NATIVE_SEQ_H

#include "flick_native.h"
#include "flick_native_ext.h"

#ifdef __wasm__
static inline void *seq_calloc(size_t n, size_t sz) { return flick_wasm_calloc(n, sz); }
static inline void seq_free(void *p) { flick_wasm_free(p); }
static inline void seq_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst; const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) d[i] = s[i];
}
static inline void seq_memzero(void *dst, size_t n) {
    uint8_t *d = (uint8_t *)dst; for (size_t i = 0u; i < n; ++i) d[i] = 0u;
}
#else
#include <stdlib.h>
#include <string.h>
static inline void *seq_calloc(size_t n, size_t sz) { return calloc(n, sz); }
static inline void seq_free(void *p) { free(p); }
static inline void seq_memcpy(void *dst, const void *src, size_t n) { if (n > 0u) memcpy(dst, src, n); }
static inline void seq_memzero(void *dst, size_t n) { if (n > 0u) memset(dst, 0, n); }
#endif

typedef uint64_t (*flick_seq_u1_fn)(void *cl, uint64_t a);
typedef int32_t  (*flick_seq_pred_fn)(void *cl, uint64_t a);
typedef int32_t  (*flick_seq_opt_fn)(void *cl, uint64_t a, uint64_t *out);
typedef int32_t  (*flick_seq_unfold_fn)(void *cl, uint64_t st, uint64_t *elem_out, uint64_t *next_st_out);
typedef uint64_t (*flick_seq_u2_fn)(void *cl, uint64_t a, uint64_t b);
typedef void    *(*flick_seq_flat_fn)(void *cl, uint64_t a);
typedef int32_t  (*flick_seq_emit_fn)(void *ctx, uint64_t val, uint32_t is_ptr);
typedef void     (*flick_seq_gen_fn)(void *cl, flick_seq_emit_fn emit, void *emit_ctx);

enum {
    FLICK_SEQ_ARRAY = 0,
    FLICK_SEQ_RANGE = 1,
    FLICK_SEQ_REPEAT = 2,
    FLICK_SEQ_CYCLE = 3,
    FLICK_SEQ_ITERATE = 4,
    FLICK_SEQ_UNFOLD = 5,
    FLICK_SEQ_APPEND = 6,
    FLICK_SEQ_MAP = 7,
    FLICK_SEQ_FILTER = 8,
    FLICK_SEQ_FILTER_MAP = 9,
    FLICK_SEQ_FLAT_MAP = 10,
    FLICK_SEQ_TAKE = 11,
    FLICK_SEQ_TAKE_WHILE = 12,
    FLICK_SEQ_DROP = 13,
    FLICK_SEQ_DROP_WHILE = 14,
    FLICK_SEQ_ZIP_WITH = 15,
    FLICK_SEQ_ENUMERATE = 16,
    FLICK_SEQ_SCAN = 17,
    FLICK_SEQ_CHUNKS = 18,
    FLICK_SEQ_WINDOWS = 19,
    FLICK_SEQ_GEN = 20,
    FLICK_SEQ_MAP2 = 21
};

typedef struct flick_seq {
    flick_header_t header;
    int32_t kind;
    uint32_t elem_is_ptr;
    uint32_t aux_is_ptr;
    uint32_t in_want_ptr;
    uint32_t in_b_want_ptr;
    int32_t a_i32, b_i32, c_i32, d_i32;
    uint64_t init_bits;
    void *src_a;
    void *src_b;
    void *fn_ptr;
    void *cl_ptr;
    uint32_t arr_elem_size;
    uint32_t arr_elem_kind;
    void (*elem_drop)(void *);
    void (*elem_ret)(void *);
    flick_elem_box_fn elem_box;
    void (*unbox_write)(uint64_t val, void *dst);
} flick_seq_t;

typedef struct flick_seq_cur flick_seq_cur_t;

/* Internal helpers shared between `seq.c` and `seq_cur.c`. */
uint32_t flick_seq_node_elem_is_ptr(const void *node);
uint64_t flick_seq_adapt_val(uint64_t val, uint32_t src_ip, uint32_t want_ptr);
uint64_t flick_seq_read_array_elem(
    const flick_array_t *arr, uint32_t idx, uint32_t elem_size, uint32_t elem_kind,
    flick_elem_box_fn box_fn
);
int32_t flick_seq_push_internal(void *node, flick_seq_emit_fn emit, void *ctx);
flick_seq_cur_t *flick_seq_cur_open(void *node);
int32_t flick_seq_cur_next(flick_seq_cur_t *c, uint64_t *out);
void flick_seq_cur_close(flick_seq_cur_t *c);

/* Public constructors & combinators. */
void *flick_seq_of_array(void *arr, uint32_t elem_size, uint32_t elem_kind, flick_elem_box_fn box_fn);
void *flick_seq_range(int32_t lo, int32_t hi, int32_t step, int32_t has_end, int32_t inclusive);
void *flick_seq_repeat(uint64_t val, uint32_t is_ptr);
void *flick_seq_cycle(void *src);
void *flick_seq_iterate(uint64_t init, uint32_t is_ptr, flick_seq_u1_fn fn, void *cl);
void *flick_seq_unfold(uint64_t init, uint32_t st_is_ptr, flick_seq_unfold_fn fn, void *cl, uint32_t elem_is_ptr);
void *flick_seq_append(void *a, void *b);
void *flick_seq_map(void *src, flick_seq_u1_fn fn, void *cl, uint32_t in_want_ptr, uint32_t out_is_ptr);
void *flick_seq_filter(void *src, flick_seq_pred_fn fn, void *cl, uint32_t in_want_ptr);
void *flick_seq_filter_map(void *src, flick_seq_opt_fn fn, void *cl, uint32_t in_want_ptr, uint32_t out_is_ptr);
void *flick_seq_flat_map(void *src, flick_seq_flat_fn fn, void *cl, uint32_t in_want_ptr, uint32_t out_is_ptr);
void *flick_seq_take(void *src, int32_t n);
void *flick_seq_take_while(void *src, flick_seq_pred_fn fn, void *cl, uint32_t in_want_ptr);
void *flick_seq_drop(void *src, int32_t n);
void *flick_seq_drop_while(void *src, flick_seq_pred_fn fn, void *cl, uint32_t in_want_ptr);
void *flick_seq_zip_with(void *a, void *b, flick_seq_u2_fn fn, void *cl, uint32_t a_want_ptr, uint32_t b_want_ptr, uint32_t out_is_ptr);
void *flick_seq_map2(void *a, void *b, flick_seq_u2_fn fn, void *cl, uint32_t a_want_ptr, uint32_t b_want_ptr, uint32_t out_is_ptr);
void *flick_seq_enumerate(void *src, flick_seq_u2_fn pair_fn, uint32_t in_want_ptr, uint32_t out_is_ptr);
void *flick_seq_scan(void *src, uint64_t init, uint32_t acc_is_ptr, flick_seq_u2_fn fn, void *cl, uint32_t in_want_ptr);
void *flick_seq_chunks(void *src, int32_t size, uint32_t elem_size, uint32_t elem_kind,
                       void (*elem_drop)(void *), void (*elem_ret)(void *), flick_elem_box_fn elem_box,
                       void (*unbox_write)(uint64_t val, void *dst));
void *flick_seq_windows(void *src, int32_t size, uint32_t elem_size, uint32_t elem_kind,
                        void (*elem_drop)(void *), void (*elem_ret)(void *), flick_elem_box_fn elem_box,
                        void (*unbox_write)(uint64_t val, void *dst));
void *flick_seq_generate(flick_seq_gen_fn gen_fn, void *gen_cl, uint32_t elem_is_ptr, int32_t limit);

/* Consumers. */
void *flick_seq_to_list(void *seq, uint32_t elem_size, uint32_t elem_kind,
                        void (*elem_drop)(void *), void (*elem_ret)(void *), flick_elem_box_fn elem_box,
                        void (*unbox_write)(uint64_t val, void *dst));
uint64_t flick_seq_fold(void *seq, uint64_t init, uint32_t acc_is_ptr, flick_seq_u2_fn fn, void *cl, uint32_t in_want_ptr);
void flick_seq_each(void *seq, flick_seq_pred_fn on_elem, void *cl, uint32_t in_want_ptr);
int32_t flick_seq_any(void *seq, flick_seq_pred_fn pred, void *cl, uint32_t in_want_ptr);
int32_t flick_seq_all(void *seq, flick_seq_pred_fn pred, void *cl, uint32_t in_want_ptr);
int32_t flick_seq_find(void *seq, flick_seq_pred_fn pred, void *cl, uint32_t in_want_ptr, uint64_t *out);
int32_t flick_seq_first(void *seq, uint32_t out_want_ptr, uint64_t *out);

#endif
