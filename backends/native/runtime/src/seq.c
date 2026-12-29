/*
 * Lazy multi-shot `Seq` constructors, push driver, and consumers (`seq.c`).
 */
#include "flick_native_seq.h"

static void seq_rel(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}

static void drop_seq(flick_header_t *hdr) {
    flick_seq_t *s = (flick_seq_t *)hdr;
    if (s->src_a != NULL) flick_rc_release((flick_header_t *)s->src_a);
    if (s->src_b != NULL) flick_rc_release((flick_header_t *)s->src_b);
    if (s->cl_ptr != NULL) flick_rc_release((flick_header_t *)s->cl_ptr);
    if (s->kind == FLICK_SEQ_REPEAT || s->kind == FLICK_SEQ_ITERATE
        || s->kind == FLICK_SEQ_UNFOLD || s->kind == FLICK_SEQ_SCAN) {
        seq_rel(s->init_bits, s->aux_is_ptr);
    }
}

static flick_seq_t *alloc_seq(int32_t kind, uint32_t elem_is_ptr) {
    flick_seq_t *s = (flick_seq_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_seq_t), FLICK_TAG_SEQ, drop_seq);
    if (s == NULL) return NULL;
    seq_memzero((uint8_t *)s + sizeof(flick_header_t), sizeof(flick_seq_t) - sizeof(flick_header_t));
    s->kind = kind;
    s->elem_is_ptr = elem_is_ptr;
    return s;
}

uint32_t flick_seq_node_elem_is_ptr(const void *node) {
    if (node == NULL) return 0u;
    const flick_header_t *h = (const flick_header_t *)node;
    if (h->tag == FLICK_TAG_SEQ) return ((const flick_seq_t *)node)->elem_is_ptr;
    const flick_array_t *arr = (const flick_array_t *)node;
    if (arr->elem_kind != 0u || arr->elem_box != NULL) return 1u;
    return arr->elem_size == 8u ? 8u : 0u;
}

uint64_t flick_seq_read_array_elem(
    const flick_array_t *arr, uint32_t idx, uint32_t elem_size, uint32_t elem_kind,
    flick_elem_box_fn box_fn
) {
    if (arr == NULL) return 0u;
    if (arr->elem_kind == 1u || elem_kind == 1u) {
        return (uint64_t)(uintptr_t)flick_array_load_ptr_retained(arr, idx);
    }
    uint32_t es = arr->elem_size != 0u ? arr->elem_size : elem_size;
    const uint8_t *base = (const uint8_t *)flick_array_data(arr) + (size_t)idx * (size_t)es;
    if (arr->elem_box != NULL) return (uint64_t)(uintptr_t)arr->elem_box((const void *)base);
    if (box_fn != NULL) return (uint64_t)(uintptr_t)box_fn((const void *)base);
    uint64_t bits = 0u;
    if (es == 1u) bits = (uint64_t)base[0];
    else if (es == 2u) { uint16_t u = 0u; seq_memcpy(&u, base, 2u); bits = (uint64_t)u; }
    else if (es == 4u) { uint32_t u = 0u; seq_memcpy(&u, base, 4u); bits = (uint64_t)u; }
    else if (es == 8u) seq_memcpy(&bits, base, 8u);
    return bits;
}

void *flick_seq_of_array(void *arr, uint32_t elem_size, uint32_t elem_kind, flick_elem_box_fn box_fn) {
    const flick_array_t *a = (const flick_array_t *)arr;
    uint32_t ak = a != NULL ? a->elem_kind : elem_kind;
    uint32_t asz = (a != NULL && a->elem_size != 0u) ? a->elem_size : elem_size;
    flick_elem_box_fn abox = (a != NULL && a->elem_box != NULL)
        ? a->elem_box : (ak == 1u ? NULL : box_fn);
    uint32_t ip = (ak != 0u || abox != NULL) ? 1u : (asz == 8u ? 8u : 0u);
    flick_seq_t *s = alloc_seq(FLICK_SEQ_ARRAY, ip);
    s->src_a = arr; s->arr_elem_size = asz; s->arr_elem_kind = ak; s->elem_box = abox;
    return s;
}

void *flick_seq_range(int32_t lo, int32_t hi, int32_t step, int32_t has_end, int32_t inclusive) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_RANGE, 0u);
    s->a_i32 = lo; s->b_i32 = hi; s->c_i32 = step; s->d_i32 = (has_end ? 1 : 0) | (inclusive ? 2 : 0);
    return s;
}

void *flick_seq_repeat(uint64_t val, uint32_t is_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_REPEAT, is_ptr);
    s->aux_is_ptr = is_ptr & 1u; s->init_bits = val;
    return s;
}

void *flick_seq_cycle(void *src) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_CYCLE, flick_seq_node_elem_is_ptr(src));
    s->src_a = src;
    return s;
}

void *flick_seq_iterate(uint64_t init, uint32_t is_ptr, flick_seq_u1_fn fn, void *cl) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_ITERATE, is_ptr);
    s->aux_is_ptr = is_ptr & 1u; s->init_bits = init; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl;
    return s;
}

void *flick_seq_unfold(
    uint64_t init, uint32_t st_is_ptr, flick_seq_unfold_fn fn, void *cl, uint32_t elem_is_ptr
) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_UNFOLD, elem_is_ptr);
    s->aux_is_ptr = st_is_ptr & 1u; s->init_bits = init; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl;
    return s;
}

void *flick_seq_append(void *a, void *b) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_APPEND, flick_seq_node_elem_is_ptr(a));
    s->src_a = a; s->src_b = b;
    return s;
}

void *flick_seq_map(void *src, flick_seq_u1_fn fn, void *cl, uint32_t in_want_ptr, uint32_t out_is_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_MAP, out_is_ptr);
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_filter(void *src, flick_seq_pred_fn fn, void *cl, uint32_t in_want_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_FILTER, flick_seq_node_elem_is_ptr(src));
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_filter_map(void *src, flick_seq_opt_fn fn, void *cl, uint32_t in_want_ptr, uint32_t out_is_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_FILTER_MAP, out_is_ptr);
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_flat_map(void *src, flick_seq_flat_fn fn, void *cl, uint32_t in_want_ptr, uint32_t out_is_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_FLAT_MAP, out_is_ptr);
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_take(void *src, int32_t n) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_TAKE, flick_seq_node_elem_is_ptr(src));
    s->src_a = src; s->a_i32 = n;
    return s;
}

void *flick_seq_take_while(void *src, flick_seq_pred_fn fn, void *cl, uint32_t in_want_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_TAKE_WHILE, flick_seq_node_elem_is_ptr(src));
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_drop(void *src, int32_t n) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_DROP, flick_seq_node_elem_is_ptr(src));
    s->src_a = src; s->a_i32 = n;
    return s;
}

void *flick_seq_drop_while(void *src, flick_seq_pred_fn fn, void *cl, uint32_t in_want_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_DROP_WHILE, flick_seq_node_elem_is_ptr(src));
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_zip_with(
    void *a, void *b, flick_seq_u2_fn fn, void *cl,
    uint32_t a_want_ptr, uint32_t b_want_ptr, uint32_t out_is_ptr
) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_ZIP_WITH, out_is_ptr);
    s->src_a = a; s->src_b = b; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl;
    s->in_want_ptr = a_want_ptr & 1u; s->in_b_want_ptr = b_want_ptr & 1u;
    return s;
}

void *flick_seq_map2(
    void *a, void *b, flick_seq_u2_fn fn, void *cl,
    uint32_t a_want_ptr, uint32_t b_want_ptr, uint32_t out_is_ptr
) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_MAP2, out_is_ptr);
    s->src_a = a; s->src_b = b; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl;
    s->in_want_ptr = a_want_ptr & 1u; s->in_b_want_ptr = b_want_ptr & 1u;
    return s;
}

void *flick_seq_enumerate(void *src, flick_seq_u2_fn pair_fn, uint32_t in_want_ptr, uint32_t out_is_ptr) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_ENUMERATE, out_is_ptr);
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)pair_fn; s->in_want_ptr = in_want_ptr & 1u;
    return s;
}

void *flick_seq_scan(
    void *src, uint64_t init, uint32_t acc_is_ptr, flick_seq_u2_fn fn, void *cl, uint32_t in_want_ptr
) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_SCAN, acc_is_ptr);
    s->aux_is_ptr = acc_is_ptr & 1u; s->init_bits = init; s->in_want_ptr = in_want_ptr & 1u;
    s->src_a = src; s->fn_ptr = (void *)(uintptr_t)fn; s->cl_ptr = cl;
    return s;
}

void *flick_seq_chunks(
    void *src, int32_t size, uint32_t elem_size, uint32_t elem_kind,
    void (*elem_drop)(void *), void (*elem_ret)(void *), flick_elem_box_fn elem_box,
    void (*unbox_write)(uint64_t val, void *dst)
) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_CHUNKS, 1u);
    s->src_a = src; s->a_i32 = size;
    s->arr_elem_size = elem_size; s->arr_elem_kind = elem_kind;
    s->elem_drop = elem_drop; s->elem_ret = elem_ret; s->elem_box = elem_box;
    s->unbox_write = unbox_write;
    return s;
}

void *flick_seq_windows(
    void *src, int32_t size, uint32_t elem_size, uint32_t elem_kind,
    void (*elem_drop)(void *), void (*elem_ret)(void *), flick_elem_box_fn elem_box,
    void (*unbox_write)(uint64_t val, void *dst)
) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_WINDOWS, 1u);
    s->src_a = src; s->a_i32 = size;
    s->arr_elem_size = elem_size; s->arr_elem_kind = elem_kind;
    s->elem_drop = elem_drop; s->elem_ret = elem_ret; s->elem_box = elem_box;
    s->unbox_write = unbox_write;
    return s;
}

void *flick_seq_generate(flick_seq_gen_fn gen_fn, void *gen_cl, uint32_t elem_is_ptr, int32_t limit) {
    flick_seq_t *s = alloc_seq(FLICK_SEQ_GEN, elem_is_ptr);
    s->fn_ptr = (void *)(uintptr_t)gen_fn; s->cl_ptr = gen_cl; s->a_i32 = limit;
    return s;
}
