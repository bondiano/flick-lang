/*
 * Push driver (`flick_seq_push_internal`) and per-combinator push emit helpers
 * for lazy multi-shot `Seq` (`seq_push.c`).
 */
#include "flick_native_seq.h"

static void seq_ret(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
}

static void seq_rel(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}

typedef struct push_wrap {
    flick_seq_t *node;
    flick_seq_emit_fn emit;
    void *ctx;
    int32_t counter;
    int32_t flag;
    uint64_t state;
    uint64_t *ring;
    uint32_t ring_len;
    flick_seq_cur_t *other_cur;
} push_wrap_t;

static int32_t emit_map(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint64_t av = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    return w->emit(w->ctx, ((flick_seq_u1_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, av), w->node->elem_is_ptr);
}

static int32_t emit_filter(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    seq_ret(v, ip);
    uint64_t pv = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    if (((flick_seq_pred_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, pv)) return w->emit(w->ctx, v, ip);
    seq_rel(v, ip);
    return 1;
}

static int32_t emit_fmap(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint64_t av = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    uint64_t mv = 0u;
    if (((flick_seq_opt_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, av, &mv)) return w->emit(w->ctx, mv, w->node->elem_is_ptr);
    return 1;
}

static int32_t emit_flat(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint64_t av = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    void *sub = ((flick_seq_flat_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, av);
    int32_t cont = flick_seq_push_internal(sub, w->emit, w->ctx);
    if (sub != NULL) flick_rc_release((flick_header_t *)sub);
    return cont;
}

static int32_t emit_take(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    if (w->counter <= 0) { seq_rel(v, ip); return 0; }
    w->counter -= 1;
    int32_t cont = w->emit(w->ctx, v, ip);
    return cont && w->counter > 0 ? 1 : 0;
}

static int32_t emit_take_while(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    seq_ret(v, ip);
    uint64_t pv = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    if (!((flick_seq_pred_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, pv)) { seq_rel(v, ip); return 0; }
    return w->emit(w->ctx, v, ip);
}

static int32_t emit_drop(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    if (w->counter > 0) { w->counter -= 1; seq_rel(v, ip); return 1; }
    return w->emit(w->ctx, v, ip);
}

static int32_t emit_drop_while(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    if (!w->flag) {
        seq_ret(v, ip);
        uint64_t pv = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
        if (((flick_seq_pred_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, pv)) { seq_rel(v, ip); return 1; }
        w->flag = 1;
    }
    return w->emit(w->ctx, v, ip);
}

static int32_t emit_zip(void *raw, uint64_t va, uint32_t ipa) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint64_t vb = 0u;
    if (!flick_seq_cur_next(w->other_cur, &vb)) { seq_rel(va, ipa); return 0; }
    uint32_t ipb = flick_seq_node_elem_is_ptr(w->node->src_b);
    uint64_t ava = flick_seq_adapt_val(va, ipa, w->node->in_want_ptr);
    uint64_t avb = flick_seq_adapt_val(vb, ipb, w->node->in_b_want_ptr);
    uint64_t out = ((flick_seq_u2_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, ava, avb);
    return w->emit(w->ctx, out, w->node->elem_is_ptr);
}

typedef struct map2_inner { push_wrap_t *outer; uint64_t va; uint32_t va_ip; } map2_inner_t;

static int32_t emit_map2_inner(void *raw, uint64_t vb, uint32_t ipb) {
    map2_inner_t *m = (map2_inner_t *)raw;
    flick_seq_t *s = m->outer->node;
    uint64_t a = m->va;
    seq_ret(a, m->va_ip);
    uint64_t ava = flick_seq_adapt_val(a, m->va_ip, s->in_want_ptr);
    uint64_t avb = flick_seq_adapt_val(vb, ipb, s->in_b_want_ptr);
    uint64_t out = ((flick_seq_u2_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, ava, avb);
    return m->outer->emit(m->outer->ctx, out, s->elem_is_ptr);
}

static int32_t emit_map2_outer(void *raw, uint64_t va, uint32_t ipa) {
    push_wrap_t *w = (push_wrap_t *)raw;
    map2_inner_t m = { w, va, ipa };
    int32_t cont = flick_seq_push_internal(w->node->src_b, emit_map2_inner, &m);
    seq_rel(va, ipa);
    return cont;
}

static int32_t emit_enum(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint64_t av = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    uint64_t out = ((flick_seq_u2_fn)(uintptr_t)w->node->fn_ptr)(NULL, (uint64_t)(uint32_t)(w->counter++), av);
    return w->emit(w->ctx, out, w->node->elem_is_ptr);
}

static int32_t emit_scan(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint64_t av = flick_seq_adapt_val(v, ip, w->node->in_want_ptr);
    w->state = ((flick_seq_u2_fn)(uintptr_t)w->node->fn_ptr)(w->node->cl_ptr, w->state, av);
    seq_ret(w->state, w->node->aux_is_ptr);
    return w->emit(w->ctx, w->state, w->node->aux_is_ptr);
}

static int32_t emit_cycle(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    w->flag = 1;
    return w->emit(w->ctx, v, ip);
}

static flick_array_t *pack_chunk_array(const flick_seq_t *s, const uint64_t *items, uint32_t len, int ret_e) {
    flick_array_t *arr = (s->arr_elem_kind == 2u && s->elem_drop != NULL)
        ? flick_array_new_agg(len, len, s->arr_elem_size, s->elem_drop, s->elem_ret, FLICK_TAG_LIST)
        : flick_array_new(len, len, s->arr_elem_size, s->arr_elem_kind, FLICK_TAG_LIST);
    if (s->elem_box != NULL) flick_array_set_box(arr, s->elem_box);
    uint8_t *dst = (uint8_t *)flick_array_data(arr);
    for (uint32_t i = 0u; i < len; ++i) {
        uint64_t v = items[i];
        if (s->unbox_write != NULL) {
            if (ret_e) seq_ret(v, 1u);
            s->unbox_write(v, dst + (size_t)i * (size_t)s->arr_elem_size);
        } else if (s->arr_elem_kind == 1u) {
            if (ret_e) seq_ret(v, 1u);
            ((void **)dst)[i] = (void *)(uintptr_t)v;
        } else {
            seq_memcpy(dst + (size_t)i * (size_t)s->arr_elem_size, &v, (size_t)s->arr_elem_size);
        }
    }
    return arr;
}

static int32_t emit_chunks(void *raw, uint64_t v, uint32_t ip) {
    (void)ip;
    push_wrap_t *w = (push_wrap_t *)raw;
    w->ring[w->ring_len++] = v;
    if ((int32_t)w->ring_len == w->node->a_i32) {
        flick_array_t *arr = pack_chunk_array(w->node, w->ring, w->ring_len, 0);
        w->ring_len = 0u;
        return w->emit(w->ctx, (uint64_t)(uintptr_t)arr, 1u);
    }
    return 1;
}

static int32_t emit_windows(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    uint32_t sz = (uint32_t)w->node->a_i32;
    if (w->ring_len < sz) {
        w->ring[w->ring_len++] = v;
    } else {
        seq_rel(w->ring[0], ip);
        for (uint32_t i = 1u; i < sz; ++i) w->ring[i - 1u] = w->ring[i];
        w->ring[sz - 1u] = v;
    }
    if (w->ring_len == sz) {
        flick_array_t *arr = pack_chunk_array(w->node, w->ring, sz, 1);
        return w->emit(w->ctx, (uint64_t)(uintptr_t)arr, 1u);
    }
    return 1;
}

static int32_t emit_gen_wrap(void *raw, uint64_t v, uint32_t ip) {
    push_wrap_t *w = (push_wrap_t *)raw;
    int32_t c = w->emit(w->ctx, v, ip);
    if (!c) w->flag = 0;
    return c;
}

int32_t flick_seq_push_internal(void *node, flick_seq_emit_fn emit, void *ctx) {
    if (node == NULL) return 1;
    if (((flick_header_t *)node)->tag != FLICK_TAG_SEQ) {
        const flick_array_t *arr = (const flick_array_t *)node;
        uint32_t ip = (arr->elem_kind != 0u || arr->elem_box != NULL)
            ? 1u : (arr->elem_size == 8u ? 8u : 0u);
        for (uint32_t i = 0u; i < arr->len; ++i) {
            if (!emit(ctx, flick_seq_read_array_elem(arr, i, arr->elem_size, arr->elem_kind, NULL), ip)) return 0;
        }
        return 1;
    }
    flick_seq_t *s = (flick_seq_t *)node;
    push_wrap_t w; seq_memzero(&w, sizeof(w)); w.node = s; w.emit = emit; w.ctx = ctx;
    switch (s->kind) {
    case FLICK_SEQ_ARRAY: {
        const flick_array_t *arr = (const flick_array_t *)s->src_a;
        if (arr == NULL) return 1;
        for (uint32_t i = 0u; i < arr->len; ++i) {
            if (!emit(ctx, flick_seq_read_array_elem(arr, i, s->arr_elem_size, s->arr_elem_kind, s->elem_box), s->elem_is_ptr)) return 0;
        }
        return 1;
    }
    case FLICK_SEQ_RANGE: {
        if (s->c_i32 == 0) return 1;
        int32_t cur = s->a_i32, has_end = (s->d_i32 & 1) != 0, incl = (s->d_i32 & 2) != 0;
        for (;;) {
            if (has_end && (s->c_i32 > 0 ? (incl ? cur > s->b_i32 : cur >= s->b_i32)
                                         : (incl ? cur < s->b_i32 : cur <= s->b_i32))) break;
            if (!emit(ctx, (uint64_t)(uint32_t)cur, 0u)) return 0;
            cur += s->c_i32;
        }
        return 1;
    }
    case FLICK_SEQ_REPEAT:
        for (;;) { seq_ret(s->init_bits, s->aux_is_ptr); if (!emit(ctx, s->init_bits, s->aux_is_ptr)) return 0; }
    case FLICK_SEQ_CYCLE:
        for (;;) {
            w.flag = 0;
            if (!flick_seq_push_internal(s->src_a, emit_cycle, &w)) return 0;
            if (!w.flag) return 1;
        }
    case FLICK_SEQ_ITERATE: {
        uint64_t cur = s->init_bits; seq_ret(cur, s->aux_is_ptr);
        for (;;) {
            seq_ret(cur, s->aux_is_ptr);
            if (!emit(ctx, cur, s->aux_is_ptr)) { seq_rel(cur, s->aux_is_ptr); return 0; }
            cur = ((flick_seq_u1_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, cur);
        }
    }
    case FLICK_SEQ_UNFOLD: {
        uint64_t st = s->init_bits; seq_ret(st, s->aux_is_ptr);
        for (;;) {
            uint64_t el = 0u, nst = 0u;
            if (!((flick_seq_unfold_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, st, &el, &nst)) return 1;
            st = nst;
            if (!emit(ctx, el, s->elem_is_ptr)) { seq_rel(st, s->aux_is_ptr); return 0; }
        }
    }
    case FLICK_SEQ_APPEND:
        if (!flick_seq_push_internal(s->src_a, emit, ctx)) return 0;
        return flick_seq_push_internal(s->src_b, emit, ctx);
    case FLICK_SEQ_MAP: return flick_seq_push_internal(s->src_a, emit_map, &w);
    case FLICK_SEQ_FILTER: return flick_seq_push_internal(s->src_a, emit_filter, &w);
    case FLICK_SEQ_FILTER_MAP: return flick_seq_push_internal(s->src_a, emit_fmap, &w);
    case FLICK_SEQ_FLAT_MAP: return flick_seq_push_internal(s->src_a, emit_flat, &w);
    case FLICK_SEQ_TAKE:
        if (s->a_i32 <= 0) return 1;
        w.counter = s->a_i32;
        (void)flick_seq_push_internal(s->src_a, emit_take, &w);
        return 1;
    case FLICK_SEQ_TAKE_WHILE:
        (void)flick_seq_push_internal(s->src_a, emit_take_while, &w);
        return 1;
    case FLICK_SEQ_DROP:
        w.counter = s->a_i32;
        return flick_seq_push_internal(s->src_a, emit_drop, &w);
    case FLICK_SEQ_DROP_WHILE: return flick_seq_push_internal(s->src_a, emit_drop_while, &w);
    case FLICK_SEQ_ZIP_WITH: {
        w.other_cur = flick_seq_cur_open(s->src_b);
        int32_t cont = flick_seq_push_internal(s->src_a, emit_zip, &w);
        flick_seq_cur_close(w.other_cur);
        return cont;
    }
    case FLICK_SEQ_MAP2: return flick_seq_push_internal(s->src_a, emit_map2_outer, &w);
    case FLICK_SEQ_ENUMERATE: return flick_seq_push_internal(s->src_a, emit_enum, &w);
    case FLICK_SEQ_SCAN: {
        w.state = s->init_bits;
        seq_ret(w.state, s->aux_is_ptr); seq_ret(w.state, s->aux_is_ptr);
        if (!emit(ctx, w.state, s->aux_is_ptr)) { seq_rel(w.state, s->aux_is_ptr); return 0; }
        int32_t cont = flick_seq_push_internal(s->src_a, emit_scan, &w);
        seq_rel(w.state, s->aux_is_ptr);
        return cont;
    }
    case FLICK_SEQ_CHUNKS: {
        if (s->a_i32 <= 0) return 1;
        w.ring = (uint64_t *)seq_calloc((size_t)s->a_i32, sizeof(uint64_t));
        int32_t cont = flick_seq_push_internal(s->src_a, emit_chunks, &w);
        if (cont && w.ring_len > 0u) {
            flick_array_t *arr = pack_chunk_array(s, w.ring, w.ring_len, 0);
            cont = emit(ctx, (uint64_t)(uintptr_t)arr, 1u);
            w.ring_len = 0u;
        }
        uint32_t ip = flick_seq_node_elem_is_ptr(s->src_a);
        for (uint32_t i = 0u; i < w.ring_len; ++i) seq_rel(w.ring[i], ip);
        seq_free(w.ring);
        return cont;
    }
    case FLICK_SEQ_WINDOWS: {
        if (s->a_i32 <= 0) return 1;
        w.ring = (uint64_t *)seq_calloc((size_t)s->a_i32, sizeof(uint64_t));
        int32_t cont = flick_seq_push_internal(s->src_a, emit_windows, &w);
        uint32_t ip = flick_seq_node_elem_is_ptr(s->src_a);
        for (uint32_t i = 0u; i < w.ring_len; ++i) seq_rel(w.ring[i], ip);
        seq_free(w.ring);
        return cont;
    }
    case FLICK_SEQ_GEN:
        if (s->a_i32 >= 0) {
            if (s->a_i32 == 0) return 1;
            w.counter = s->a_i32;
            ((flick_seq_gen_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, emit_take, &w);
            return 1;
        }
        w.flag = 1;
        ((flick_seq_gen_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, emit_gen_wrap, &w);
        return w.flag;
    default: return 1;
    }
}
