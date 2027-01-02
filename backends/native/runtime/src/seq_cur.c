/*
 * Pull cursor (`flick_seq_cur_*`) and consumers (`to_list`, `fold`, `each`,
 * `any`, `all`, `find`, `first`) for lazy `Seq` (`seq_cur.c`).
 */
#include "flick_native_seq.h"

static void c_ret(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
}

static void c_rel(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}

typedef struct { flick_header_t hdr; int32_t tag; uint32_t val; } seq_box32_t;
typedef struct { flick_header_t hdr; int32_t tag; uint64_t val; } seq_box64_t;

uint64_t flick_seq_adapt_val(uint64_t val, uint32_t src_ip, uint32_t want_ptr) {
    uint32_t has_ptr = (src_ip & 1u);
    if (want_ptr != 0u && has_ptr == 0u) {
        if (src_ip == 8u) {
            seq_box64_t *b = (seq_box64_t *)flick_rc_alloc((uint32_t)sizeof(seq_box64_t), FLICK_TAG_BOX, NULL);
            if (b == NULL) return 0u;
            b->tag = 0; b->val = val;
            return (uint64_t)(uintptr_t)&b->hdr;
        }
        seq_box32_t *b = (seq_box32_t *)flick_rc_alloc((uint32_t)sizeof(seq_box32_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) return 0u;
        b->tag = 0; b->val = (uint32_t)val;
        return (uint64_t)(uintptr_t)&b->hdr;
    }
    if (want_ptr == 0u && has_ptr != 0u) {
        if (val == 0u) return 0u;
        flick_header_t *h = (flick_header_t *)(uintptr_t)val;
        uint64_t raw = h->size >= (uint32_t)sizeof(seq_box64_t)
            ? ((const seq_box64_t *)h)->val
            : (uint64_t)((const seq_box32_t *)h)->val;
        flick_rc_release(h);
        return raw;
    }
    return val;
}

struct flick_seq_cur {
    void *node;
    int32_t kind, done, idx, i_cur, started;
    uint64_t state;
    struct flick_seq_cur *sub_a, *sub_b;
    uint64_t *buf;
    uint32_t buf_len, buf_cap, buf_pos, buf_is_ptr;
};

static int32_t collect_buf_emit(void *raw, uint64_t val, uint32_t is_ptr) {
    flick_seq_cur_t *c = (flick_seq_cur_t *)raw;
    if (c->buf_len == c->buf_cap) {
        uint32_t ncap = c->buf_cap == 0u ? 16u : c->buf_cap * 2u;
        uint64_t *nb = (uint64_t *)seq_calloc((size_t)ncap, sizeof(uint64_t));
        if (nb == NULL) return 0;
        if (c->buf != NULL) {
            seq_memcpy(nb, c->buf, (size_t)c->buf_len * sizeof(uint64_t));
            seq_free(c->buf);
        }
        c->buf = nb; c->buf_cap = ncap;
    }
    c->buf[c->buf_len++] = val;
    c->buf_is_ptr = is_ptr;
    return 1;
}

void flick_seq_cur_close(flick_seq_cur_t *c) {
    if (c == NULL) return;
    flick_seq_cur_close(c->sub_a);
    flick_seq_cur_close(c->sub_b);
    if (c->buf != NULL) {
        for (uint32_t i = c->buf_pos; i < c->buf_len; ++i) c_rel(c->buf[i], c->buf_is_ptr);
        seq_free(c->buf);
    }
    if (c->started && c->node != NULL && ((flick_header_t *)c->node)->tag == FLICK_TAG_SEQ) {
        flick_seq_t *s = (flick_seq_t *)c->node;
        if ((s->kind == FLICK_SEQ_ITERATE || s->kind == FLICK_SEQ_UNFOLD || s->kind == FLICK_SEQ_SCAN) && !c->done) {
            c_rel(c->state, s->aux_is_ptr);
        }
    }
    seq_free(c);
}

flick_seq_cur_t *flick_seq_cur_open(void *node) {
    flick_seq_cur_t *c = (flick_seq_cur_t *)seq_calloc(1u, sizeof(flick_seq_cur_t));
    c->node = node;
    if (node == NULL) { c->done = 1; return c; }
    if (((flick_header_t *)node)->tag != FLICK_TAG_SEQ) { c->kind = -1; return c; }
    flick_seq_t *s = (flick_seq_t *)node;
    c->kind = s->kind;
    switch (s->kind) {
    case FLICK_SEQ_ARRAY: case FLICK_SEQ_REPEAT: break;
    case FLICK_SEQ_RANGE:
        c->i_cur = s->a_i32;
        if (s->c_i32 == 0) c->done = 1;
        break;
    case FLICK_SEQ_ITERATE: case FLICK_SEQ_UNFOLD:
        c->state = s->init_bits; c_ret(c->state, s->aux_is_ptr); c->started = 1;
        break;
    case FLICK_SEQ_APPEND: case FLICK_SEQ_ZIP_WITH:
        c->sub_a = flick_seq_cur_open(s->src_a);
        c->sub_b = flick_seq_cur_open(s->src_b);
        break;
    case FLICK_SEQ_MAP: case FLICK_SEQ_FILTER: case FLICK_SEQ_FILTER_MAP:
    case FLICK_SEQ_TAKE: case FLICK_SEQ_TAKE_WHILE: case FLICK_SEQ_DROP:
    case FLICK_SEQ_DROP_WHILE: case FLICK_SEQ_ENUMERATE: case FLICK_SEQ_CYCLE:
        c->sub_a = flick_seq_cur_open(s->src_a);
        c->i_cur = s->a_i32;
        if (s->kind == FLICK_SEQ_TAKE && s->a_i32 <= 0) c->done = 1;
        break;
    case FLICK_SEQ_SCAN:
        c->sub_a = flick_seq_cur_open(s->src_a);
        c->state = s->init_bits; c_ret(c->state, s->aux_is_ptr); c->started = 1;
        break;
    default:
        c->kind = -2;
        (void)flick_seq_push_internal(node, collect_buf_emit, c);
        break;
    }
    return c;
}

int32_t flick_seq_cur_next(flick_seq_cur_t *c, uint64_t *out) {
    if (c == NULL || c->done) return 0;
    if (c->kind == -2) {
        if (c->buf_pos >= c->buf_len) { c->done = 1; return 0; }
        *out = c->buf[c->buf_pos++];
        return 1;
    }
    if (c->kind == -1) {
        const flick_array_t *arr = (const flick_array_t *)c->node;
        if ((uint32_t)c->idx >= arr->len) { c->done = 1; return 0; }
        *out = flick_seq_read_array_elem(arr, (uint32_t)c->idx++, arr->elem_size, arr->elem_kind, NULL);
        return 1;
    }
    flick_seq_t *s = (flick_seq_t *)c->node;
    for (;;) {
        switch (s->kind) {
        case FLICK_SEQ_ARRAY: {
            const flick_array_t *arr = (const flick_array_t *)s->src_a;
            if (arr == NULL || (uint32_t)c->idx >= arr->len) { c->done = 1; return 0; }
            *out = flick_seq_read_array_elem(arr, (uint32_t)c->idx++, s->arr_elem_size, s->arr_elem_kind, s->elem_box);
            return 1;
        }
        case FLICK_SEQ_RANGE: {
            int32_t has_end = (s->d_i32 & 1) != 0, incl = (s->d_i32 & 2) != 0;
            if (has_end && (s->c_i32 > 0 ? (incl ? c->i_cur > s->b_i32 : c->i_cur >= s->b_i32)
                                         : (incl ? c->i_cur < s->b_i32 : c->i_cur <= s->b_i32))) {
                c->done = 1; return 0;
            }
            *out = (uint64_t)(uint32_t)c->i_cur; c->i_cur += s->c_i32; return 1;
        }
        case FLICK_SEQ_REPEAT:
            c_ret(s->init_bits, s->aux_is_ptr); *out = s->init_bits; return 1;
        case FLICK_SEQ_CYCLE: {
            uint64_t v = 0u;
            if (flick_seq_cur_next(c->sub_a, &v)) { c->started = 1; *out = v; return 1; }
            if (!c->started) { c->done = 1; return 0; }
            flick_seq_cur_close(c->sub_a); c->sub_a = flick_seq_cur_open(s->src_a);
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            *out = v; return 1;
        }
        case FLICK_SEQ_ITERATE: {
            uint64_t cur = c->state; c_ret(cur, s->aux_is_ptr);
            c->state = ((flick_seq_u1_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, c->state);
            *out = cur; return 1;
        }
        case FLICK_SEQ_UNFOLD: {
            uint64_t el = 0u, nst = 0u;
            if (!((flick_seq_unfold_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, c->state, &el, &nst)) { c->done = 1; return 0; }
            c->state = nst; *out = el; return 1;
        }
        case FLICK_SEQ_APPEND: {
            uint64_t v = 0u;
            if (flick_seq_cur_next(c->sub_a, &v)) { *out = v; return 1; }
            if (flick_seq_cur_next(c->sub_b, &v)) { *out = v; return 1; }
            c->done = 1; return 0;
        }
        case FLICK_SEQ_MAP: {
            uint64_t v = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            uint64_t av = flick_seq_adapt_val(v, flick_seq_node_elem_is_ptr(s->src_a), s->in_want_ptr);
            *out = ((flick_seq_u1_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, av); return 1;
        }
        case FLICK_SEQ_FILTER: {
            uint64_t v = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            uint32_t ip = flick_seq_node_elem_is_ptr(s->src_a);
            c_ret(v, ip);
            uint64_t pv = flick_seq_adapt_val(v, ip, s->in_want_ptr);
            if (((flick_seq_pred_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, pv)) { *out = v; return 1; }
            c_rel(v, ip); continue;
        }
        case FLICK_SEQ_FILTER_MAP: {
            uint64_t v = 0u, mv = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            uint64_t av = flick_seq_adapt_val(v, flick_seq_node_elem_is_ptr(s->src_a), s->in_want_ptr);
            if (((flick_seq_opt_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, av, &mv)) { *out = mv; return 1; }
            continue;
        }
        case FLICK_SEQ_TAKE: {
            if (c->i_cur <= 0) { c->done = 1; return 0; }
            uint64_t v = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            c->i_cur -= 1; *out = v; return 1;
        }
        case FLICK_SEQ_TAKE_WHILE: {
            uint64_t v = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            uint32_t ip = flick_seq_node_elem_is_ptr(s->src_a);
            c_ret(v, ip);
            uint64_t pv = flick_seq_adapt_val(v, ip, s->in_want_ptr);
            if (((flick_seq_pred_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, pv)) { *out = v; return 1; }
            c_rel(v, ip); c->done = 1; return 0;
        }
        case FLICK_SEQ_DROP: {
            uint64_t v = 0u;
            while (c->i_cur > 0) {
                if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
                c_rel(v, s->elem_is_ptr); c->i_cur -= 1;
            }
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            *out = v; return 1;
        }
        case FLICK_SEQ_DROP_WHILE: {
            uint64_t v = 0u;
            while (!c->started) {
                if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
                uint32_t ip = flick_seq_node_elem_is_ptr(s->src_a);
                c_ret(v, ip);
                uint64_t pv = flick_seq_adapt_val(v, ip, s->in_want_ptr);
                if (!((flick_seq_pred_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, pv)) { c->started = 1; *out = v; return 1; }
                c_rel(v, ip);
            }
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            *out = v; return 1;
        }
        case FLICK_SEQ_ZIP_WITH: {
            uint64_t va = 0u, vb = 0u;
            uint32_t ipa = flick_seq_node_elem_is_ptr(s->src_a);
            uint32_t ipb = flick_seq_node_elem_is_ptr(s->src_b);
            if (!flick_seq_cur_next(c->sub_a, &va)) { c->done = 1; return 0; }
            if (!flick_seq_cur_next(c->sub_b, &vb)) { c_rel(va, ipa); c->done = 1; return 0; }
            uint64_t ava = flick_seq_adapt_val(va, ipa, s->in_want_ptr);
            uint64_t avb = flick_seq_adapt_val(vb, ipb, s->in_b_want_ptr);
            *out = ((flick_seq_u2_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, ava, avb); return 1;
        }
        case FLICK_SEQ_ENUMERATE: {
            uint64_t v = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            uint64_t av = flick_seq_adapt_val(v, flick_seq_node_elem_is_ptr(s->src_a), s->in_want_ptr);
            *out = ((flick_seq_u2_fn)(uintptr_t)s->fn_ptr)(NULL, (uint64_t)(uint32_t)(c->idx++), av); return 1;
        }
        case FLICK_SEQ_SCAN: {
            if (c->idx == 0) { c->idx = 1; c_ret(c->state, s->aux_is_ptr); *out = c->state; return 1; }
            uint64_t v = 0u;
            if (!flick_seq_cur_next(c->sub_a, &v)) { c->done = 1; return 0; }
            uint64_t av = flick_seq_adapt_val(v, flick_seq_node_elem_is_ptr(s->src_a), s->in_want_ptr);
            c->state = ((flick_seq_u2_fn)(uintptr_t)s->fn_ptr)(s->cl_ptr, c->state, av);
            c_ret(c->state, s->aux_is_ptr); *out = c->state; return 1;
        }
        default: c->done = 1; return 0;
        }
    }
}

/* ---------------- Consumers ---------------- */

typedef struct to_list_ctx {
    flick_array_t *arr;
    uint32_t elem_size, elem_kind;
    void (*unbox_write)(uint64_t val, void *dst);
} to_list_ctx_t;

static int32_t to_list_emit(void *raw, uint64_t val, uint32_t ip) {
    to_list_ctx_t *c = (to_list_ctx_t *)raw;
    uint8_t tmp[64];
    if (c->unbox_write != NULL) {
        c->unbox_write(flick_seq_adapt_val(val, ip, 1u), tmp);
        c->arr = flick_array_push_bytes(c->arr, tmp);
    } else if (c->elem_kind == 1u) {
        uint64_t av = flick_seq_adapt_val(val, ip, 1u);
        void *p = (void *)(uintptr_t)av;
        c->arr = flick_array_push_bytes(c->arr, &p);
    } else {
        uint64_t av = flick_seq_adapt_val(val, ip, 0u);
        c->arr = flick_array_push_bytes(c->arr, &av);
    }
    return 1;
}

void *flick_seq_to_list(
    void *seq, uint32_t elem_size, uint32_t elem_kind,
    void (*elem_drop)(void *), void (*elem_ret)(void *), flick_elem_box_fn elem_box,
    void (*unbox_write)(uint64_t val, void *dst)
) {
    flick_array_t *arr = (elem_kind == 2u && elem_drop != NULL)
        ? flick_array_new_agg(0u, 8u, elem_size, elem_drop, elem_ret, FLICK_TAG_LIST)
        : flick_array_new(0u, 8u, elem_size, elem_kind, FLICK_TAG_LIST);
    if (elem_box != NULL) flick_array_set_box(arr, elem_box);
    if (unbox_write != NULL) flick_array_set_unbox(arr, unbox_write);
    to_list_ctx_t ctx = { arr, elem_size, elem_kind, unbox_write };
    (void)flick_seq_push_internal(seq, to_list_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
    return ctx.arr;
}

typedef struct fold_ctx { uint64_t acc; flick_seq_u2_fn fn; void *cl; uint32_t want_ptr; } fold_ctx_t;
static int32_t fold_emit(void *raw, uint64_t val, uint32_t ip) {
    fold_ctx_t *c = (fold_ctx_t *)raw;
    uint64_t av = flick_seq_adapt_val(val, ip, c->want_ptr);
    c->acc = c->fn(c->cl, c->acc, av);
    return 1;
}
uint64_t flick_seq_fold(void *seq, uint64_t init, uint32_t acc_is_ptr, flick_seq_u2_fn fn, void *cl, uint32_t in_want_ptr) {
    (void)acc_is_ptr;
    fold_ctx_t ctx = { init, fn, cl, in_want_ptr };
    (void)flick_seq_push_internal(seq, fold_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    return ctx.acc;
}

typedef struct pred_ctx { flick_seq_pred_fn fn; void *cl; int32_t res; uint32_t want_ptr; uint64_t found; } pred_ctx_t;
static int32_t each_emit(void *raw, uint64_t val, uint32_t ip) {
    pred_ctx_t *c = (pred_ctx_t *)raw;
    return c->fn(c->cl, flick_seq_adapt_val(val, ip, c->want_ptr));
}
void flick_seq_each(void *seq, flick_seq_pred_fn on_elem, void *cl, uint32_t in_want_ptr) {
    pred_ctx_t ctx = { on_elem, cl, 0, in_want_ptr, 0u };
    (void)flick_seq_push_internal(seq, each_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
}
static int32_t any_emit(void *raw, uint64_t val, uint32_t ip) {
    pred_ctx_t *c = (pred_ctx_t *)raw;
    if (c->fn(c->cl, flick_seq_adapt_val(val, ip, c->want_ptr))) { c->res = 1; return 0; }
    return 1;
}
int32_t flick_seq_any(void *seq, flick_seq_pred_fn pred, void *cl, uint32_t in_want_ptr) {
    pred_ctx_t ctx = { pred, cl, 0, in_want_ptr, 0u };
    (void)flick_seq_push_internal(seq, any_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    return ctx.res;
}
static int32_t all_emit(void *raw, uint64_t val, uint32_t ip) {
    pred_ctx_t *c = (pred_ctx_t *)raw;
    if (!c->fn(c->cl, flick_seq_adapt_val(val, ip, c->want_ptr))) { c->res = 0; return 0; }
    return 1;
}
int32_t flick_seq_all(void *seq, flick_seq_pred_fn pred, void *cl, uint32_t in_want_ptr) {
    pred_ctx_t ctx = { pred, cl, 1, in_want_ptr, 0u };
    (void)flick_seq_push_internal(seq, all_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    return ctx.res;
}
static int32_t find_emit(void *raw, uint64_t val, uint32_t ip) {
    pred_ctx_t *c = (pred_ctx_t *)raw;
    uint64_t av = flick_seq_adapt_val(val, ip, c->want_ptr);
    c_ret(av, c->want_ptr);
    if (c->fn(c->cl, av)) { c->res = 1; c->found = av; return 0; }
    c_rel(av, c->want_ptr); return 1;
}
int32_t flick_seq_find(void *seq, flick_seq_pred_fn pred, void *cl, uint32_t in_want_ptr, uint64_t *out) {
    pred_ctx_t ctx = { pred, cl, 0, in_want_ptr, 0u };
    (void)flick_seq_push_internal(seq, find_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    if (ctx.res && out != NULL) *out = ctx.found;
    return ctx.res;
}
static int32_t first_emit(void *raw, uint64_t val, uint32_t ip) {
    pred_ctx_t *c = (pred_ctx_t *)raw;
    c->res = 1; c->found = flick_seq_adapt_val(val, ip, c->want_ptr);
    return 0;
}
int32_t flick_seq_first(void *seq, uint32_t out_want_ptr, uint64_t *out) {
    pred_ctx_t ctx = { NULL, NULL, 0, out_want_ptr, 0u };
    (void)flick_seq_push_internal(seq, first_emit, &ctx);
    if (seq != NULL) flick_rc_release((flick_header_t *)seq);
    if (ctx.res && out != NULL) *out = ctx.found;
    return ctx.res;
}
