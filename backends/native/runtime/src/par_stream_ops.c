/* Sequential POSIX stream constructors, transforms, and runners (`par_stream_ops.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_seq.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <stdlib.h>

typedef uint64_t (*st_scan_fn)(void *cl, uint64_t acc, uint64_t elem);
typedef uint64_t (*st_pair_fn)(uint64_t a, uint64_t b);

static void rel_if(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}
static uint64_t ret_if(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    return bits;
}

typedef struct scan_ctx { st_scan_fn fn; void *cl; uint64_t acc, elem, out; } scan_ctx_t;
static void scan_tramp(void *raw) { scan_ctx_t *c = (scan_ctx_t *)raw; c->out = c->fn(c->cl, c->acc, c->elem); }

flick_par_stream_t *flick_par_stream_empty(void) { return flick_par_stream_alloc(FLICK_ST_EMPTY); }
flick_par_stream_t *flick_par_stream_never(void) { return flick_par_stream_alloc(FLICK_ST_NEVER); }

flick_par_stream_t *flick_par_stream_single(uint64_t val, uint32_t is_ptr) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_SINGLE);
    s->init_bits = val; s->out_is_ptr = is_ptr & 1u; s->extra_flags = is_ptr & 1u;
    return s;
}

flick_par_stream_t *flick_par_stream_fail(uint64_t err_bits, uint32_t err_is_ptr) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_FAIL);
    s->init_bits = err_bits; s->extra_flags = err_is_ptr;
    return s;
}

flick_par_stream_t *flick_par_stream_from_array(void *arr, uint32_t out_is_ptr) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_ARRAY);
    s->aux_ptr = arr; s->out_is_ptr = out_is_ptr & 1u;
    return s;
}

flick_par_stream_t *flick_par_stream_from_seq(void *seq, uint32_t out_is_ptr) {
    if (seq != NULL && ((const flick_header_t *)seq)->tag == FLICK_TAG_LIST) {
        return flick_par_stream_from_array(seq, out_is_ptr);
    }
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_SEQ);
    s->aux_ptr = seq; s->out_is_ptr = out_is_ptr & 1u;
    return s;
}

flick_par_stream_t *flick_par_stream_rechunk(flick_par_stream_t *src, int32_t chunk_size) {
    (void)chunk_size;
    return src;
}

flick_par_stream_t *flick_par_stream_drop(flick_par_stream_t *src, int32_t n) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_DROP);
    s->src = src; s->count_n = n > 0 ? (int64_t)n : 0;
    s->out_is_ptr = src != NULL ? src->out_is_ptr : 0u;
    return s;
}

flick_par_stream_t *flick_par_stream_take(flick_par_stream_t *src, int32_t n) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_TAKE);
    s->src = src; s->count_n = n > 0 ? (int64_t)n : 0;
    s->out_is_ptr = src != NULL ? src->out_is_ptr : 0u;
    return s;
}

flick_par_stream_t *flick_par_stream_scan(
    flick_par_stream_t *src, uint64_t init_bits, uint32_t init_is_ptr,
    void *scan_fn, void *scan_cl, uint32_t out_is_ptr
) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_SCAN);
    s->src = src; s->init_bits = init_bits; s->extra_flags = init_is_ptr & 1u;
    s->fn1 = scan_fn; s->closure_ptr = scan_cl; s->out_is_ptr = out_is_ptr & 1u;
    return s;
}

flick_par_stream_t *flick_par_stream_collect(
    flick_par_stream_t *src, uint32_t esz, uint32_t ekind,
    void *edrop, void *eret, void *ebox, void *eunbox
) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_COLLECT);
    s->src = src; s->out_is_ptr = 1u; s->elem_size = esz; s->elem_kind = ekind;
    s->elem_drop = edrop; s->elem_ret = eret; s->elem_box = ebox; s->elem_unbox = eunbox;
    return s;
}

flick_par_stream_t *flick_par_stream_concat(flick_par_stream_t *first, flick_par_stream_t *second) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_CONCAT);
    s->src = first; s->src2 = second;
    s->out_is_ptr = first != NULL ? first->out_is_ptr : (second != NULL ? second->out_is_ptr : 0u);
    return s;
}

flick_par_stream_t *flick_par_stream_zip(
    flick_par_stream_t *left, flick_par_stream_t *right, void *pair_fn, uint32_t out_is_ptr
) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_ZIP);
    s->src = left; s->src2 = right; s->fn1 = pair_fn; s->out_is_ptr = out_is_ptr & 1u;
    return s;
}

typedef struct st_ext {
    int32_t phase;
    int64_t idx, limit;
    uint64_t state_bits;
    flick_par_iter_t *up2;
    flick_seq_cur_t *seq_cur;
} st_ext_t;

static void close_up_now(flick_par_iter_t *it) {
    if (it->up != NULL) { flick_par_iter_close(it->up); it->up = NULL; }
}

void flick_par_stream_ext_open(flick_par_iter_t *it) {
    st_ext_t *e = (st_ext_t *)calloc(1u, sizeof(st_ext_t));
    if (e == NULL) abort();
    it->ext = e;
    flick_par_stream_t *n = it->node;
    switch (n->kind) {
    case FLICK_ST_ARRAY:
        e->limit = n->aux_ptr != NULL ? (int64_t)flick_array_len((const flick_array_t *)n->aux_ptr) : 0;
        break;
    case FLICK_ST_SEQ:
        e->seq_cur = n->aux_ptr != NULL ? flick_seq_cur_open(n->aux_ptr) : NULL;
        break;
    case FLICK_ST_DROP:
    case FLICK_ST_TAKE:
    case FLICK_ST_COLLECT:
        if (n->kind == FLICK_ST_TAKE && n->count_n <= 0) e->phase = 1;
        else if (n->src != NULL) it->up = flick_par_iter_open_cancel(n->src, it->cancel);
        break;
    case FLICK_ST_SCAN:
        e->state_bits = ret_if(n->init_bits, n->extra_flags);
        if (n->src != NULL) it->up = flick_par_iter_open_cancel(n->src, it->cancel);
        break;
    case FLICK_ST_CONCAT:
        if (n->src != NULL) it->up = flick_par_iter_open_cancel(n->src, it->cancel);
        break;
    case FLICK_ST_ZIP:
        if (n->src != NULL) it->up = flick_par_iter_open_cancel(n->src, it->cancel);
        if (n->src2 != NULL) e->up2 = flick_par_iter_open_cancel(n->src2, it->cancel);
        break;
    default: break;
    }
}

int flick_par_stream_ext_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
) {
    flick_par_stream_t *n = it->node;
    st_ext_t *e = (st_ext_t *)it->ext;
    switch (n->kind) {
    case FLICK_ST_EMPTY: return 0;
    case FLICK_ST_NEVER:
        if (it->cancel != NULL) {
            pthread_mutex_lock(&it->cancel->mu);
            flick_par_pool_enter_blocking();
            while (!it->cancel->cancelled) pthread_cond_wait(&it->cancel->cv, &it->cancel->mu);
            flick_par_pool_leave_blocking();
            pthread_mutex_unlock(&it->cancel->mu);
            return 0;
        }
        {
            pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
            pthread_cond_t cv = PTHREAD_COND_INITIALIZER;
            pthread_mutex_lock(&mu);
            while (flick_par_fiber_wait_cond_interruptible(&cv, &mu) == 0) {}
            pthread_mutex_unlock(&mu);
            pthread_cond_destroy(&cv); pthread_mutex_destroy(&mu);
            *err_out = 0u; *err_is_ptr_out = FLICK_ERR_INT_BIT;
            return -1;
        }
    case FLICK_ST_SINGLE:
        if (e->phase != 0) return 0;
        e->phase = 1;
        *val_out = ret_if(n->init_bits, n->extra_flags);
        return 1;
    case FLICK_ST_FAIL:
        if (e->phase != 0) return 0;
        e->phase = 1;
        *err_out = ret_if(n->init_bits, n->extra_flags);
        *err_is_ptr_out = n->extra_flags;
        return -1;
    case FLICK_ST_ARRAY: {
        if (e->idx >= e->limit) return 0;
        const flick_array_t *arr = (const flick_array_t *)n->aux_ptr;
        uint32_t src_ip = flick_seq_node_elem_is_ptr(arr);
        uint64_t raw = flick_seq_read_array_elem(arr, (uint32_t)e->idx++, arr->elem_size, arr->elem_kind, arr->elem_box);
        *val_out = flick_seq_adapt_val(raw, src_ip, n->out_is_ptr);
        return 1;
    }
    case FLICK_ST_SEQ: {
        if (e->seq_cur == NULL) return 0;
        uint64_t raw = 0u;
        if (!flick_seq_cur_next(e->seq_cur, &raw)) return 0;
        *val_out = flick_seq_adapt_val(raw, flick_seq_node_elem_is_ptr(n->aux_ptr), n->out_is_ptr);
        return 1;
    }
    case FLICK_ST_DROP:
        while (e->idx < n->count_n) {
            uint64_t skipped = 0u;
            int rc = flick_par_stream_iter_next_safe(it->up, &skipped, err_out, err_is_ptr_out);
            if (rc <= 0) return rc;
            rel_if(skipped, n->out_is_ptr);
            e->idx += 1;
        }
        return flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
    case FLICK_ST_TAKE: {
        if (e->phase != 0 || it->up == NULL || e->idx >= n->count_n) { close_up_now(it); e->phase = 1; return 0; }
        int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
        if (rc <= 0) { close_up_now(it); e->phase = 1; return rc; }
        e->idx += 1;
        if (e->idx >= n->count_n) { close_up_now(it); e->phase = 1; }
        return 1;
    }
    case FLICK_ST_SCAN: {
        if (e->phase == 0) { e->phase = 1; *val_out = ret_if(e->state_bits, n->out_is_ptr); return 1; }
        uint64_t elem = 0u;
        int rc = flick_par_stream_iter_next_safe(it->up, &elem, err_out, err_is_ptr_out);
        if (rc <= 0) return rc;
        scan_ctx_t sc = { (st_scan_fn)(uintptr_t)n->fn1, n->closure_ptr, e->state_bits, elem, 0u };
        e->state_bits = 0u;
        if (flick_err_try_call(scan_tramp, &sc, err_out, err_is_ptr_out) != 0) return -1;
        e->state_bits = sc.out;
        *val_out = ret_if(e->state_bits, n->out_is_ptr);
        return 1;
    }
    case FLICK_ST_COLLECT: {
        if (e->phase != 0) return 0;
        e->phase = 1;
        size_t cap = 16u, len = 0u;
        uint64_t *buf = (uint64_t *)malloc(cap * sizeof(uint64_t));
        if (buf == NULL) abort();
        uint32_t src_ip = n->src != NULL ? n->src->out_is_ptr : 0u;
        for (;;) {
            uint64_t elem = 0u;
            int rc = flick_par_stream_iter_next_safe(it->up, &elem, err_out, err_is_ptr_out);
            if (rc < 0) {
                for (size_t i = 0u; i < len; ++i) rel_if(buf[i], src_ip);
                free(buf); close_up_now(it); return -1;
            }
            if (rc == 0) break;
            if (len >= cap) { cap *= 2u; buf = (uint64_t *)realloc(buf, cap * sizeof(uint64_t)); if (buf == NULL) abort(); }
            buf[len++] = elem;
        }
        close_up_now(it);
        void *arr = flick_par_array_from_bits(
            buf, (uint32_t)len, n->elem_size, n->elem_kind,
            (flick_elem_fn)(uintptr_t)n->elem_drop, (flick_elem_fn)(uintptr_t)n->elem_ret,
            (flick_elem_box_fn)(uintptr_t)n->elem_box, (flick_elem_unbox_fn)(uintptr_t)n->elem_unbox
        );
        free(buf);
        *val_out = (uint64_t)(uintptr_t)arr;
        return 1;
    }
    case FLICK_ST_CONCAT:
        for (;;) {
            if (e->phase == 0) {
                if (it->up != NULL) {
                    int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
                    if (rc != 0) { if (rc < 0) close_up_now(it); return rc; }
                    close_up_now(it);
                }
                e->phase = 1;
                if (n->src2 != NULL) it->up = flick_par_iter_open_cancel(n->src2, it->cancel);
            }
            if (it->up == NULL) return 0;
            int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
            if (rc <= 0) close_up_now(it);
            return rc;
        }
    case FLICK_ST_ZIP: {
        if (it->up == NULL || e->up2 == NULL) return 0;
        uint64_t lv = 0u, rv = 0u;
        int rc1 = flick_par_stream_iter_next_safe(it->up, &lv, err_out, err_is_ptr_out);
        if (rc1 <= 0) return rc1;
        int rc2 = flick_par_stream_iter_next_safe(e->up2, &rv, err_out, err_is_ptr_out);
        if (rc2 <= 0) { rel_if(lv, n->src->out_is_ptr); return rc2; }
        *val_out = ((st_pair_fn)(uintptr_t)n->fn1)(lv, rv);
        return 1;
    }
    default: return 0;
    }
}

void flick_par_stream_ext_close(flick_par_iter_t *it) {
    flick_par_stream_t *n = it->node;
    st_ext_t *e = (st_ext_t *)it->ext;
    if (e == NULL) return;
    close_up_now(it);
    if (e->up2 != NULL) { flick_par_iter_close(e->up2); e->up2 = NULL; }
    if (e->seq_cur != NULL) { flick_seq_cur_close(e->seq_cur); e->seq_cur = NULL; }
    if (n->kind == FLICK_ST_SCAN) { rel_if(e->state_bits, n->out_is_ptr); e->state_bits = 0u; }
    free(e);
    it->ext = NULL;
}

void *flick_par_stream_run_collect(
    void *stream_raw, uint32_t esz, uint32_t ekind,
    void *edrop, void *eret, void *ebox, void *eunbox
) {
    if (stream_raw == NULL) {
        return flick_par_array_from_bits(NULL, 0u, esz, ekind, (flick_elem_fn)(uintptr_t)edrop, (flick_elem_fn)(uintptr_t)eret, (flick_elem_box_fn)(uintptr_t)ebox, (flick_elem_unbox_fn)(uintptr_t)eunbox);
    }
    flick_header_t *hdr = (flick_header_t *)stream_raw;
    if (hdr->tag == FLICK_TAG_LIST || hdr->tag == FLICK_TAG_SEQ) {
        return flick_seq_to_list(stream_raw, esz, ekind, (flick_elem_fn)(uintptr_t)edrop, (flick_elem_fn)(uintptr_t)eret, (flick_elem_box_fn)(uintptr_t)ebox, (flick_elem_unbox_fn)(uintptr_t)eunbox);
    }
    flick_par_stream_t *stream = (flick_par_stream_t *)stream_raw;
    flick_par_iter_t *it = flick_par_iter_open(stream);
    size_t cap = 16u, len = 0u;
    uint64_t *buf = (uint64_t *)malloc(cap * sizeof(uint64_t));
    if (buf == NULL) abort();
    uint64_t eb = 0u; uint32_t ef = 0u; int failed = 0;
    for (;;) {
        uint64_t elem = 0u;
        int rc = flick_par_stream_iter_next_safe(it, &elem, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { failed = 1; break; }
        if (len >= cap) { cap *= 2u; buf = (uint64_t *)realloc(buf, cap * sizeof(uint64_t)); if (buf == NULL) abort(); }
        buf[len++] = elem;
    }
    flick_par_iter_close(it);
    uint32_t out_ip = stream->out_is_ptr;
    flick_rc_release(&stream->header);
    if (failed) {
        for (size_t i = 0u; i < len; ++i) rel_if(buf[i], out_ip);
        free(buf); flick_err_throw(eb, ef);
    }
    if (out_ip != 0u && ekind == (uint32_t)FLICK_ELEM_SCALAR && eunbox == NULL) {
        esz = (uint32_t)sizeof(void *);
        ekind = (uint32_t)FLICK_ELEM_PTR;
        edrop = NULL; eret = NULL; ebox = NULL;
    }
    void *arr = flick_par_array_from_bits(
        buf, (uint32_t)len, esz, ekind,
        (flick_elem_fn)(uintptr_t)edrop, (flick_elem_fn)(uintptr_t)eret,
        (flick_elem_box_fn)(uintptr_t)ebox, (flick_elem_unbox_fn)(uintptr_t)eunbox
    );
    free(buf);
    return arr;
}

int32_t flick_par_stream_run_count(flick_par_stream_t *stream) {
    if (stream == NULL) return 0;
    flick_par_iter_t *it = flick_par_iter_open(stream);
    int32_t count = 0; uint64_t eb = 0u; uint32_t ef = 0u; int failed = 0;
    for (;;) {
        uint64_t elem = 0u;
        int rc = flick_par_stream_iter_next_safe(it, &elem, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { failed = 1; break; }
        rel_if(elem, stream->out_is_ptr);
        count += 1;
    }
    flick_par_iter_close(it);
    flick_rc_release(&stream->header);
    if (failed) flick_err_throw(eb, ef);
    return count;
}

void flick_par_stream_run_drain(flick_par_stream_t *stream) { (void)flick_par_stream_run_count(stream); }
#endif
