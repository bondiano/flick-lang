/* POSIX stream constructors, iterator loop, and run_fold (`par_stream_iter.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_par_internal.h"

#ifndef __wasm__
#include <stdlib.h>

static void drop_par_stream(flick_header_t *hdr) {
    flick_par_stream_t *s = (flick_par_stream_t *)hdr;
    if (s->src != NULL) { flick_rc_release(&s->src->header); s->src = NULL; }
    if (s->src2 != NULL) { flick_rc_release(&s->src2->header); s->src2 = NULL; }
    if (s->closure_ptr != NULL) { flick_rc_release((flick_header_t *)s->closure_ptr); s->closure_ptr = NULL; }
    if (s->closure2 != NULL) { flick_rc_release((flick_header_t *)s->closure2); s->closure2 = NULL; }
    if (s->queue_ptr != NULL) { flick_rc_release((flick_header_t *)s->queue_ptr); s->queue_ptr = NULL; }
    if (s->aux_ptr != NULL) { flick_rc_release((flick_header_t *)s->aux_ptr); s->aux_ptr = NULL; }
    if ((s->kind == FLICK_ST_SINGLE || s->kind == FLICK_ST_SCAN || s->kind == FLICK_ST_FAIL)
        && (s->extra_flags & 1u) != 0u && s->init_bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)s->init_bits);
        s->init_bits = 0u;
    }
}

flick_par_stream_t *flick_par_stream_alloc(uint32_t kind) {
    flick_par_stream_t *s = (flick_par_stream_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_stream_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_stream);
    if (s == NULL) abort();
    s->kind = kind; s->out_is_ptr = 0u; s->lo = 0; s->hi = -1; s->concurrency = 1; s->unordered = 0;
    s->src = NULL; s->src2 = NULL; s->closure_ptr = NULL; s->closure2 = NULL;
    s->queue_ptr = NULL; s->aux_ptr = NULL; s->pred_fn = NULL; s->map_fn = NULL;
    s->fn1 = NULL; s->fn2 = NULL; s->count_n = 0; s->init_bits = 0u; s->extra_flags = 0u;
    s->elem_size = 0u; s->elem_kind = 0u;
    s->elem_drop = NULL; s->elem_ret = NULL; s->elem_box = NULL; s->elem_unbox = NULL;
    return s;
}

static flick_par_stream_t *alloc_stream(uint32_t kind) {
    return flick_par_stream_alloc(kind);
}

flick_par_stream_t *flick_par_stream_range(int32_t lo, int32_t hi) {
    flick_par_stream_t *s = alloc_stream(FLICK_ST_RANGE); s->lo = lo; s->hi = hi; return s;
}

flick_par_stream_t *flick_par_stream_filter(
    flick_par_stream_t *src, flick_par_pred_fn pred_fn, void *pred_cl
) {
    flick_par_stream_t *s = alloc_stream(FLICK_ST_FILTER);
    s->src = src; s->pred_fn = pred_fn; s->closure_ptr = pred_cl;
    s->out_is_ptr = src != NULL ? src->out_is_ptr : 0u;
    return s;
}

flick_par_stream_t *flick_par_stream_map(
    flick_par_stream_t *src, flick_par_map_fn map_fn, void *map_cl, uint32_t out_is_ptr
) {
    flick_par_stream_t *s = alloc_stream(FLICK_ST_MAP);
    s->src = src; s->map_fn = map_fn; s->closure_ptr = map_cl; s->out_is_ptr = out_is_ptr;
    return s;
}

flick_par_stream_t *flick_par_stream_from_queue(void *queue) {
    flick_par_stream_t *s = alloc_stream(FLICK_ST_QUEUE);
    s->queue_ptr = queue;
    s->out_is_ptr = flick_par_queue_elem_is_ptr((const flick_par_queue_t *)queue);
    return s;
}

flick_par_stream_t *flick_par_stream_map_par(
    flick_par_stream_t *src, int32_t concurrency, int32_t unordered,
    flick_par_map_fn map_fn, void *map_cl, uint32_t out_is_ptr
) {
    flick_par_stream_t *s = alloc_stream(FLICK_ST_MAP_PAR);
    s->src = src; s->concurrency = concurrency; s->unordered = unordered;
    s->map_fn = map_fn; s->closure_ptr = map_cl; s->out_is_ptr = out_is_ptr;
    return s;
}

flick_par_iter_t *flick_par_iter_open_cancel(flick_par_stream_t *node, flick_par_cancel_t *cancel) {
    flick_par_iter_t *it = (flick_par_iter_t *)calloc(1u, sizeof(flick_par_iter_t));
    if (it == NULL) abort();
    it->node = node;
    it->cancel = cancel;
    if (node->kind == FLICK_ST_RANGE) { it->cur = (int64_t)node->lo; it->end = (int64_t)node->hi; }
    else if (node->kind == FLICK_ST_FILTER || node->kind == FLICK_ST_MAP) { it->up = flick_par_iter_open_cancel(node->src, cancel); }
    else if (node->kind == FLICK_ST_MAP_PAR) { it->pool = flick_par_pool_open(node); }
    else if (node->kind >= FLICK_ST_EMPTY && node->kind <= FLICK_ST_ZIP) { flick_par_stream_ext_open(it); }
    else if (node->kind >= FLICK_ST_ON_START && node->kind <= FLICK_ST_ACQ_REL) { flick_par_stream_hook_open(it); }
    else if (node->kind >= FLICK_ST_MERGE && node->kind <= FLICK_ST_GROUP_BY_KEY) { flick_par_stream_par_open(it); }
    else if (node->kind == FLICK_ST_BROADCAST) { flick_par_stream_bcast_open(it); }
    return it;
}

flick_par_iter_t *flick_par_iter_open(flick_par_stream_t *node) {
    return flick_par_iter_open_cancel(node, NULL);
}

int flick_par_iter_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
) {
    if (it->node->kind == FLICK_ST_RANGE) {
        if (it->cur > it->end) return 0;
        *val_out = (uint64_t)(uint32_t)(int32_t)(it->cur++);
        return 1;
    }
    if (it->node->kind == FLICK_ST_MAP) {
        uint64_t elem = 0u;
        int rc = flick_par_iter_next(it->up, &elem, err_out, err_is_ptr_out);
        if (rc <= 0) return rc;
        *val_out = it->node->map_fn(it->node->closure_ptr, elem);
        return 1;
    }
    if (it->node->kind == FLICK_ST_QUEUE) {
        if (it->batch_pos < it->batch_len) {
            *val_out = it->batch[it->batch_pos++];
            return 1;
        }
        size_t got = flick_par_queue_take_batch(
            (flick_par_queue_t *)it->node->queue_ptr,
            it->batch,
            (size_t)FLICK_QUEUE_BATCH,
            err_out,
            err_is_ptr_out
        );
        if (got == 0u) return 0;
        if (got == (size_t)-1) return -1;
        it->batch_pos = 1u;
        it->batch_len = got;
        *val_out = it->batch[0];
        return 1;
    }
    if (it->node->kind == FLICK_ST_FILTER) {
        for (;;) {
            uint64_t elem = 0u;
            int rc = flick_par_iter_next(it->up, &elem, err_out, err_is_ptr_out);
            if (rc <= 0) return rc;
            if (it->node->pred_fn(it->node->closure_ptr, elem) != 0) { *val_out = elem; return 1; }
            if (it->node->out_is_ptr != 0u && elem != 0u) {
                flick_rc_release((flick_header_t *)(uintptr_t)elem);
            }
        }
    }
    if (it->node->kind == FLICK_ST_MAP_PAR) {
        if (it->batch_pos < it->batch_len) {
            *val_out = it->batch[it->batch_pos++];
            return 1;
        }
        size_t got = flick_par_pool_next_batch(it->pool, it->batch, 64u, err_out, err_is_ptr_out);
        if (got == 0u) return 0;
        if (got == (size_t)-1) return -1;
        it->batch_pos = 1u;
        it->batch_len = got;
        *val_out = it->batch[0];
        return 1;
    }
    if (it->node->kind >= FLICK_ST_EMPTY && it->node->kind <= FLICK_ST_ZIP) {
        return flick_par_stream_ext_next(it, val_out, err_out, err_is_ptr_out);
    }
    if (it->node->kind >= FLICK_ST_ON_START && it->node->kind <= FLICK_ST_ACQ_REL) {
        return flick_par_stream_hook_next(it, val_out, err_out, err_is_ptr_out);
    }
    if (it->node->kind == FLICK_ST_BROADCAST) {
        return flick_par_stream_bcast_next(it, val_out, err_out, err_is_ptr_out);
    }
    return flick_par_stream_par_next(it, val_out, err_out, err_is_ptr_out);
}

void flick_par_iter_close(flick_par_iter_t *it) {
    if (it == NULL) return;
    if (it->node->kind == FLICK_ST_FILTER || it->node->kind == FLICK_ST_MAP) {
        flick_par_iter_close(it->up);
    } else if (it->node->kind == FLICK_ST_MAP_PAR) {
        if (it->node->out_is_ptr != 0u) {
            for (size_t i = it->batch_pos; i < it->batch_len; ++i) {
                if (it->batch[i] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)it->batch[i]);
            }
        }
        flick_par_pool_close(it->pool);
    } else if (it->node->kind == FLICK_ST_QUEUE && it->node->out_is_ptr != 0u) {
        for (size_t i = it->batch_pos; i < it->batch_len; ++i) {
            if (it->batch[i] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)it->batch[i]);
        }
    } else if (it->node->kind >= FLICK_ST_EMPTY && it->node->kind <= FLICK_ST_ZIP) {
        flick_par_stream_ext_close(it);
    } else if (it->node->kind >= FLICK_ST_ON_START && it->node->kind <= FLICK_ST_ACQ_REL) {
        flick_par_stream_hook_close(it);
    } else if (it->node->kind == FLICK_ST_BROADCAST) {
        flick_par_stream_bcast_close(it);
    } else if (it->node->kind >= FLICK_ST_MERGE) {
        flick_par_stream_par_close(it);
    }
    free(it);
}

typedef struct fold_loop_ctx {
    flick_par_iter_t *it;
    flick_par_fold_fn fold_fn;
    void *fold_cl, *acc_slot;
    uint64_t err_bits;
    uint32_t err_is_ptr;
    int stream_err;
} fold_loop_ctx_t;

static void fold_loop_tramp(void *raw) {
    fold_loop_ctx_t *c = (fold_loop_ctx_t *)raw;
    flick_par_iter_t *it = c->it;
    if (it->node->kind == FLICK_ST_FILTER && it->up != NULL && it->up->node->kind == FLICK_ST_MAP_PAR) {
        flick_par_iter_t *up = it->up;
        flick_par_pred_fn pred = it->node->pred_fn;
        void *pred_cl = it->node->closure_ptr;
        uint32_t is_ptr = it->node->out_is_ptr;
        for (;;) {
            size_t got = flick_par_pool_next_batch(up->pool, up->batch, 64u, &c->err_bits, &c->err_is_ptr);
            if (got == 0u) break;
            if (got == (size_t)-1) { c->stream_err = 1; break; }
            up->batch_len = got;
            for (size_t i = 0u; i < got; ++i) {
                uint64_t elem = up->batch[i];
                up->batch_pos = i + 1u;
                if (pred(pred_cl, elem) != 0) c->fold_fn(c->fold_cl, c->acc_slot, elem);
                else if (is_ptr != 0u && elem != 0u) flick_rc_release((flick_header_t *)(uintptr_t)elem);
            }
            up->batch_pos = 0u; up->batch_len = 0u;
        }
        return;
    }
    if (it->node->kind == FLICK_ST_MAP_PAR) {
        for (;;) {
            size_t got = flick_par_pool_next_batch(it->pool, it->batch, 64u, &c->err_bits, &c->err_is_ptr);
            if (got == 0u) break;
            if (got == (size_t)-1) { c->stream_err = 1; break; }
            it->batch_len = got;
            for (size_t i = 0u; i < got; ++i) {
                uint64_t elem = it->batch[i];
                it->batch_pos = i + 1u;
                c->fold_fn(c->fold_cl, c->acc_slot, elem);
            }
            it->batch_pos = 0u; it->batch_len = 0u;
        }
        return;
    }
    for (;;) {
        uint64_t elem = 0u;
        int rc = flick_par_iter_next(it, &elem, &c->err_bits, &c->err_is_ptr);
        if (rc == 0) break;
        if (rc < 0) { c->stream_err = 1; break; }
        c->fold_fn(c->fold_cl, c->acc_slot, elem);
    }
}

void flick_par_stream_run_fold(
    flick_par_stream_t *stream, void *acc_slot, flick_par_acc_drop_fn acc_drop,
    flick_par_fold_fn fold_fn, void *fold_cl
) {
    flick_par_iter_t *it = flick_par_iter_open(stream);
    fold_loop_ctx_t fc = { it, fold_fn, fold_cl, acc_slot, 0u, 0u, 0 };
    uint64_t err_bits = 0u;
    uint32_t err_is_ptr = 0u;
    int failed = flick_err_try_call(fold_loop_tramp, &fc, &err_bits, &err_is_ptr) != 0;
    if (!failed && fc.stream_err) { failed = 1; err_bits = fc.err_bits; err_is_ptr = fc.err_is_ptr; }
    flick_par_iter_close(it);
    if (fold_cl != NULL) flick_rc_release((flick_header_t *)fold_cl);
    if (stream != NULL) flick_rc_release(&stream->header);
    if (failed) {
        if (acc_drop != NULL) acc_drop(acc_slot);
        flick_err_throw(err_bits, err_is_ptr);
    }
}
#endif
