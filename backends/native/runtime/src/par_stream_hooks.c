/* POSIX stream lifecycle hooks, catch recovery, and Channel.acquire_release (`par_stream_hooks.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_seq.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <stdlib.h>

typedef void (*st_thunk_fn)(void *cl);
typedef void (*st_unary_void_fn)(void *cl, uint64_t arg);
typedef flick_par_stream_t *(*st_catch_fn)(void *cl, uint64_t err);
typedef uint64_t (*st_acq_fn)(void *cl);

static void h_rel(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}
static uint64_t h_ret(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    return bits;
}

typedef struct safe_next_ctx {
    flick_par_iter_t *it;
    uint64_t val, err;
    uint32_t ef;
    int rc;
} safe_next_ctx_t;

static void safe_next_tramp(void *raw) {
    safe_next_ctx_t *c = (safe_next_ctx_t *)raw;
    c->rc = flick_par_iter_next(c->it, &c->val, &c->err, &c->ef);
}

int flick_par_stream_iter_next_safe(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_flags_out
) {
    safe_next_ctx_t ctx = { it, 0u, 0u, 0u, 0 };
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_err_try_call(safe_next_tramp, &ctx, &eb, &ef) != 0) {
        *err_out = eb; *err_flags_out = ef; return -1;
    }
    if (ctx.rc < 0) { *err_out = ctx.err; *err_flags_out = ctx.ef; return -1; }
    if (ctx.rc > 0) *val_out = ctx.val;
    return ctx.rc;
}

typedef struct thunk_ctx { st_thunk_fn fn; void *cl; } thunk_ctx_t;
static void thunk_tramp(void *raw) { thunk_ctx_t *c = (thunk_ctx_t *)raw; c->fn(c->cl); }

typedef struct uvoid_ctx { st_unary_void_fn fn; void *cl; uint64_t arg; } uvoid_ctx_t;
static void uvoid_tramp(void *raw) { uvoid_ctx_t *c = (uvoid_ctx_t *)raw; c->fn(c->cl, c->arg); }

typedef struct acq_ctx { st_acq_fn fn; void *cl; uint64_t out; } acq_ctx_t;
static void acq_tramp(void *raw) { acq_ctx_t *c = (acq_ctx_t *)raw; c->out = c->fn(c->cl); }

typedef struct catch_ctx { st_catch_fn fn; void *cl; uint64_t err; flick_par_stream_t *out; } catch_ctx_t;
static void catch_tramp(void *raw) { catch_ctx_t *c = (catch_ctx_t *)raw; c->out = c->fn(c->cl, c->err); }

static flick_par_stream_t *make_hook_stream(uint32_t kind, flick_par_stream_t *src, void *fn, void *cl) {
    flick_par_stream_t *s = flick_par_stream_alloc(kind);
    s->src = src; s->fn1 = fn; s->closure_ptr = cl;
    s->out_is_ptr = src != NULL ? src->out_is_ptr : 0u;
    return s;
}

flick_par_stream_t *flick_par_stream_on_start(flick_par_stream_t *src, void *fn, void *cl) {
    return make_hook_stream(FLICK_ST_ON_START, src, fn, cl);
}
flick_par_stream_t *flick_par_stream_on_first(flick_par_stream_t *src, void *fn, void *cl) {
    return make_hook_stream(FLICK_ST_ON_FIRST, src, fn, cl);
}
flick_par_stream_t *flick_par_stream_on_error(flick_par_stream_t *src, void *fn, void *cl) {
    return make_hook_stream(FLICK_ST_ON_ERROR, src, fn, cl);
}
flick_par_stream_t *flick_par_stream_on_exit(flick_par_stream_t *src, void *fn, void *cl) {
    return make_hook_stream(FLICK_ST_ON_EXIT, src, fn, cl);
}
flick_par_stream_t *flick_par_stream_ensuring(flick_par_stream_t *src, void *fn, void *cl) {
    return make_hook_stream(FLICK_ST_ENSURING, src, fn, cl);
}
flick_par_stream_t *flick_par_stream_catch(flick_par_stream_t *src, void *fn, void *cl) {
    return make_hook_stream(FLICK_ST_CATCH, src, fn, cl);
}

flick_par_stream_t *flick_par_channel_acquire_release(
    void *acq_fn, void *acq_cl, void *rel_fn, void *rel_cl, uint32_t out_is_ptr
) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_ACQ_REL);
    s->fn1 = acq_fn; s->closure_ptr = acq_cl;
    s->fn2 = rel_fn; s->closure2 = rel_cl;
    s->out_is_ptr = out_is_ptr & 1u;
    return s;
}

typedef struct st_hook {
    int32_t phase, ran;
    int64_t idx, limit;
    flick_array_t *arr;
    flick_par_stream_t *owned_rec;
} st_hook_t;

static void close_up(flick_par_iter_t *it) {
    if (it->up != NULL) { flick_par_iter_close(it->up); it->up = NULL; }
}

static void run_acq_release(flick_par_stream_t *n, st_hook_t *e) {
    if (e->phase != 1 || e->ran) return;
    e->ran = 1;
    void *arr = e->arr;
    e->arr = NULL;
    if (n->fn2 != NULL) {
        uvoid_ctx_t uc = { (st_unary_void_fn)(uintptr_t)n->fn2, n->closure2, (uint64_t)(uintptr_t)arr };
        uint64_t eb = 0u; uint32_t ef = 0u;
        (void)flick_err_try_call(uvoid_tramp, &uc, &eb, &ef);
    } else if (arr != NULL) {
        flick_rc_release((flick_header_t *)arr);
    }
}

static void run_exit_hook(flick_par_stream_t *n, st_hook_t *e, void *exit_obj) {
    if (e->ran) { if (exit_obj != NULL) flick_rc_release((flick_header_t *)exit_obj); return; }
    e->ran = 1;
    uvoid_ctx_t uc = { (st_unary_void_fn)(uintptr_t)n->fn1, n->closure_ptr, (uint64_t)(uintptr_t)exit_obj };
    uint64_t eb = 0u; uint32_t ef = 0u;
    (void)flick_err_try_call(uvoid_tramp, &uc, &eb, &ef);
}

static void run_ensuring_hook(flick_par_stream_t *n, st_hook_t *e) {
    if (e->ran) return;
    e->ran = 1;
    thunk_ctx_t tc = { (st_thunk_fn)(uintptr_t)n->fn1, n->closure_ptr };
    uint64_t eb = 0u; uint32_t ef = 0u;
    (void)flick_err_try_call(thunk_tramp, &tc, &eb, &ef);
}

void flick_par_stream_hook_open(flick_par_iter_t *it) {
    st_hook_t *e = (st_hook_t *)calloc(1u, sizeof(st_hook_t));
    if (e == NULL) abort();
    it->ext = e;
    if (it->node->kind != FLICK_ST_ACQ_REL && it->node->src != NULL) {
        it->up = flick_par_iter_open_cancel(it->node->src, it->cancel);
    }
}

int flick_par_stream_hook_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
) {
    flick_par_stream_t *n = it->node;
    st_hook_t *e = (st_hook_t *)it->ext;
    switch (n->kind) {
    case FLICK_ST_ON_START:
        if (!e->ran) {
            e->ran = 1;
            thunk_ctx_t tc = { (st_thunk_fn)(uintptr_t)n->fn1, n->closure_ptr };
            if (flick_err_try_call(thunk_tramp, &tc, err_out, err_is_ptr_out) != 0) return -1;
        }
        return flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
    case FLICK_ST_ON_FIRST: {
        int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
        if (rc > 0 && !e->ran) {
            e->ran = 1;
            uvoid_ctx_t uc = { (st_unary_void_fn)(uintptr_t)n->fn1, n->closure_ptr, h_ret(*val_out, n->out_is_ptr) };
            if (flick_err_try_call(uvoid_tramp, &uc, err_out, err_is_ptr_out) != 0) {
                h_rel(*val_out, n->out_is_ptr); return -1;
            }
        }
        return rc;
    }
    case FLICK_ST_ON_ERROR: {
        int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
        if (rc < 0 && !e->ran) {
            e->ran = 1;
            close_up(it);
            if ((*err_is_ptr_out & (FLICK_ERR_INT_BIT | FLICK_ERR_DIE_BIT)) == 0u) {
                uvoid_ctx_t uc = { (st_unary_void_fn)(uintptr_t)n->fn1, n->closure_ptr, h_ret(*err_out, *err_is_ptr_out) };
                uint64_t eb2 = 0u; uint32_t ef2 = 0u;
                (void)flick_err_try_call(uvoid_tramp, &uc, &eb2, &ef2);
            }
        }
        return rc;
    }
    case FLICK_ST_ON_EXIT: {
        int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
        if (rc == 0) { close_up(it); run_exit_hook(n, e, flick_par_exit_static(0)); }
        else if (rc < 0) {
            close_up(it);
            uint64_t copy_eb = h_ret(*err_out, *err_is_ptr_out);
            run_exit_hook(n, e, flick_par_cause_from_thrown(copy_eb, *err_is_ptr_out));
        }
        return rc;
    }
    case FLICK_ST_ENSURING: {
        int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
        if (rc <= 0) { close_up(it); run_ensuring_hook(n, e); }
        return rc;
    }
    case FLICK_ST_CATCH:
        for (;;) {
            if (it->up == NULL) return 0;
            int rc = flick_par_stream_iter_next_safe(it->up, val_out, err_out, err_is_ptr_out);
            if (rc >= 0) return rc;
            close_up(it);
            if (e->phase != 0 || (*err_is_ptr_out & (FLICK_ERR_INT_BIT | FLICK_ERR_DIE_BIT)) != 0u) return -1;
            e->phase = 1;
            catch_ctx_t cc = { (st_catch_fn)(uintptr_t)n->fn1, n->closure_ptr, *err_out, NULL };
            if (flick_err_try_call(catch_tramp, &cc, err_out, err_is_ptr_out) != 0) return -1;
            e->owned_rec = cc.out;
            if (e->owned_rec != NULL) it->up = flick_par_iter_open_cancel(e->owned_rec, it->cancel);
        }
    case FLICK_ST_ACQ_REL: {
        if (e->phase == 0) {
            acq_ctx_t ac = { (st_acq_fn)(uintptr_t)n->fn1, n->closure_ptr, 0u };
            if (flick_err_try_call(acq_tramp, &ac, err_out, err_is_ptr_out) != 0) { e->phase = 2; return -1; }
            e->arr = (flick_array_t *)(uintptr_t)ac.out;
            e->limit = e->arr != NULL ? (int64_t)flick_array_len(e->arr) : 0;
            e->idx = 0; e->phase = 1;
        }
        if (e->phase != 1 || e->arr == NULL || e->idx >= e->limit) {
            run_acq_release(n, e); e->phase = 2; return 0;
        }
        uint32_t src_ip = flick_seq_node_elem_is_ptr(e->arr);
        uint64_t raw = flick_seq_read_array_elem(e->arr, (uint32_t)e->idx++, e->arr->elem_size, e->arr->elem_kind, e->arr->elem_box);
        *val_out = flick_seq_adapt_val(raw, src_ip, n->out_is_ptr);
        return 1;
    }
    default: return 0;
    }
}

void flick_par_stream_hook_close(flick_par_iter_t *it) {
    flick_par_stream_t *n = it->node;
    st_hook_t *e = (st_hook_t *)it->ext;
    if (e == NULL) return;
    close_up(it);
    if (n->kind == FLICK_ST_ACQ_REL) run_acq_release(n, e);
    if (n->kind == FLICK_ST_ON_EXIT) run_exit_hook(n, e, flick_par_exit_static(0));
    if (n->kind == FLICK_ST_ENSURING) run_ensuring_hook(n, e);
    if (e->owned_rec != NULL) { flick_rc_release(&e->owned_rec->header); e->owned_rec = NULL; }
    free(e);
    it->ext = NULL;
}
#endif
