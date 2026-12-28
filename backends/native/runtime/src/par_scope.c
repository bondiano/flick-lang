/* POSIX structured scopes (LIFO finalizers), typed errors, and stream combinators (#2540). */
#define _POSIX_C_SOURCE 200809L
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <setjmp.h>
#include <stdlib.h>

typedef struct flick_par_exit { flick_header_t header; int32_t code; } flick_par_exit_t;
static flick_par_exit_t g_exit_ok = {
    { 1u, (uint16_t)FLICK_TAG_FOREIGN, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_par_exit_t), 0u, NULL }, 0
};
static flick_par_exit_t g_exit_fail = {
    { 1u, (uint16_t)FLICK_TAG_FOREIGN, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_par_exit_t), 0u, NULL }, 1
};
static flick_par_exit_t g_exit_int = {
    { 1u, (uint16_t)FLICK_TAG_FOREIGN, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_par_exit_t), 0u, NULL }, 2
};

bool flick_par_exit_is_success(const void *p) { return p != NULL && ((const flick_par_exit_t *)p)->code == 0; }
bool flick_par_exit_has_interrupts(const void *p) { return p != NULL && ((const flick_par_exit_t *)p)->code == 2; }

typedef struct flick_err_frame {
    jmp_buf env;
    struct flick_err_frame *prev;
    void *saved_scope;
    uint64_t err_bits;
    uint32_t err_is_ptr;
} flick_err_frame_t;

static pthread_once_t g_tls_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_err_key, g_scope_key;

static void par_tls_init(void) {
    (void)pthread_key_create(&g_err_key, NULL);
    (void)pthread_key_create(&g_scope_key, NULL);
}
static void par_tls_ensure(void) { (void)pthread_once(&g_tls_once, par_tls_init); }

void *flick_par_scope_current(void) { par_tls_ensure(); return pthread_getspecific(g_scope_key); }
void *flick_par_scope_swap(void *next_scope) {
    par_tls_ensure();
    void *prev = pthread_getspecific(g_scope_key);
    (void)pthread_setspecific(g_scope_key, next_scope);
    return prev;
}

int32_t flick_err_try_call(flick_err_body_fn body, void *ctx, uint64_t *err_out, uint32_t *err_is_ptr_out) {
    par_tls_ensure();
    flick_err_frame_t frame;
    frame.prev = (flick_err_frame_t *)pthread_getspecific(g_err_key);
    frame.saved_scope = pthread_getspecific(g_scope_key);
    frame.err_bits = 0u;
    frame.err_is_ptr = 0u;
    (void)pthread_setspecific(g_err_key, &frame);
    if (setjmp(frame.env) == 0) {
        body(ctx);
        (void)pthread_setspecific(g_err_key, frame.prev);
        return 0;
    }
    (void)pthread_setspecific(g_err_key, frame.prev);
    (void)pthread_setspecific(g_scope_key, frame.saved_scope);
    if (err_out != NULL) { *err_out = frame.err_bits; }
    if (err_is_ptr_out != NULL) { *err_is_ptr_out = frame.err_is_ptr; }
    return 1;
}

void flick_err_throw(uint64_t err_bits, uint32_t err_is_ptr) {
    par_tls_ensure();
    flick_err_frame_t *top = (flick_err_frame_t *)pthread_getspecific(g_err_key);
    if (top != NULL) {
        top->err_bits = err_bits;
        top->err_is_ptr = err_is_ptr;
        longjmp(top->env, 1);
    }
    if (err_is_ptr != 0u && err_bits != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)err_bits); }
    abort();
}

typedef struct flick_scope_fin {
    flick_par_close_fn fn;
    void *closure_ptr;
    struct flick_scope_fin *next;
} flick_scope_fin_t;

typedef struct flick_par_scope {
    flick_header_t header;
    flick_scope_fin_t *head;
    struct flick_par_scope *parent;
} flick_par_scope_t;

void flick_par_scope_add_close(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr) {
    flick_par_scope_t *sc = scope_ptr != NULL
        ? (flick_par_scope_t *)scope_ptr
        : (flick_par_scope_t *)flick_par_scope_current();
    if (sc == NULL || fn == NULL) {
        if (closure_ptr != NULL) { flick_rc_release((flick_header_t *)closure_ptr); }
        return;
    }
    flick_scope_fin_t *node = (flick_scope_fin_t *)malloc(sizeof(flick_scope_fin_t));
    if (node == NULL) {
        if (closure_ptr != NULL) { flick_rc_release((flick_header_t *)closure_ptr); }
        abort();
    }
    node->fn = fn;
    node->closure_ptr = closure_ptr;
    node->next = sc->head;
    sc->head = node;
}

typedef struct scope_call_ctx {
    flick_par_scope_body_fn body_fn;
    void *closure_ptr, *scope_ptr, *out_slot;
} scope_call_ctx_t;

static void scope_body_tramp(void *raw) {
    scope_call_ctx_t *c = (scope_call_ctx_t *)raw;
    c->body_fn(c->closure_ptr, c->scope_ptr, c->out_slot);
}

void flick_par_scope_run(flick_par_scope_body_fn body_fn, void *closure_ptr, void *out_slot) {
    flick_par_scope_t scope;
    scope.header.rc = 1u;
    scope.header.tag = (uint16_t)FLICK_TAG_FOREIGN;
    scope.header.flags = (uint16_t)FLICK_FLAG_STATIC;
    scope.header.size = (uint32_t)sizeof(flick_par_scope_t);
    scope.header.arena_gen = 0u;
    scope.header.drop = NULL;
    scope.head = NULL;
    scope.parent = (flick_par_scope_t *)flick_par_scope_swap(&scope);

    scope_call_ctx_t ctx = { body_fn, closure_ptr, &scope, out_slot };
    uint64_t err_bits = 0u;
    uint32_t err_is_ptr = 0u;
    int32_t failed = flick_err_try_call(scope_body_tramp, &ctx, &err_bits, &err_is_ptr);
    (void)flick_par_scope_swap(scope.parent);

    void *exit_obj = failed != 0 ? (void *)&g_exit_fail : (void *)&g_exit_ok;
    if (exit_obj == (void *)&g_exit_int) { /* reserved for interrupt exit */ }
    for (flick_scope_fin_t *cur = scope.head; cur != NULL; ) {
        flick_scope_fin_t *next = cur->next;
        cur->fn(cur->closure_ptr, exit_obj);
        if (cur->closure_ptr != NULL) { flick_rc_release((flick_header_t *)cur->closure_ptr); }
        free(cur);
        cur = next;
    }
    if (closure_ptr != NULL) { flick_rc_release((flick_header_t *)closure_ptr); }
    if (failed != 0) { flick_err_throw(err_bits, err_is_ptr); }
}

static void drop_par_stream(flick_header_t *hdr) {
    flick_par_stream_t *s = (flick_par_stream_t *)hdr;
    if (s->src != NULL) { flick_rc_release(&s->src->header); s->src = NULL; }
    if (s->closure_ptr != NULL) { flick_rc_release((flick_header_t *)s->closure_ptr); s->closure_ptr = NULL; }
    if (s->queue_ptr != NULL) { flick_rc_release((flick_header_t *)s->queue_ptr); s->queue_ptr = NULL; }
}

static flick_par_stream_t *alloc_stream(uint32_t kind) {
    flick_par_stream_t *s = (flick_par_stream_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_stream_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_stream);
    if (s == NULL) { abort(); }
    s->kind = kind; s->out_is_ptr = 0u; s->lo = 0; s->hi = -1; s->concurrency = 1; s->unordered = 0;
    s->src = NULL; s->closure_ptr = NULL; s->queue_ptr = NULL; s->pred_fn = NULL; s->map_fn = NULL;
    return s;
}

flick_par_stream_t *flick_par_stream_range(int32_t lo, int32_t hi) {
    flick_par_stream_t *s = alloc_stream(FLICK_ST_RANGE); s->lo = lo; s->hi = hi; return s;
}
flick_par_stream_t *flick_par_stream_filter(flick_par_stream_t *src, flick_par_pred_fn pred_fn, void *pred_cl) {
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

flick_par_iter_t *flick_par_iter_open(flick_par_stream_t *node) {
    flick_par_iter_t *it = (flick_par_iter_t *)calloc(1u, sizeof(flick_par_iter_t));
    if (it == NULL) { abort(); }
    it->node = node;
    if (node->kind == FLICK_ST_RANGE) { it->cur = (int64_t)node->lo; it->end = (int64_t)node->hi; }
    else if (node->kind == FLICK_ST_FILTER || node->kind == FLICK_ST_MAP) { it->up = flick_par_iter_open(node->src); }
    else if (node->kind == FLICK_ST_MAP_PAR) { it->pool = flick_par_pool_open(node); }
    return it;
}

int flick_par_iter_next(flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out) {
    if (it->node->kind == FLICK_ST_RANGE) {
        if (it->cur > it->end) { return 0; }
        *val_out = (uint64_t)(uint32_t)(int32_t)(it->cur++);
        return 1;
    }
    if (it->node->kind == FLICK_ST_MAP) {
        uint64_t elem = 0u;
        int rc = flick_par_iter_next(it->up, &elem, err_out, err_is_ptr_out);
        if (rc <= 0) { return rc; }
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
        if (got == 0u) { return 0; }
        if (got == (size_t)-1) { return -1; }
        it->batch_pos = 1u;
        it->batch_len = got;
        *val_out = it->batch[0];
        return 1;
    }
    if (it->node->kind == FLICK_ST_FILTER) {
        for (;;) {
            uint64_t elem = 0u;
            int rc = flick_par_iter_next(it->up, &elem, err_out, err_is_ptr_out);
            if (rc <= 0) { return rc; }
            if (it->node->pred_fn(it->node->closure_ptr, elem) != 0) { *val_out = elem; return 1; }
            if (it->node->out_is_ptr != 0u && elem != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)elem); }
        }
    }
    return flick_par_pool_next(it->pool, val_out, err_out, err_is_ptr_out);
}

void flick_par_iter_close(flick_par_iter_t *it) {
    if (it == NULL) { return; }
    if (it->node->kind == FLICK_ST_FILTER || it->node->kind == FLICK_ST_MAP) { flick_par_iter_close(it->up); }
    else if (it->node->kind == FLICK_ST_MAP_PAR) { flick_par_pool_close(it->pool); }
    else if (it->node->kind == FLICK_ST_QUEUE && it->node->out_is_ptr != 0u) {
        for (size_t i = it->batch_pos; i < it->batch_len; ++i) {
            if (it->batch[i] != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)it->batch[i]); }
        }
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
    for (;;) {
        uint64_t elem = 0u;
        int rc = flick_par_iter_next(c->it, &elem, &c->err_bits, &c->err_is_ptr);
        if (rc == 0) { break; }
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
    if (fold_cl != NULL) { flick_rc_release((flick_header_t *)fold_cl); }
    if (stream != NULL) { flick_rc_release(&stream->header); }
    if (failed) {
        if (acc_drop != NULL) { acc_drop(acc_slot); }
        flick_err_throw(err_bits, err_is_ptr);
    }
}

typedef struct par_bg_worker {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    flick_par_job_fn fn;
    void *arg;
    uint32_t idx;
    int started;
} par_bg_worker_t;

static pthread_mutex_t g_bg_mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t g_bg_busy = 0u;
static par_bg_worker_t g_bg_workers[FLICK_PAR_MAX_WORKERS];

static void *par_bg_loop(void *raw) {
    par_bg_worker_t *w = (par_bg_worker_t *)raw;
    for (;;) {
        pthread_mutex_lock(&w->mu);
        while (w->fn == NULL) { pthread_cond_wait(&w->cv, &w->mu); }
        flick_par_job_fn fn = w->fn;
        void *arg = w->arg;
        w->fn = NULL;
        w->arg = NULL;
        pthread_mutex_unlock(&w->mu);
        fn(arg);
        pthread_mutex_lock(&g_bg_mu);
        g_bg_busy &= ~((uint64_t)1u << w->idx);
        pthread_mutex_unlock(&g_bg_mu);
    }
    return NULL;
}

int flick_par_worker_spawn_one(flick_par_job_fn fn, void *arg, int allow_spawn) {
    par_bg_worker_t *w = NULL;
    int fresh = 0;
    pthread_mutex_lock(&g_bg_mu);
    for (uint32_t i = 0u; i < FLICK_PAR_MAX_WORKERS; ++i) {
        if ((g_bg_busy & ((uint64_t)1u << i)) == 0u && g_bg_workers[i].started) {
            g_bg_busy |= ((uint64_t)1u << i);
            w = &g_bg_workers[i];
            break;
        }
    }
    if (w == NULL && allow_spawn) {
        for (uint32_t i = 0u; i < FLICK_PAR_MAX_WORKERS; ++i) {
            if ((g_bg_busy & ((uint64_t)1u << i)) == 0u) {
                g_bg_busy |= ((uint64_t)1u << i);
                w = &g_bg_workers[i];
                fresh = 1;
                w->idx = i;
                w->fn = fn;
                w->arg = arg;
                pthread_mutex_init(&w->mu, NULL);
                pthread_cond_init(&w->cv, NULL);
                break;
            }
        }
    }
    pthread_mutex_unlock(&g_bg_mu);
    if (w == NULL) { return 0; }
    if (fresh) {
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        (void)pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
        (void)pthread_attr_setstacksize(&attr, (size_t)(128u * 1024u));
        pthread_t tid;
        if (pthread_create(&tid, &attr, par_bg_loop, w) != 0) {
            pthread_attr_destroy(&attr);
            pthread_mutex_lock(&g_bg_mu);
            w->fn = NULL;
            w->arg = NULL;
            g_bg_busy &= ~((uint64_t)1u << w->idx);
            pthread_mutex_unlock(&g_bg_mu);
            return 0;
        }
        pthread_attr_destroy(&attr);
        pthread_mutex_lock(&g_bg_mu);
        w->started = 1;
        pthread_mutex_unlock(&g_bg_mu);
    } else {
        pthread_mutex_lock(&w->mu);
        w->fn = fn;
        w->arg = arg;
        pthread_cond_signal(&w->cv);
        pthread_mutex_unlock(&w->mu);
    }
    return 1;
}
#endif
