/* POSIX bounded/unbounded MPMC queue, scoped async fibers, and one-shot Deferred. */
#define _POSIX_C_SOURCE 200809L
#include "flick_par_internal.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---------------- MPMC Ring Queue (`Queue.*`) ---------------- */

struct flick_par_queue {
    flick_header_t header;
    uint64_t *ring;
    size_t cap, head, tail, count;
    uint32_t elem_is_ptr;
    int32_t bounded, ended, failed, shutdown_flag;
    int32_t waiters_empty, waiters_full;
    uint64_t err_bits;
    uint32_t err_is_ptr;
    pthread_mutex_t mu;
    pthread_cond_t cv_not_empty, cv_not_full;
};

static void drop_par_queue(flick_header_t *hdr) {
    flick_par_queue_t *q = (flick_par_queue_t *)hdr;
    if (q->ring != NULL) {
        if (q->elem_is_ptr != 0u) {
            for (size_t i = 0u; i < q->count; ++i) {
                uint64_t v = q->ring[(q->head + i) % q->cap];
                if (v != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)v); }
            }
        }
        free(q->ring);
        q->ring = NULL;
    }
    if (q->failed && q->err_is_ptr != 0u && q->err_bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)q->err_bits);
    }
    pthread_cond_destroy(&q->cv_not_full);
    pthread_cond_destroy(&q->cv_not_empty);
    pthread_mutex_destroy(&q->mu);
}

static flick_par_queue_t *alloc_queue(size_t cap, int32_t bounded, uint32_t elem_is_ptr) {
    flick_rc_enable_mt();
    if (cap == 0u) { cap = 16u; }
    flick_par_queue_t *q = (flick_par_queue_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_queue_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_queue);
    if (q == NULL) { abort(); }
    q->ring = (uint64_t *)malloc(cap * sizeof(uint64_t));
    if (q->ring == NULL) { abort(); }
    q->cap = cap; q->head = 0u; q->tail = 0u; q->count = 0u;
    q->elem_is_ptr = elem_is_ptr; q->bounded = bounded;
    q->ended = 0; q->failed = 0; q->shutdown_flag = 0;
    q->waiters_empty = 0; q->waiters_full = 0;
    q->err_bits = 0u; q->err_is_ptr = 0u;
    pthread_mutex_init(&q->mu, NULL);
    pthread_cond_init(&q->cv_not_empty, NULL);
    pthread_cond_init(&q->cv_not_full, NULL);
    return q;
}

flick_par_queue_t *flick_par_queue_bounded(int32_t cap, uint32_t elem_is_ptr) {
    size_t c = cap > 0 ? (size_t)cap : 1u;
    return alloc_queue(c, 1, elem_is_ptr);
}

flick_par_queue_t *flick_par_queue_unbounded(uint32_t elem_is_ptr) {
    return alloc_queue(256u, 0, elem_is_ptr);
}

uint32_t flick_par_queue_elem_is_ptr(const flick_par_queue_t *q) {
    return q != NULL ? q->elem_is_ptr : 0u;
}

static void queue_grow_locked(flick_par_queue_t *q, size_t need) {
    size_t new_cap = q->cap * 2u;
    while (new_cap < need) { new_cap *= 2u; }
    uint64_t *next = (uint64_t *)malloc(new_cap * sizeof(uint64_t));
    if (next == NULL) { abort(); }
    size_t first = q->cap - q->head;
    if (first > q->count) { first = q->count; }
    if (first > 0u) { memcpy(next, q->ring + q->head, first * sizeof(uint64_t)); }
    if (q->count > first) { memcpy(next + first, q->ring, (q->count - first) * sizeof(uint64_t)); }
    free(q->ring);
    q->ring = next; q->cap = new_cap; q->head = 0u; q->tail = q->count;
}

bool flick_par_queue_offer(flick_par_queue_t *q, uint64_t val_bits) {
    if (q == NULL) { return false; }
    pthread_mutex_lock(&q->mu);
    while (q->bounded && !q->ended && !q->shutdown_flag && q->count >= q->cap) {
        q->waiters_full += 1;
        pthread_cond_wait(&q->cv_not_full, &q->mu);
        q->waiters_full -= 1;
    }
    if (q->ended || q->shutdown_flag) {
        pthread_mutex_unlock(&q->mu);
        if (q->elem_is_ptr != 0u && val_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)val_bits);
        }
        return false;
    }
    if (!q->bounded && q->count >= q->cap) { queue_grow_locked(q, q->count + 1u); }
    q->ring[q->tail] = val_bits;
    q->tail = (q->tail + 1u == q->cap) ? 0u : (q->tail + 1u);
    q->count += 1u;
    if (q->waiters_empty > 0) { pthread_cond_signal(&q->cv_not_empty); }
    pthread_mutex_unlock(&q->mu);
    return true;
}

static uint64_t read_array_elem_bits(const flick_array_t *arr, uint32_t idx, uint32_t elem_is_ptr) {
    if (arr->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
        flick_header_t *p = ((flick_header_t *const *)arr->data)[idx];
        if (p != NULL && elem_is_ptr != 0u) { (void)flick_rc_retain(p); }
        return (uint64_t)(uintptr_t)p;
    }
    if (arr->elem_size == 4u) {
        uint32_t v = ((const uint32_t *)arr->data)[idx];
        return (uint64_t)v;
    }
    if (arr->elem_size == 8u) {
        return ((const uint64_t *)arr->data)[idx];
    }
    if (arr->elem_size == 2u) {
        return (uint64_t)((const uint16_t *)arr->data)[idx];
    }
    return (uint64_t)((const uint8_t *)arr->data)[idx];
}

static flick_array_t g_empty_queue_rem = {
    .header = { 1u, FLICK_TAG_LIST, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_array_t), 0u, NULL },
    .len = 0u,
    .cap = 0u,
    .elem_size = 4u,
    .elem_kind = (uint32_t)FLICK_ELEM_SCALAR,
};

void *flick_par_queue_offer_all_array(flick_par_queue_t *q, void *arr_raw) {
    flick_array_t *arr = (flick_array_t *)arr_raw;
    uint32_t total = arr != NULL ? arr->len : 0u;
    uint32_t elem_size = arr != NULL ? arr->elem_size : 4u;
    uint32_t elem_kind = arr != NULL ? arr->elem_kind : (uint32_t)FLICK_ELEM_SCALAR;
    if (q == NULL || total == 0u) {
        if (arr != NULL) { flick_rc_release(&arr->header); }
        return &g_empty_queue_rem;
    }
    uint32_t pos = 0u;
    pthread_mutex_lock(&q->mu);
    while (pos < total) {
        while (q->bounded && !q->ended && !q->shutdown_flag && q->count >= q->cap) {
            q->waiters_full += 1;
            pthread_cond_wait(&q->cv_not_full, &q->mu);
            q->waiters_full -= 1;
        }
        if (q->ended || q->shutdown_flag) { break; }
        size_t rem = (size_t)(total - pos);
        if (!q->bounded && q->count + rem > q->cap) { queue_grow_locked(q, q->count + rem); }
        size_t avail = q->cap - q->count;
        size_t take = rem < avail ? rem : avail;
        if (arr->elem_kind == (uint32_t)FLICK_ELEM_SCALAR && arr->elem_size == 4u) {
            const uint32_t *src = (const uint32_t *)arr->data + pos;
            size_t t = q->tail, cap = q->cap;
            for (size_t i = 0u; i < take; ++i) {
                q->ring[t] = (uint64_t)src[i];
                if (++t == cap) { t = 0u; }
            }
            q->tail = t;
        } else {
            size_t t = q->tail, cap = q->cap;
            for (size_t i = 0u; i < take; ++i) {
                q->ring[t] = read_array_elem_bits(arr, pos + (uint32_t)i, q->elem_is_ptr);
                if (++t == cap) { t = 0u; }
            }
            q->tail = t;
        }
        q->count += take;
        pos += (uint32_t)take;
        if (q->waiters_empty > 0) { pthread_cond_signal(&q->cv_not_empty); }
    }
    pthread_mutex_unlock(&q->mu);

    uint32_t leftover = total - pos;
    if (leftover == 0u) {
        flick_rc_release(&arr->header);
        return &g_empty_queue_rem;
    }
    flick_array_t *rem_arr = flick_array_new(leftover, leftover, elem_size, elem_kind, FLICK_TAG_LIST);
    if (leftover > 0u) {
        rem_arr->len = leftover;
        memcpy(rem_arr->data, (const uint8_t *)arr->data + (size_t)pos * elem_size, (size_t)leftover * elem_size);
        if (elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **ptrs = (flick_header_t **)rem_arr->data;
            for (uint32_t i = 0u; i < leftover; ++i) {
                if (ptrs[i] != NULL) { (void)flick_rc_retain(ptrs[i]); }
            }
        }
    }
    flick_rc_release(&arr->header);
    return rem_arr;
}

size_t flick_par_queue_take_batch(
    flick_par_queue_t *q,
    uint64_t *dst,
    size_t max_n,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
) {
    if (q == NULL || max_n == 0u) { return 0u; }
    pthread_mutex_lock(&q->mu);
    while (q->count == 0u && !q->ended && !q->shutdown_flag) {
        q->waiters_empty += 1;
        pthread_cond_wait(&q->cv_not_empty, &q->mu);
        q->waiters_empty -= 1;
    }
    if (q->count == 0u) {
        if (q->failed) {
            if (err_out != NULL) { *err_out = q->err_bits; }
            if (err_is_ptr_out != NULL) { *err_is_ptr_out = q->err_is_ptr; }
            if (q->err_is_ptr != 0u && q->err_bits != 0u) {
                (void)flick_rc_retain((flick_header_t *)(uintptr_t)q->err_bits);
            }
            pthread_mutex_unlock(&q->mu);
            return (size_t)-1;
        }
        pthread_mutex_unlock(&q->mu);
        return 0u;
    }
    size_t take = q->count < max_n ? q->count : max_n;
    size_t first = q->cap - q->head;
    if (first > take) { first = take; }
    memcpy(dst, q->ring + q->head, first * sizeof(uint64_t));
    if (take > first) {
        memcpy(dst + first, q->ring, (take - first) * sizeof(uint64_t));
    }
    q->head = (q->head + take) % q->cap;
    q->count -= take;
    if (q->waiters_full > 0) {
        pthread_cond_signal(&q->cv_not_full);
    }
    pthread_mutex_unlock(&q->mu);
    return take;
}

bool flick_par_queue_take_one(
    flick_par_queue_t *q,
    uint64_t *val_out,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out,
    int32_t *has_err_out
) {
    uint64_t v = 0u;
    size_t n = flick_par_queue_take_batch(q, &v, 1u, err_out, err_is_ptr_out);
    if (n == (size_t)-1) {
        if (has_err_out != NULL) { *has_err_out = 1; }
        return false;
    }
    if (has_err_out != NULL) { *has_err_out = 0; }
    if (n == 0u) { return false; }
    if (val_out != NULL) { *val_out = v; }
    return true;
}

bool flick_par_queue_end(flick_par_queue_t *q) {
    if (q == NULL) { return false; }
    pthread_mutex_lock(&q->mu);
    bool first = !q->ended;
    q->ended = 1;
    pthread_cond_broadcast(&q->cv_not_empty);
    pthread_cond_broadcast(&q->cv_not_full);
    pthread_mutex_unlock(&q->mu);
    return first;
}

bool flick_par_queue_shutdown(flick_par_queue_t *q) {
    if (q == NULL) { return false; }
    pthread_mutex_lock(&q->mu);
    bool first = !q->shutdown_flag;
    q->shutdown_flag = 1;
    q->ended = 1;
    if (q->elem_is_ptr != 0u) {
        for (size_t i = 0u; i < q->count; ++i) {
            uint64_t v = q->ring[(q->head + i) % q->cap];
            if (v != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)v); }
        }
    }
    q->head = 0u; q->tail = 0u; q->count = 0u;
    pthread_cond_broadcast(&q->cv_not_empty);
    pthread_cond_broadcast(&q->cv_not_full);
    pthread_mutex_unlock(&q->mu);
    return first;
}

/* ---------------- Scoped Async Fibers (`Fiber.*`) ---------------- */

struct flick_par_fiber {
    flick_header_t header;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t done, failed, joined;
    uint32_t res_is_ptr, err_is_ptr;
    uint64_t res_bits, err_bits;
    flick_par_task_fn task_fn;
    void *task_cl, *sup_cl;
};

static void drop_par_fiber(flick_header_t *hdr) {
    flick_par_fiber_t *f = (flick_par_fiber_t *)hdr;
    if (!f->joined) {
        if (!f->failed && f->res_is_ptr != 0u && f->res_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)f->res_bits);
        } else if (f->failed && f->err_is_ptr != 0u && f->err_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)f->err_bits);
        }
    }
    if (f->sup_cl != NULL) { flick_rc_release((flick_header_t *)f->sup_cl); f->sup_cl = NULL; }
    pthread_cond_destroy(&f->cv);
    pthread_mutex_destroy(&f->mu);
}

typedef struct fiber_run_ctx {
    flick_par_task_fn fn;
    void *cl;
    uint64_t out_bits;
} fiber_run_ctx_t;

static void fiber_run_tramp(void *raw) {
    fiber_run_ctx_t *c = (fiber_run_ctx_t *)raw;
    c->out_bits = c->fn(c->cl);
}

static void fiber_worker_job(void *raw) {
    flick_par_fiber_t *f = (flick_par_fiber_t *)raw;
    fiber_run_ctx_t ctx = { f->task_fn, f->task_cl, 0u };
    uint64_t ebits = 0u; uint32_t eptr = 0u;
    int32_t failed = flick_err_try_call(fiber_run_tramp, &ctx, &ebits, &eptr);
    if (f->task_cl != NULL) { flick_rc_release((flick_header_t *)f->task_cl); f->task_cl = NULL; }
    pthread_mutex_lock(&f->mu);
    f->failed = failed;
    if (failed) { f->err_bits = ebits; f->err_is_ptr = eptr; }
    else { f->res_bits = ctx.out_bits; }
    f->done = 1;
    pthread_cond_broadcast(&f->cv);
    pthread_mutex_unlock(&f->mu);
    flick_rc_release(&f->header);
}

static void fiber_scope_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    flick_par_fiber_t *f = (flick_par_fiber_t *)cl_ptr;
    if (f == NULL) { return; }
    pthread_mutex_lock(&f->mu);
    while (!f->done) { pthread_cond_wait(&f->cv, &f->mu); }
    pthread_mutex_unlock(&f->mu);
}

static void *fiber_fallback_thread(void *raw) {
    fiber_worker_job(raw);
    return NULL;
}

flick_par_fiber_t *flick_par_fiber_spawn(
    void *scope_ptr,
    void *sup_cl,
    flick_par_task_fn task_fn,
    void *task_cl,
    uint32_t res_is_ptr
) {
    flick_rc_enable_mt();
    flick_par_fiber_t *f = (flick_par_fiber_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_fiber_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_fiber);
    if (f == NULL) { abort(); }
    pthread_mutex_init(&f->mu, NULL);
    pthread_cond_init(&f->cv, NULL);
    f->done = 0; f->failed = 0; f->joined = 0;
    f->res_is_ptr = res_is_ptr; f->err_is_ptr = 0u;
    f->res_bits = 0u; f->err_bits = 0u;
    f->task_fn = task_fn; f->task_cl = task_cl; f->sup_cl = sup_cl;

    /* Register scope finalizer that awaits worker completion before scope closes. */
    (void)flick_rc_retain(&f->header);
    flick_par_scope_add_close(scope_ptr, fiber_scope_close, f);

    /* Retain one ref owned by the worker job. */
    (void)flick_rc_retain(&f->header);
    if (!flick_par_worker_spawn_one(fiber_worker_job, f, 1)) {
        pthread_t tid;
        if (pthread_create(&tid, NULL, fiber_fallback_thread, f) == 0) {
            pthread_detach(tid);
        } else {
            fiber_worker_job(f);
        }
    }
    return f;
}

uint64_t flick_par_fiber_join(flick_par_fiber_t *f) {
    if (f == NULL) { return 0u; }
    pthread_mutex_lock(&f->mu);
    while (!f->done) { pthread_cond_wait(&f->cv, &f->mu); }
    int32_t failed = f->failed;
    uint64_t rb = f->res_bits, eb = f->err_bits;
    uint32_t rp = f->res_is_ptr, ep = f->err_is_ptr;
    if (!f->joined) {
        f->joined = 1;
    } else {
        if (!failed && rp != 0u && rb != 0u) { (void)flick_rc_retain((flick_header_t *)(uintptr_t)rb); }
        if (failed && ep != 0u && eb != 0u) { (void)flick_rc_retain((flick_header_t *)(uintptr_t)eb); }
    }
    pthread_mutex_unlock(&f->mu);
    flick_rc_release(&f->header);
    if (failed) { flick_err_throw(eb, ep); }
    return rb;
}

void flick_par_fiber_interrupt(flick_par_fiber_t *f) {
    if (f == NULL) { return; }
    pthread_mutex_lock(&f->mu);
    while (!f->done) { pthread_cond_wait(&f->cv, &f->mu); }
    pthread_mutex_unlock(&f->mu);
    flick_rc_release(&f->header);
}

/* ---------------- One-Shot Deferred (`Deferred.*`) ---------------- */

static volatile sig_atomic_t g_shutdown_requested = 0;
static pthread_once_t g_sig_once = PTHREAD_ONCE_INIT;

static void flick_on_shutdown_signal(int sig) {
    (void)sig;
    g_shutdown_requested = 1;
}

static void flick_install_shutdown_signals(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = flick_on_shutdown_signal;
    sigemptyset(&sa.sa_mask);
    (void)sigaction(SIGTERM, &sa, NULL);
    (void)sigaction(SIGINT, &sa, NULL);
}

struct flick_par_deferred {
    flick_header_t header;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t done, failed;
    uint32_t is_ptr;
    uint64_t bits;
};

static void drop_par_deferred(flick_header_t *hdr) {
    flick_par_deferred_t *d = (flick_par_deferred_t *)hdr;
    if (d->done && d->is_ptr != 0u && d->bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)d->bits);
    }
    pthread_cond_destroy(&d->cv);
    pthread_mutex_destroy(&d->mu);
}

flick_par_deferred_t *flick_par_deferred_make(void) {
    flick_rc_enable_mt();
    flick_par_deferred_t *d = (flick_par_deferred_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_deferred_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_deferred);
    if (d == NULL) { abort(); }
    pthread_mutex_init(&d->mu, NULL);
    pthread_cond_init(&d->cv, NULL);
    d->done = 0; d->failed = 0; d->is_ptr = 0u; d->bits = 0u;
    return d;
}

static bool deferred_complete(flick_par_deferred_t *d, int32_t failed, uint64_t bits, uint32_t is_ptr) {
    if (d == NULL) { return false; }
    pthread_mutex_lock(&d->mu);
    if (d->done) {
        pthread_mutex_unlock(&d->mu);
        if (is_ptr != 0u && bits != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)bits); }
        return false;
    }
    d->done = 1; d->failed = failed; d->bits = bits; d->is_ptr = is_ptr;
    pthread_cond_broadcast(&d->cv);
    pthread_mutex_unlock(&d->mu);
    return true;
}

bool flick_par_deferred_succeed(flick_par_deferred_t *d, uint64_t val_bits, uint32_t is_ptr) {
    return deferred_complete(d, 0, val_bits, is_ptr);
}

bool flick_par_deferred_fail(flick_par_deferred_t *d, uint64_t err_bits, uint32_t is_ptr) {
    return deferred_complete(d, 1, err_bits, is_ptr);
}

bool flick_par_deferred_is_done(const flick_par_deferred_t *d) {
    return d != NULL && __atomic_load_n(&d->done, __ATOMIC_ACQUIRE) != 0;
}

uint64_t flick_par_deferred_await(flick_par_deferred_t *d) {
    if (d == NULL) { return 0u; }
    (void)pthread_once(&g_sig_once, flick_install_shutdown_signals);
    pthread_mutex_lock(&d->mu);
    while (!d->done && !g_shutdown_requested) {
        struct timespec ts;
        clock_gettime(CLOCK_REALTIME, &ts);
        ts.tv_nsec += 25000000L; /* 25 ms poll so SIGTERM/SIGINT wakes promptly */
        if (ts.tv_nsec >= 1000000000L) { ts.tv_sec += 1; ts.tv_nsec -= 1000000000L; }
        (void)pthread_cond_timedwait(&d->cv, &d->mu, &ts);
    }
    int32_t done = d->done, failed = d->failed;
    uint64_t bits = d->bits; uint32_t is_ptr = d->is_ptr;
    if (done && is_ptr != 0u && bits != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    }
    pthread_mutex_unlock(&d->mu);
    flick_rc_release(&d->header);
    if (!done) { return 0u; }
    if (failed) { flick_err_throw(bits, is_ptr); }
    return bits;
}
#endif
