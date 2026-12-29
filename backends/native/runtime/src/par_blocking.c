/* Bounded blocking-FFI thread pool with wait-cancellation & safe deferred release (`#2571`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_par_async.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <time.h>

enum {
    BLK_MAX_WORKERS = 16u,
    BLK_QUEUE_CAP = 1024u,
    BLK_QUEUE_MASK = BLK_QUEUE_CAP - 1u
};

struct flick_blocking_call {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t done;
    int32_t refs;
    flick_blocking_fn fn;
    flick_blocking_drop_fn drop_ctx;
    void *ctx;
};

typedef struct blk_pool {
    pthread_mutex_t mu;
    pthread_cond_t cv_work;
    pthread_cond_t cv_space;
    int started, stop;
    uint32_t nw, head, tail, count;
    uint32_t active, peak_backlog;
    uint64_t completed, wait_cancelled;
    flick_blocking_call_t *ring[BLK_QUEUE_CAP];
    pthread_t tids[BLK_MAX_WORKERS];
} blk_pool_t;

static blk_pool_t g_blk = {
    .mu = PTHREAD_MUTEX_INITIALIZER,
    .cv_work = PTHREAD_COND_INITIALIZER,
    .cv_space = PTHREAD_COND_INITIALIZER
};

static void blk_unref(flick_blocking_call_t *c) {
    if (__atomic_sub_fetch(&c->refs, 1, __ATOMIC_ACQ_REL) == 0) {
        if (c->drop_ctx != NULL) c->drop_ctx(c->ctx);
        pthread_cond_destroy(&c->cv);
        pthread_mutex_destroy(&c->mu);
        free(c);
    }
}

static void *blk_worker_main(void *raw) {
    (void)raw;
    for (;;) {
        pthread_mutex_lock(&g_blk.mu);
        while (g_blk.count == 0u && !g_blk.stop) {
            pthread_cond_wait(&g_blk.cv_work, &g_blk.mu);
        }
        if (g_blk.count == 0u && g_blk.stop) {
            pthread_mutex_unlock(&g_blk.mu);
            flick_rc_pool_drain();
            return NULL;
        }
        flick_blocking_call_t *c = g_blk.ring[g_blk.head];
        g_blk.head = (g_blk.head + 1u) & BLK_QUEUE_MASK;
        g_blk.count -= 1u;
        g_blk.active += 1u;
        pthread_cond_signal(&g_blk.cv_space);
        pthread_mutex_unlock(&g_blk.mu);

        c->fn(c->ctx);
        pthread_mutex_lock(&c->mu);
        c->done = 1;
        pthread_cond_broadcast(&c->cv);
        pthread_mutex_unlock(&c->mu);

        pthread_mutex_lock(&g_blk.mu);
        if (g_blk.active > 0u) g_blk.active -= 1u;
        g_blk.completed += 1u;
        pthread_mutex_unlock(&g_blk.mu);
        blk_unref(c);
    }
}

static void blk_atexit(void) { flick_async_shutdown(); }

static void blk_ensure(void) {
    if (__builtin_expect(__atomic_load_n(&g_blk.started, __ATOMIC_ACQUIRE) != 0, 1)) return;
    pthread_mutex_lock(&g_blk.mu);
    if (!g_blk.started) {
        uint32_t nw = 4u;
        const char *env = getenv("FLICK_BLOCKING_MAX_WORKERS");
        if (env != NULL && env[0] != '\0') {
            long v = strtol(env, NULL, 10);
            if (v >= 1 && v <= (long)BLK_MAX_WORKERS) nw = (uint32_t)v;
        }
        g_blk.stop = 0;
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        (void)pthread_attr_setstacksize(&attr, (size_t)(256u * 1024u));
        for (uint32_t i = 0u; i < nw; ++i) {
            if (pthread_create(&g_blk.tids[i], &attr, blk_worker_main, NULL) == 0) g_blk.nw += 1u;
        }
        pthread_attr_destroy(&attr);
        (void)atexit(blk_atexit);
        __atomic_store_n(&g_blk.started, 1, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&g_blk.mu);
}

flick_blocking_call_t *flick_async_blocking_submit(
    flick_blocking_fn fn, flick_blocking_drop_fn drop_ctx, void *ctx
) {
    if (fn == NULL) return NULL;
    blk_ensure();
    flick_blocking_call_t *c = (flick_blocking_call_t *)calloc(1u, sizeof(flick_blocking_call_t));
    if (c == NULL) abort();
    pthread_mutex_init(&c->mu, NULL);
    pthread_cond_init(&c->cv, NULL);
    c->refs = 2; c->fn = fn; c->drop_ctx = drop_ctx; c->ctx = ctx;

    pthread_mutex_lock(&g_blk.mu);
    while (g_blk.count >= BLK_QUEUE_CAP && !g_blk.stop) {
        flick_par_pool_enter_blocking();
        pthread_cond_wait(&g_blk.cv_space, &g_blk.mu);
        flick_par_pool_leave_blocking();
    }
    if (g_blk.stop) {
        pthread_mutex_unlock(&g_blk.mu);
        c->refs = 1; blk_unref(c);
        return NULL;
    }
    g_blk.ring[g_blk.tail] = c;
    g_blk.tail = (g_blk.tail + 1u) & BLK_QUEUE_MASK;
    g_blk.count += 1u;
    if (g_blk.count > g_blk.peak_backlog) g_blk.peak_backlog = g_blk.count;
    pthread_cond_signal(&g_blk.cv_work);
    pthread_mutex_unlock(&g_blk.mu);
    return c;
}

int32_t flick_async_blocking_wait(
    flick_blocking_call_t *call, double timeout_ms, volatile int32_t *cancel_flag
) {
    if (call == NULL) return FLICK_WAIT_ERROR;
    flick_par_pool_enter_blocking();
    int32_t res = FLICK_WAIT_OK;
    struct timespec dl;
    int has_dl = (timeout_ms >= 0.0);
    if (has_dl) {
        clock_gettime(CLOCK_REALTIME, &dl);
        uint64_t add_ns = (uint64_t)(timeout_ms * 1e6);
        dl.tv_sec += (time_t)(add_ns / 1000000000ull);
        dl.tv_nsec += (long)(add_ns % 1000000000ull);
        if (dl.tv_nsec >= 1000000000L) { dl.tv_sec += 1; dl.tv_nsec -= 1000000000L; }
    }
    pthread_mutex_lock(&call->mu);
    while (!call->done) {
        if (cancel_flag != NULL && __atomic_load_n(cancel_flag, __ATOMIC_ACQUIRE) != 0) {
            res = FLICK_WAIT_CANCELLED;
            pthread_mutex_lock(&g_blk.mu);
            g_blk.wait_cancelled += 1u;
            pthread_mutex_unlock(&g_blk.mu);
            break;
        }
        struct timespec step;
        clock_gettime(CLOCK_REALTIME, &step);
        step.tv_nsec += 5000000L;
        if (step.tv_nsec >= 1000000000L) { step.tv_sec += 1; step.tv_nsec -= 1000000000L; }
        if (has_dl && (step.tv_sec > dl.tv_sec || (step.tv_sec == dl.tv_sec && step.tv_nsec > dl.tv_nsec))) {
            step = dl;
        }
        int rc = pthread_cond_timedwait(&call->cv, &call->mu, &step);
        if (has_dl && rc == ETIMEDOUT) {
            struct timespec now_rt;
            clock_gettime(CLOCK_REALTIME, &now_rt);
            if (now_rt.tv_sec > dl.tv_sec || (now_rt.tv_sec == dl.tv_sec && now_rt.tv_nsec >= dl.tv_nsec)) {
                res = FLICK_WAIT_TIMEOUT;
                break;
            }
        }
    }
    pthread_mutex_unlock(&call->mu);
    flick_par_pool_leave_blocking();
    return res;
}

void flick_async_blocking_release(flick_blocking_call_t *call) {
    if (call != NULL) blk_unref(call);
}

void flick_async_fill_blocking_stats(flick_async_stats_t *out) {
    pthread_mutex_lock(&g_blk.mu);
    out->blocking_workers = g_blk.nw;
    out->blocking_active = g_blk.active;
    out->blocking_backlog = g_blk.count;
    out->blocking_peak_backlog = g_blk.peak_backlog;
    out->blocking_completed = g_blk.completed;
    out->blocking_wait_cancelled = g_blk.wait_cancelled;
    pthread_mutex_unlock(&g_blk.mu);
}

void flick_async_shutdown_blocking(void) {
    if (__atomic_load_n(&g_blk.started, __ATOMIC_ACQUIRE) == 0) return;
    pthread_mutex_lock(&g_blk.mu);
    int was_stop = g_blk.stop;
    g_blk.stop = 1;
    uint32_t nw = g_blk.nw;
    pthread_cond_broadcast(&g_blk.cv_work);
    pthread_cond_broadcast(&g_blk.cv_space);
    pthread_mutex_unlock(&g_blk.mu);
    if (!was_stop) {
        for (uint32_t i = 0u; i < nw; ++i) (void)pthread_join(g_blk.tids[i], NULL);
        g_blk.nw = 0u;
        __atomic_store_n(&g_blk.started, 0, __ATOMIC_RELEASE);
    }
}
#endif
