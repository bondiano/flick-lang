/* Bounded Chase-Lev work-stealing CPU pool with join-helping & blocking handoff (`#2567`, `#2568`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

enum {
    WS_DEQUE_CAP = 1024u, WS_DEQUE_MASK = WS_DEQUE_CAP - 1u,
    WS_GLOBAL_CAP = 4096u, WS_GLOBAL_MASK = WS_GLOBAL_CAP - 1u,
    WS_MAX_WORKERS = 64u, WS_MAX_SPARES = 64u, WS_SPIN_NS = 350000, WS_MAX_HELP = 16
};

#define ALOAD(p, m) __atomic_load_n((p), (m))
#define ASTORE(p, v, m) __atomic_store_n((p), (v), (m))
#define AADD(p, v, m) __atomic_add_fetch((p), (v), (m))
#define ASUB(p, v, m) __atomic_sub_fetch((p), (v), (m))
#define ACAS(p, e, d, w, s, f) __atomic_compare_exchange_n((p), (e), (d), (w), (s), (f))
#define LOCK() pthread_mutex_lock(&P.mu)
#define UNLOCK() pthread_mutex_unlock(&P.mu)

typedef struct ws_task { flick_pool_job_fn fn, cancel_fn; void *arg; int32_t *state_cell; } ws_task_t;
typedef struct ws_deque { int64_t top; char p0[56]; int64_t bottom; char p1[56]; ws_task_t slots[WS_DEQUE_CAP]; } ws_deque_t;
typedef struct ws_worker { uint32_t idx, rng; pthread_t tid; int started; ws_deque_t deque; } ws_worker_t;

typedef struct ws_pool {
    pthread_mutex_t mu; pthread_cond_t cv, cv_spare;
    int initialized, shutting_down, stats_on_exit;
    uint32_t budget, live_workers, active_workers, peak_overlap;
    uint32_t idle_workers, blocking_workers, peak_blocking_workers;
    uint32_t live_spares, idle_spares, g_head, g_tail, g_count;
    ws_task_t g_ring[WS_GLOBAL_CAP];
    ws_worker_t workers[WS_MAX_WORKERS];
    pthread_t spare_tids[WS_MAX_SPARES];
    uint64_t submitted, executed, local_pops, steals, global_pops;
    uint64_t join_helps, parks, cancelled_before_run, peak_queue_depth, task_cpu_ns;
} ws_pool_t;

static ws_pool_t P = { .mu = PTHREAD_MUTEX_INITIALIZER, .cv = PTHREAD_COND_INITIALIZER, .cv_spare = PTHREAD_COND_INITIALIZER };
static __thread int32_t t_wid = -1, t_help = 0;
static __thread uint32_t t_tick = 0u;

static inline void ws_pause(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#endif
}

static uint64_t ws_mono_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static uint32_t ws_xorshift(uint32_t *s) {
    uint32_t x = *s ? *s : 2463534242u;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *s = x; return x;
}

static uint32_t detect_worker_budget(void) {
    const char *env = getenv("FLICK_MAX_WORKERS");
    if (!env || !env[0]) env = getenv("FLICK_NUM_WORKERS");
    if (env && env[0]) {
        long v = strtol(env, NULL, 10);
        if (v >= 1) return (uint32_t)(v > (long)WS_MAX_WORKERS ? (long)WS_MAX_WORKERS : v);
    }
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n < 1) n = 1;
    if (n > (long)WS_MAX_WORKERS) n = (long)WS_MAX_WORKERS;
    return (uint32_t)n;
}

static void slot_write(ws_task_t *dst, const ws_task_t *src) {
    ASTORE(&dst->fn, src->fn, __ATOMIC_RELAXED);
    ASTORE(&dst->cancel_fn, src->cancel_fn, __ATOMIC_RELAXED);
    ASTORE(&dst->arg, src->arg, __ATOMIC_RELAXED);
    ASTORE(&dst->state_cell, src->state_cell, __ATOMIC_RELAXED);
}
static ws_task_t slot_read(const ws_task_t *src) {
    ws_task_t t;
    t.fn = ALOAD(&src->fn, __ATOMIC_RELAXED);
    t.cancel_fn = ALOAD(&src->cancel_fn, __ATOMIC_RELAXED);
    t.arg = ALOAD(&src->arg, __ATOMIC_RELAXED);
    t.state_cell = ALOAD(&src->state_cell, __ATOMIC_RELAXED);
    return t;
}

static int deque_push(ws_deque_t *d, ws_task_t task) {
    int64_t b = ALOAD(&d->bottom, __ATOMIC_RELAXED), t = ALOAD(&d->top, __ATOMIC_ACQUIRE);
    if (b - t >= (int64_t)WS_DEQUE_CAP - 1) return 0;
    slot_write(&d->slots[(uint64_t)b & WS_DEQUE_MASK], &task);
    ASTORE(&d->bottom, b + 1, __ATOMIC_RELEASE);
    return 1;
}

static int deque_pop(ws_deque_t *d, ws_task_t *out) {
    int64_t b = ALOAD(&d->bottom, __ATOMIC_RELAXED) - 1;
    ASTORE(&d->bottom, b, __ATOMIC_SEQ_CST);
    int64_t t = ALOAD(&d->top, __ATOMIC_ACQUIRE);
    if (t <= b) {
        ws_task_t task = slot_read(&d->slots[(uint64_t)b & WS_DEQUE_MASK]);
        if (t == b) {
            int64_t exp = t;
            if (!ACAS(&d->top, &exp, t + 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
                ASTORE(&d->bottom, b + 1, __ATOMIC_RELAXED); return 0;
            }
            ASTORE(&d->bottom, b + 1, __ATOMIC_RELAXED);
        }
        *out = task; return 1;
    }
    ASTORE(&d->bottom, b + 1, __ATOMIC_RELAXED); return 0;
}

static int deque_steal(ws_deque_t *d, ws_task_t *out) {
    int64_t t = ALOAD(&d->top, __ATOMIC_ACQUIRE);
    int64_t b = ALOAD(&d->bottom, __ATOMIC_ACQUIRE);
    if (t >= b) return 0;
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    b = ALOAD(&d->bottom, __ATOMIC_ACQUIRE);
    if (t < b) {
        ws_task_t task = slot_read(&d->slots[(uint64_t)t & WS_DEQUE_MASK]);
        int64_t exp = t;
        if (ACAS(&d->top, &exp, t + 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) { *out = task; return 1; }
    }
    return 0;
}

static int global_push_locked(ws_task_t task) {
    uint32_t c = ALOAD(&P.g_count, __ATOMIC_RELAXED);
    if (c >= WS_GLOBAL_CAP) return 0;
    P.g_ring[P.g_tail] = task; P.g_tail = (P.g_tail + 1u) & WS_GLOBAL_MASK;
    ASTORE(&P.g_count, c + 1u, __ATOMIC_RELEASE);
    if ((uint64_t)(c + 1u) > P.peak_queue_depth) P.peak_queue_depth = (uint64_t)(c + 1u);
    return 1;
}

static int global_pop_locked(ws_task_t *out) {
    uint32_t c = ALOAD(&P.g_count, __ATOMIC_RELAXED);
    if (c == 0u) return 0;
    *out = P.g_ring[P.g_head]; P.g_head = (P.g_head + 1u) & WS_GLOBAL_MASK;
    ASTORE(&P.g_count, c - 1u, __ATOMIC_RELEASE);
    return 1;
}

static void run_one_task(const ws_task_t *t) {
    if (t->state_cell != NULL) {
        int32_t exp = FLICK_TASK_PENDING;
        if (!ACAS(t->state_cell, &exp, FLICK_TASK_CLAIMED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            if (t->cancel_fn != NULL) { t->cancel_fn(t->arg); flick_rc_flush_tls_stats(); }
            (void)AADD(&P.cancelled_before_run, 1u, __ATOMIC_RELAXED);
            return;
        }
    }
    uint32_t cur = AADD(&P.active_workers, 1u, __ATOMIC_ACQ_REL);
    uint32_t peak = ALOAD(&P.peak_overlap, __ATOMIC_RELAXED);
    while (cur > peak && !ACAS(&P.peak_overlap, &peak, cur, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
    uint64_t t0 = P.stats_on_exit ? ws_mono_ns() : 0u;
    t->fn(t->arg);
    flick_rc_flush_tls_stats();
    if (P.stats_on_exit) (void)AADD(&P.task_cpu_ns, ws_mono_ns() - t0, __ATOMIC_RELAXED);
    (void)ASUB(&P.active_workers, 1u, __ATOMIC_ACQ_REL);
    (void)AADD(&P.executed, 1u, __ATOMIC_RELAXED);
}

static int steal_any(int32_t self, uint32_t *rng, ws_task_t *out) {
    uint32_t nw = ALOAD(&P.live_workers, __ATOMIC_ACQUIRE);
    if (nw == 0u) return 0;
    uint32_t start = ws_xorshift(rng) % nw;
    for (uint32_t k = 0u; k < nw; ++k) {
        uint32_t v = (start + k) % nw;
        if ((int32_t)v == self) continue;
        if (deque_steal(&P.workers[v].deque, out)) { (void)AADD(&P.steals, 1u, __ATOMIC_RELAXED); return 1; }
    }
    return 0;
}

static int try_fetch_global(ws_task_t *out) {
    if (ALOAD(&P.g_count, __ATOMIC_RELAXED) == 0u) return 0;
    LOCK(); int ok = global_pop_locked(out); UNLOCK();
    if (ok) (void)AADD(&P.global_pops, 1u, __ATOMIC_RELAXED);
    return ok;
}

static int try_fetch_task(int32_t self, uint32_t *rng, ws_task_t *out) {
    if (((++t_tick & 31u) == 0u) && try_fetch_global(out)) return 1;
    if (self >= 0 && (uint32_t)self < WS_MAX_WORKERS && deque_pop(&P.workers[self].deque, out)) {
        (void)AADD(&P.local_pops, 1u, __ATOMIC_RELAXED); return 1;
    }
    if (try_fetch_global(out)) return 1;
    return steal_any(self, rng, out);
}

static void *ws_worker_main(void *raw) {
    ws_worker_t *w = (ws_worker_t *)raw;
    t_wid = (int32_t)w->idx;
    uint32_t rng = w->rng;
    for (;;) {
        ws_task_t task;
        int got = try_fetch_task(t_wid, &rng, &task);
        if (!got && ALOAD(&P.live_workers, __ATOMIC_RELAXED) <= 8u) {
            uint64_t deadline = ws_mono_ns() + (uint64_t)WS_SPIN_NS;
            for (uint32_t sp = 0u; !got; ++sp) {
                if (ALOAD(&P.shutting_down, __ATOMIC_RELAXED) != 0) break;
                if (ALOAD(&P.g_count, __ATOMIC_RELAXED) > 0u && try_fetch_global(&task)) { got = 1; break; }
                if ((sp & 63u) == 63u) {
                    if (try_fetch_task(t_wid, &rng, &task)) { got = 1; break; }
                    if (ws_mono_ns() >= deadline) break;
                }
                ws_pause(); ws_pause(); ws_pause(); ws_pause();
            }
        }
        if (got) { run_one_task(&task); continue; }
        LOCK();
        for (;;) {
            if (global_pop_locked(&task)) { UNLOCK(); (void)AADD(&P.global_pops, 1u, __ATOMIC_RELAXED); run_one_task(&task); break; }
            (void)AADD(&P.idle_workers, 1u, __ATOMIC_SEQ_CST);
            if (steal_any(t_wid, &rng, &task)) { (void)ASUB(&P.idle_workers, 1u, __ATOMIC_SEQ_CST); UNLOCK(); run_one_task(&task); break; }
            if (ALOAD(&P.shutting_down, __ATOMIC_ACQUIRE)) { (void)ASUB(&P.idle_workers, 1u, __ATOMIC_SEQ_CST); UNLOCK(); flick_rc_pool_drain(); t_wid = -1; return NULL; }
            P.parks += 1u;
            pthread_cond_wait(&P.cv, &P.mu);
            (void)ASUB(&P.idle_workers, 1u, __ATOMIC_SEQ_CST);
            if (global_pop_locked(&task)) { UNLOCK(); (void)AADD(&P.global_pops, 1u, __ATOMIC_RELAXED); run_one_task(&task); break; }
            if (steal_any(t_wid, &rng, &task)) { UNLOCK(); run_one_task(&task); break; }
        }
    }
}

static void *ws_spare_main(void *raw) {
    uint32_t rng = (uint32_t)(uintptr_t)raw ^ 0x9E3779B9u;
    t_wid = -2;
    for (;;) {
        ws_task_t task; int got = 0;
        LOCK();
        for (;;) {
            if (P.shutting_down && P.g_count == 0u) { UNLOCK(); flick_rc_pool_drain(); t_wid = -1; return NULL; }
            if (P.blocking_workers > 0u && global_pop_locked(&task)) { got = 1; UNLOCK(); (void)AADD(&P.global_pops, 1u, __ATOMIC_RELAXED); break; }
            if (P.blocking_workers > 0u && steal_any(-2, &rng, &task)) { got = 1; UNLOCK(); break; }
            if (P.shutting_down) { UNLOCK(); flick_rc_pool_drain(); t_wid = -1; return NULL; }
            P.idle_spares += 1u; pthread_cond_wait(&P.cv_spare, &P.mu); P.idle_spares -= 1u;
        }
        if (got) run_one_task(&task);
    }
}

static void pool_atexit(void) { flick_par_pool_shutdown(); }

static void spawn_one_worker_locked(void) {
    uint32_t bg = P.budget > 1u ? P.budget : 0u;
    uint32_t idx = ALOAD(&P.live_workers, __ATOMIC_RELAXED);
    if (P.shutting_down || idx >= bg) return;
    ws_worker_t *w = &P.workers[idx];
    w->idx = idx; w->rng = 0x12345678u + idx * 2654435761u;
    w->deque.top = 0; w->deque.bottom = 0; w->started = 0;
    pthread_attr_t attr; pthread_attr_init(&attr);
    (void)pthread_attr_setstacksize(&attr, (size_t)(512u * 1024u));
    if (pthread_create(&w->tid, &attr, ws_worker_main, w) == 0) {
        w->started = 1; (void)AADD(&P.live_workers, 1u, __ATOMIC_RELEASE);
    }
    pthread_attr_destroy(&attr);
}

static void pool_ensure_init(void) {
    if (__builtin_expect(ALOAD(&P.initialized, __ATOMIC_ACQUIRE) != 0, 1)) return;
    LOCK();
    if (!P.initialized) {
        P.budget = detect_worker_budget();
        const char *st = getenv("FLICK_PAR_STATS");
        P.stats_on_exit = (st != NULL && st[0] == '1');
        P.shutting_down = 0;
        (void)atexit(pool_atexit);
        ASTORE(&P.initialized, 1, __ATOMIC_RELEASE);
    }
    UNLOCK();
}

static void wake_or_spawn_spare_locked(void) {
    if (P.idle_spares > 0u) { pthread_cond_signal(&P.cv_spare); return; }
    if (P.live_spares < WS_MAX_SPARES && !P.shutting_down) {
        uint32_t sidx = P.live_spares;
        pthread_attr_t attr; pthread_attr_init(&attr);
        (void)pthread_attr_setstacksize(&attr, (size_t)(256u * 1024u));
        if (pthread_create(&P.spare_tids[sidx], &attr, ws_spare_main, (void *)(uintptr_t)(sidx + 1u)) == 0) P.live_spares += 1u;
        pthread_attr_destroy(&attr);
    }
}

static void maybe_wake_worker(void) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    uint32_t bg = P.budget > 1u ? P.budget : 0u;
    if (ALOAD(&P.idle_workers, __ATOMIC_SEQ_CST) > 0u) {
        LOCK(); if (ALOAD(&P.idle_workers, __ATOMIC_RELAXED) > 0u) pthread_cond_signal(&P.cv); UNLOCK();
    } else if (ALOAD(&P.live_workers, __ATOMIC_ACQUIRE) < bg) {
        LOCK();
        if (ALOAD(&P.idle_workers, __ATOMIC_RELAXED) > 0u) pthread_cond_signal(&P.cv);
        else spawn_one_worker_locked();
        UNLOCK();
    } else if (ALOAD(&P.blocking_workers, __ATOMIC_ACQUIRE) > 0u) {
        LOCK(); wake_or_spawn_spare_locked(); UNLOCK();
    }
}

uint32_t flick_par_pool_worker_budget(void) { pool_ensure_init(); return P.budget; }
int32_t flick_par_pool_current_worker_id(void) { return t_wid; }

int flick_par_pool_submit_cancellable(flick_pool_job_fn fn, flick_pool_job_fn cancel_fn, void *arg, int32_t *state_cell) {
    if (fn == NULL) return 0;
    flick_rc_enable_mt(); pool_ensure_init();
    ws_task_t task = { fn, cancel_fn, arg, state_cell };
    (void)AADD(&P.submitted, 1u, __ATOMIC_RELAXED);
    if (t_wid >= 0 && (uint32_t)t_wid < WS_MAX_WORKERS && deque_push(&P.workers[t_wid].deque, task)) { maybe_wake_worker(); return 1; }
    LOCK();
    if (P.shutting_down) { UNLOCK(); run_one_task(&task); return 1; }
    int pushed = global_push_locked(task);
    if (pushed) {
        uint32_t bg = P.budget > 1u ? P.budget : 0u;
        if (ALOAD(&P.idle_workers, __ATOMIC_RELAXED) > 0u) pthread_cond_signal(&P.cv);
        else if (ALOAD(&P.live_workers, __ATOMIC_RELAXED) < bg) spawn_one_worker_locked();
        else if (P.blocking_workers > 0u) wake_or_spawn_spare_locked();
        UNLOCK(); return 1;
    }
    UNLOCK();
    run_one_task(&task); return 1;
}

int flick_par_pool_submit(flick_pool_job_fn fn, void *arg) { return flick_par_pool_submit_cancellable(fn, NULL, arg, NULL); }

int flick_par_pool_try_cancel(int32_t *state_cell) {
    if (state_cell == NULL) return 0;
    int32_t exp = FLICK_TASK_PENDING;
    return ACAS(state_cell, &exp, FLICK_TASK_CANCELLED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE) ? 1 : 0;
}

int flick_par_pool_help_one(void) {
    if (ALOAD(&P.initialized, __ATOMIC_ACQUIRE) == 0 || t_help >= WS_MAX_HELP) return 0;
    ws_task_t task;
    uint32_t rng = (uint32_t)(uintptr_t)&task ^ (uint32_t)t_help ^ 0xA5A5A5A5u;
    if (!try_fetch_task(t_wid, &rng, &task)) return 0;
    t_help += 1; (void)AADD(&P.join_helps, 1u, __ATOMIC_RELAXED);
    run_one_task(&task); t_help -= 1; return 1;
}

void flick_par_pool_enter_blocking(void) {
    if (ALOAD(&P.initialized, __ATOMIC_ACQUIRE) == 0) return;
    if (t_wid < 0 && ALOAD(&P.live_workers, __ATOMIC_ACQUIRE) > 0u) return;
    LOCK();
    uint32_t bw = AADD(&P.blocking_workers, 1u, __ATOMIC_RELEASE);
    if (bw > P.peak_blocking_workers) P.peak_blocking_workers = bw;
    int has = (ALOAD(&P.g_count, __ATOMIC_ACQUIRE) > 0u);
    for (uint32_t i = 0u; !has && i < P.live_workers; ++i) {
        if (ALOAD(&P.workers[i].deque.top, __ATOMIC_ACQUIRE) < ALOAD(&P.workers[i].deque.bottom, __ATOMIC_ACQUIRE)) has = 1;
    }
    uint32_t bg = P.budget > 1u ? P.budget : 0u;
    if (has) {
        if (ALOAD(&P.idle_workers, __ATOMIC_RELAXED) > 0u) pthread_cond_signal(&P.cv);
        else if (ALOAD(&P.live_workers, __ATOMIC_RELAXED) < bg) spawn_one_worker_locked();
        else wake_or_spawn_spare_locked();
    }
    UNLOCK();
}

void flick_par_pool_leave_blocking(void) {
    if (ALOAD(&P.initialized, __ATOMIC_ACQUIRE) == 0) return;
    if (t_wid < 0 && ALOAD(&P.live_workers, __ATOMIC_ACQUIRE) > 0u) return;
    LOCK(); if (P.blocking_workers > 0u) (void)ASUB(&P.blocking_workers, 1u, __ATOMIC_RELEASE); UNLOCK();
}

void flick_par_pool_get_stats(flick_par_pool_stats_t *o) {
    if (o == NULL) return;
    LOCK();
    o->configured_workers = P.budget; o->live_workers = P.live_workers;
    o->active_workers = ALOAD(&P.active_workers, __ATOMIC_ACQUIRE);
    o->peak_overlap = ALOAD(&P.peak_overlap, __ATOMIC_ACQUIRE);
    o->blocking_workers = P.blocking_workers; o->peak_blocking_workers = P.peak_blocking_workers;
    o->submitted = ALOAD(&P.submitted, __ATOMIC_ACQUIRE); o->executed = ALOAD(&P.executed, __ATOMIC_ACQUIRE);
    o->local_pops = ALOAD(&P.local_pops, __ATOMIC_ACQUIRE); o->steals = ALOAD(&P.steals, __ATOMIC_ACQUIRE);
    o->global_pops = ALOAD(&P.global_pops, __ATOMIC_ACQUIRE); o->join_helps = ALOAD(&P.join_helps, __ATOMIC_ACQUIRE);
    o->parks = P.parks; o->cancelled_before_run = ALOAD(&P.cancelled_before_run, __ATOMIC_ACQUIRE);
    o->peak_queue_depth = P.peak_queue_depth; o->task_cpu_ns = ALOAD(&P.task_cpu_ns, __ATOMIC_ACQUIRE);
    UNLOCK();
}

void flick_par_pool_reset_stats(void) {
    LOCK();
    ASTORE(&P.peak_overlap, 0u, __ATOMIC_RELEASE); P.peak_blocking_workers = 0u; P.parks = 0u; P.peak_queue_depth = 0u;
    ASTORE(&P.submitted, 0u, __ATOMIC_RELEASE); ASTORE(&P.executed, 0u, __ATOMIC_RELEASE);
    ASTORE(&P.local_pops, 0u, __ATOMIC_RELEASE); ASTORE(&P.steals, 0u, __ATOMIC_RELEASE);
    ASTORE(&P.global_pops, 0u, __ATOMIC_RELEASE); ASTORE(&P.join_helps, 0u, __ATOMIC_RELEASE);
    ASTORE(&P.cancelled_before_run, 0u, __ATOMIC_RELEASE); ASTORE(&P.task_cpu_ns, 0u, __ATOMIC_RELEASE);
    UNLOCK();
}

void flick_par_pool_shutdown(void) {
    if (ALOAD(&P.initialized, __ATOMIC_ACQUIRE) == 0) return;
    LOCK();
    if (P.shutting_down) { UNLOCK(); return; }
    ASTORE(&P.shutting_down, 1, __ATOMIC_RELEASE); uint32_t nw = P.live_workers, ns = P.live_spares;
    pthread_cond_broadcast(&P.cv); pthread_cond_broadcast(&P.cv_spare);
    UNLOCK();
    for (uint32_t i = 0u; i < nw; ++i) if (P.workers[i].started) { (void)pthread_join(P.workers[i].tid, NULL); P.workers[i].started = 0; }
    for (uint32_t i = 0u; i < ns; ++i) (void)pthread_join(P.spare_tids[i], NULL);
    ws_task_t task;
    while (global_pop_locked(&task)) run_one_task(&task);
    for (uint32_t i = 0u; i < nw; ++i) while (deque_steal(&P.workers[i].deque, &task)) run_one_task(&task);
    if (P.stats_on_exit) {
        flick_par_pool_stats_t s; flick_par_pool_get_stats(&s);
        (void)fprintf(stderr, "{\"flick_par_pool\":{\"configured_workers\":%u,\"live_workers\":%u,\"peak_overlap\":%u,"
            "\"submitted\":%llu,\"executed\":%llu,\"local_pops\":%llu,\"steals\":%llu,\"global_pops\":%llu,"
            "\"join_helps\":%llu,\"parks\":%llu,\"cancelled_before_run\":%llu,\"peak_queue_depth\":%llu,\"task_cpu_ns\":%llu}}\n",
            s.configured_workers, s.live_workers, s.peak_overlap, (unsigned long long)s.submitted, (unsigned long long)s.executed,
            (unsigned long long)s.local_pops, (unsigned long long)s.steals, (unsigned long long)s.global_pops,
            (unsigned long long)s.join_helps, (unsigned long long)s.parks, (unsigned long long)s.cancelled_before_run,
            (unsigned long long)s.peak_queue_depth, (unsigned long long)s.task_cpu_ns);
    }
    P.live_workers = 0u; P.live_spares = 0u; ASTORE(&P.initialized, 0, __ATOMIC_RELEASE);
}

int flick_par_worker_spawn_one(flick_par_job_fn fn, void *arg, int allow_spawn) { (void)allow_spawn; return flick_par_pool_submit(fn, arg); }
#endif
