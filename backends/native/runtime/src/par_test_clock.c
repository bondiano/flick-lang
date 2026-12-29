/*
 * Deterministic virtual clock (`Test.clock_test`, `Test.adjust`, `Test.set_time`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_native_test.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <stdlib.h>
#include <time.h>

typedef struct vc_sleeper {
    double wake_at;
    int32_t woken;
    struct vc_sleeper *next;
} vc_sleeper_t;

typedef struct flick_vclock {
    flick_header_t header;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    pthread_mutex_t run_mu;
    double now_ms;
    int64_t wall_ns;
    uint64_t mono_ns;
    int64_t running;
    vc_sleeper_t *sleepers;
} flick_vclock_t;

static pthread_once_t g_vc_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_vc_key;
static void vc_tls_init(void) { (void)pthread_key_create(&g_vc_key, NULL); }

static flick_vclock_t *vc_current(void) {
    (void)pthread_once(&g_vc_once, vc_tls_init);
    return (flick_vclock_t *)pthread_getspecific(g_vc_key);
}

static void drop_vclock(flick_header_t *hdr) {
    flick_vclock_t *c = (flick_vclock_t *)hdr;
    pthread_cond_destroy(&c->cv);
    pthread_mutex_destroy(&c->mu);
    pthread_mutex_destroy(&c->run_mu);
}

static int32_t vc_get_millis(double *out) {
    flick_vclock_t *c = vc_current();
    if (c == NULL) return 0;
    pthread_mutex_lock(&c->mu);
    *out = c->now_ms;
    pthread_mutex_unlock(&c->mu);
    return 1;
}

static int32_t vc_get_nanos(int64_t *out) {
    flick_vclock_t *c = vc_current();
    if (c == NULL) return 0;
    pthread_mutex_lock(&c->mu);
    *out = c->wall_ns;
    pthread_mutex_unlock(&c->mu);
    return 1;
}

static int32_t vc_get_mono(uint64_t *out) {
    flick_vclock_t *c = vc_current();
    if (c == NULL) return 0;
    pthread_mutex_lock(&c->mu);
    *out = c->mono_ns;
    pthread_mutex_unlock(&c->mu);
    return 1;
}

static int32_t vc_sleep_ms(double ms, int32_t *intr_out) {
    flick_vclock_t *c = vc_current();
    if (c == NULL) return 0;
    if (ms <= 0.0) { *intr_out = flick_par_fiber_is_interrupted(); return 1; }
    pthread_mutex_lock(&c->mu);
    double target = c->now_ms + ms;
    if (target <= c->now_ms) {
        pthread_mutex_unlock(&c->mu);
        *intr_out = flick_par_fiber_is_interrupted();
        return 1;
    }
    vc_sleeper_t node = { target, 0, NULL };
    vc_sleeper_t **pp = &c->sleepers;
    while (*pp != NULL && (*pp)->wake_at <= target) pp = &(*pp)->next;
    node.next = *pp;
    *pp = &node;
    (void)__atomic_sub_fetch(&c->running, 1, __ATOMIC_SEQ_CST);
    int32_t intr = 0;
    flick_par_pool_enter_blocking();
    while (!node.woken) {
        if (flick_par_fiber_is_interrupted() != 0) { intr = 1; break; }
        pthread_cond_wait(&c->cv, &c->mu);
    }
    flick_par_pool_leave_blocking();
    if (!node.woken) {
        vc_sleeper_t **rm = &c->sleepers;
        while (*rm != NULL) {
            if (*rm == &node) { *rm = node.next; break; }
            rm = &(*rm)->next;
        }
    }
    (void)__atomic_add_fetch(&c->running, 1, __ATOMIC_SEQ_CST);
    pthread_mutex_unlock(&c->mu);
    *intr_out = intr;
    return 1;
}

static void *vc_capture_cur(void) {
    flick_vclock_t *c = vc_current();
    if (c != NULL) (void)flick_rc_retain(&c->header);
    return c;
}

static void *vc_swap_cur(void *next) {
    (void)pthread_once(&g_vc_once, vc_tls_init);
    void *prev = pthread_getspecific(g_vc_key);
    (void)pthread_setspecific(g_vc_key, next);
    return prev;
}

static void vc_running_delta(void *vc_raw, int64_t delta) {
    flick_vclock_t *c = (flick_vclock_t *)vc_raw;
    if (c != NULL) (void)__atomic_add_fetch(&c->running, delta, __ATOMIC_SEQ_CST);
}

static void vc_wake_all(void *vc_raw) {
    flick_vclock_t *c = (flick_vclock_t *)vc_raw;
    if (c == NULL) return;
    pthread_mutex_lock(&c->mu);
    pthread_cond_broadcast(&c->cv);
    pthread_mutex_unlock(&c->mu);
}

static void vc_release_ref(void *vc_raw) {
    if (vc_raw != NULL) flick_rc_release((flick_header_t *)vc_raw);
}

static const flick_vclock_hooks_t g_vc_hooks_impl = {
    vc_get_millis, vc_get_nanos, vc_get_mono, vc_sleep_ms,
    vc_capture_cur, vc_swap_cur, vc_running_delta, vc_wake_all, vc_release_ref
};

static void vc_settle(flick_vclock_t *c) {
    struct timespec start;
    clock_gettime(CLOCK_MONOTONIC, &start);
    flick_par_pool_enter_blocking();
    int quiet = 0;
    while (quiet < 4) {
        sched_yield();
        struct timespec tiny = { 0, 200000L };
        (void)nanosleep(&tiny, NULL);
        if (__atomic_load_n(&c->running, __ATOMIC_SEQ_CST) <= 1) quiet++;
        else quiet = 0;
        struct timespec now;
        clock_gettime(CLOCK_MONOTONIC, &now);
        double elapsed = (double)(now.tv_sec - start.tv_sec)
            + (double)(now.tv_nsec - start.tv_nsec) / 1e9;
        if (elapsed > 1.0) break;
    }
    flick_par_pool_leave_blocking();
}

static void vc_advance_to_locked(flick_vclock_t *c, double at) {
    double delta = at - c->now_ms;
    if (delta > 0.0 && isfinite(delta)) {
        c->mono_ns += (uint64_t)llround(delta * 1e6);
    }
    if (isfinite(at)) {
        c->wall_ns = (int64_t)llround(at * 1e6);
    }
    c->now_ms = at;
}

static void vc_step(flick_vclock_t *c, double target_ms) {
    pthread_mutex_lock(&c->run_mu);
    vc_settle(c);
    pthread_mutex_lock(&c->mu);
    while (c->sleepers != NULL && c->sleepers->wake_at <= target_ms) {
        vc_sleeper_t *s = c->sleepers;
        c->sleepers = s->next;
        vc_advance_to_locked(c, s->wake_at);
        s->woken = 1;
        pthread_cond_broadcast(&c->cv);
        pthread_mutex_unlock(&c->mu);
        vc_settle(c);
        pthread_mutex_lock(&c->mu);
    }
    vc_advance_to_locked(c, target_ms);
    pthread_mutex_unlock(&c->mu);
    pthread_mutex_unlock(&c->run_mu);
}

void flick_test_adjust(double millis) {
    flick_vclock_t *c = vc_current();
    if (c == NULL) {
        flick_effect_die(flick_utf16_from_ascii("Test.adjust requires a clock_test", 31u));
    }
    pthread_mutex_lock(&c->mu);
    double target = c->now_ms + millis;
    pthread_mutex_unlock(&c->mu);
    vc_step(c, target);
}

void flick_test_set_time(double millis) {
    flick_vclock_t *c = vc_current();
    if (c == NULL) {
        flick_effect_die(flick_utf16_from_ascii("Test.set_time requires a clock_test", 33u));
    }
    vc_step(c, millis);
}

static void vc_task_tramp(void *raw) {
    void *out = flick_dyn_call_thunk0(raw);
    if (out != NULL) flick_rc_release((flick_header_t *)out);
}

void flick_test_clock_run_task(void *task_cl) {
    flick_rc_enable_mt();
    flick_posix_register_vclock_hooks(&g_vc_hooks_impl);
    flick_vclock_t *c = (flick_vclock_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_vclock_t), FLICK_TAG_FOREIGN, drop_vclock);
    if (c == NULL) abort();
    pthread_mutex_init(&c->mu, NULL);
    pthread_cond_init(&c->cv, NULL);
    pthread_mutex_init(&c->run_mu, NULL);
    c->now_ms = 0.0; c->wall_ns = 0; c->mono_ns = 0u;
    c->running = 1; c->sleepers = NULL;
    void *prev = vc_swap_cur(c);
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(vc_task_tramp, task_cl, &eb, &ef);
    (void)vc_swap_cur(prev);
    flick_rc_release(&c->header);
    if (failed != 0) flick_err_throw(eb, ef);
}
#endif
