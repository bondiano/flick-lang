/*
 * C99 fault-injection & stress harness for the multicore native runtime
 * (#2567 bounded Chase-Lev pool, #2568 MT RC & one-shot cancel,
 *  #2570 scoped fibers & bounded streams, #2571 epoll reactor & blocking FFI pool).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_native_par.h"
#include "flick_par_async.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static void check(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "multicore_consumer FAIL: %s\n", msg);
        exit(1);
    }
}

static uint64_t mono_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ull + (uint64_t)(ts.tv_nsec / 1000000L);
}

static void sleep_ms_raw(int ms) {
    struct timespec ts = { ms / 1000, (long)(ms % 1000) * 1000000L };
    while (nanosleep(&ts, &ts) != 0) {}
}

/* ---- Test 1 (#2567): Deep nested fork-join with join-helping (no deadlock even at W=1) ---- */
typedef struct fib_node {
    int n;
    int64_t out;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int done;
} fib_node_t;

static void fib_job(void *raw) {
    fib_node_t *nd = (fib_node_t *)raw;
    if (nd->n <= 2) {
        nd->out = nd->n;
    } else {
        fib_node_t left = { nd->n - 1, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0 };
        fib_node_t right = { nd->n - 2, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0 };
        (void)flick_par_pool_submit(fib_job, &left);
        (void)flick_par_pool_submit(fib_job, &right);
        while (!__atomic_load_n(&left.done, __ATOMIC_ACQUIRE)) {
            if (!flick_par_pool_help_one()) {
                pthread_mutex_lock(&left.mu);
                if (!left.done) {
                    flick_par_pool_enter_blocking();
                    pthread_cond_wait(&left.cv, &left.mu);
                    flick_par_pool_leave_blocking();
                }
                pthread_mutex_unlock(&left.mu);
            }
        }
        while (!__atomic_load_n(&right.done, __ATOMIC_ACQUIRE)) {
            if (!flick_par_pool_help_one()) {
                pthread_mutex_lock(&right.mu);
                if (!right.done) {
                    flick_par_pool_enter_blocking();
                    pthread_cond_wait(&right.cv, &right.mu);
                    flick_par_pool_leave_blocking();
                }
                pthread_mutex_unlock(&right.mu);
            }
        }
        pthread_mutex_lock(&left.mu); pthread_mutex_unlock(&left.mu);
        pthread_mutex_lock(&right.mu); pthread_mutex_unlock(&right.mu);
        pthread_cond_destroy(&left.cv); pthread_mutex_destroy(&left.mu);
        pthread_cond_destroy(&right.cv); pthread_mutex_destroy(&right.mu);
        nd->out = left.out + right.out;
    }
    pthread_mutex_lock(&nd->mu);
    __atomic_store_n(&nd->done, 1, __ATOMIC_RELEASE);
    pthread_cond_broadcast(&nd->cv);
    pthread_mutex_unlock(&nd->mu);
}

static void test_nested_fork_join(uint32_t budget) {
    flick_par_pool_reset_stats();
    fib_node_t root = { 13, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0 };
    (void)flick_par_pool_submit(fib_job, &root);
    while (!__atomic_load_n(&root.done, __ATOMIC_ACQUIRE)) {
        if (!flick_par_pool_help_one()) {
            pthread_mutex_lock(&root.mu);
            if (!root.done) pthread_cond_wait(&root.cv, &root.mu);
            pthread_mutex_unlock(&root.mu);
        }
    }
    pthread_mutex_lock(&root.mu); pthread_mutex_unlock(&root.mu);
    pthread_cond_destroy(&root.cv); pthread_mutex_destroy(&root.mu);
    check(root.out == 377, "nested fork-join fib(13) == 377");
    flick_par_pool_stats_t st;
    flick_par_pool_get_stats(&st);
    check(st.configured_workers == budget, "configured worker budget matches");
    if (budget == 1u) {
        check(st.live_workers == 0u, "W=1 spawns 0 background CPU threads");
        check(st.join_helps > 0u, "W=1 executes via cooperative join-helping");
    } else {
        check(st.live_workers == budget, "multicore live workers == budget");
    }
}

/* ---- Test 2 (#2568): One-shot cancel-before-run, MT RC handoff, deep list drop on worker ---- */
typedef struct cancel_probe {
    int32_t state;
    int32_t ran;
    int32_t cancelled;
    flick_header_t *owned_box;
} cancel_probe_t;

static void probe_run(void *raw) {
    cancel_probe_t *p = (cancel_probe_t *)raw;
    if (p->owned_box != NULL) { flick_rc_release(p->owned_box); p->owned_box = NULL; }
    flick_rc_flush_tls_stats();
    (void)__atomic_add_fetch(&p->ran, 1, __ATOMIC_SEQ_CST);
}
static void probe_cancel(void *raw) {
    cancel_probe_t *p = (cancel_probe_t *)raw;
    if (p->owned_box != NULL) { flick_rc_release(p->owned_box); p->owned_box = NULL; }
    flick_rc_flush_tls_stats();
    (void)__atomic_add_fetch(&p->cancelled, 1, __ATOMIC_SEQ_CST);
}

typedef struct deep_node {
    flick_header_t header;
    struct deep_node *next;
} deep_node_t;

static void drop_deep_node(flick_header_t *h) {
    deep_node_t *n = (deep_node_t *)h;
    if (n->next != NULL) { flick_rc_release(&n->next->header); n->next = NULL; }
}

typedef struct deep_drop_job_arg {
    deep_node_t *head;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int done;
} deep_drop_job_arg_t;

static void deep_drop_job(void *raw) {
    deep_drop_job_arg_t *a = (deep_drop_job_arg_t *)raw;
    flick_rc_release(&a->head->header);
    a->head = NULL;
    flick_rc_flush_tls_stats();
    pthread_mutex_lock(&a->mu);
    a->done = 1;
    pthread_cond_broadcast(&a->cv);
    pthread_mutex_unlock(&a->mu);
}

static void test_rc_handoff_and_cancel(void) {
    flick_alloc_stats_reset();
    /* Cross-worker deep list (25,000 nodes) dropped on a worker with 512 KiB stack. */
    deep_node_t *head = NULL;
    for (int i = 0; i < 25000; ++i) {
        deep_node_t *n = (deep_node_t *)flick_rc_alloc((uint32_t)sizeof(deep_node_t), FLICK_TAG_FOREIGN, drop_deep_node);
        check(n != NULL, "alloc deep node");
        n->next = head;
        head = n;
    }
    deep_drop_job_arg_t darg = { head, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0 };
    (void)flick_par_pool_submit(deep_drop_job, &darg);
    while (!__atomic_load_n(&darg.done, __ATOMIC_ACQUIRE)) {
        if (!flick_par_pool_help_one()) {
            pthread_mutex_lock(&darg.mu);
            if (!darg.done) pthread_cond_wait(&darg.cv, &darg.mu);
            pthread_mutex_unlock(&darg.mu);
        }
    }
    check(flick_alloc_stats().live_allocations == 0u, "deep MT list drop: 0 leaks and no stack overflow");

    /* Exact-once race between cancel and run over 500 cancellable tasks. */
    enum { N = 500 };
    cancel_probe_t probes[N];
    memset(probes, 0, sizeof(probes));
    for (int i = 0; i < N; ++i) {
        probes[i].state = FLICK_TASK_PENDING;
        probes[i].owned_box = flick_rc_alloc((uint32_t)sizeof(flick_header_t), FLICK_TAG_FOREIGN, NULL);
        (void)flick_par_pool_submit_cancellable(probe_run, probe_cancel, &probes[i], &probes[i].state);
        if ((i & 1) == 0) (void)flick_par_pool_try_cancel(&probes[i].state);
    }
    for (int i = 0; i < N; ++i) {
        while (__atomic_load_n(&probes[i].ran, __ATOMIC_ACQUIRE) + __atomic_load_n(&probes[i].cancelled, __ATOMIC_ACQUIRE) == 0) {
            if (!flick_par_pool_help_one()) sleep_ms_raw(1);
        }
        int r = __atomic_load_n(&probes[i].ran, __ATOMIC_ACQUIRE);
        int c = __atomic_load_n(&probes[i].cancelled, __ATOMIC_ACQUIRE);
        check(r + c == 1, "one-shot task ran or cancelled EXACTLY once");
    }
    check(flick_alloc_stats().live_allocations == 0u, "0 leaks after 500 cancel-vs-run races");
}

/* ---- Test 3 (#2571): epoll + timerfd reactor exact-once wake/cancel/fd races ---- */
typedef struct wake_rec {
    int fires;
    int last_status;
    pthread_mutex_t mu;
    pthread_cond_t cv;
} wake_rec_t;

static void on_wake(void *ud, int32_t status, uint32_t revents) {
    (void)revents;
    wake_rec_t *w = (wake_rec_t *)ud;
    pthread_mutex_lock(&w->mu);
    w->fires += 1;
    w->last_status = status;
    pthread_cond_broadcast(&w->cv);
    pthread_mutex_unlock(&w->mu);
}

static void test_async_reactor(void) {
    /* Immediate (0ns) timer fires once. */
    wake_rec_t w0 = { 0, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER };
    uint64_t tok0 = flick_async_timer_add(0ull, on_wake, &w0);
    check(tok0 != 0u, "timer 0ns token");
    pthread_mutex_lock(&w0.mu);
    while (w0.fires == 0) pthread_cond_wait(&w0.cv, &w0.mu);
    pthread_mutex_unlock(&w0.mu);
    check(w0.fires == 1 && w0.last_status == FLICK_WAIT_OK, "0ns timer fired once with FLICK_WAIT_OK");
    /* Stale cancel after fire returns 0 and never re-fires. */
    check(flick_async_timer_cancel(tok0) == 0, "stale timer cancel returns 0");

    /* Cancel before fire (2000ms timer cancelled immediately). */
    wake_rec_t w1 = { 0, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER };
    uint64_t tok1 = flick_async_timer_add(2000000000ull, on_wake, &w1);
    check(flick_async_timer_cancel(tok1) == 1, "early timer cancel returns 1");
    check(flick_async_timer_cancel(tok1) == 0, "duplicate timer cancel returns 0");
    sleep_ms_raw(5);
    check(w1.fires == 0, "cancelled timer never fired");

    /* Tight race between short timer expiry (1ms) and cancel over 80 trials. */
    for (int i = 0; i < 80; ++i) {
        wake_rec_t wr = { 0, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER };
        uint64_t tok = flick_async_timer_add(1000000ull, on_wake, &wr);
        if ((i & 1) == 0) sleep_ms_raw(1);
        int c = flick_async_timer_cancel(tok);
        if (c == 0) {
            pthread_mutex_lock(&wr.mu);
            while (wr.fires == 0) pthread_cond_wait(&wr.cv, &wr.mu);
            pthread_mutex_unlock(&wr.mu);
            check(wr.fires == 1 && wr.last_status == FLICK_WAIT_OK, "raced timer fired exact-once");
        } else {
            sleep_ms_raw(2);
            check(wr.fires == 0, "won cancel prevented fire");
        }
    }

    /* Non-blocking fd readiness wait via pipe(). */
    int pfd[2];
    check(pipe(pfd) == 0, "pipe()");
    wake_rec_t wf = { 0, 0, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER };
    uint64_t ftok = flick_async_fd_wait(pfd[0], FLICK_IO_READ, 2000000000ull, on_wake, &wf);
    check(ftok != 0u, "fd wait token");
    char b = 'x';
    check(write(pfd[1], &b, 1u) == 1, "write pipe");
    pthread_mutex_lock(&wf.mu);
    while (wf.fires == 0) pthread_cond_wait(&wf.cv, &wf.mu);
    pthread_mutex_unlock(&wf.mu);
    check(wf.fires == 1 && wf.last_status == FLICK_WAIT_OK, "fd became readable exact-once");
    close(pfd[0]);
    close(pfd[1]);
}

/* ---- Test 4 (#2571): Blocking-FFI pool isolation + late drop after wait cancel ---- */
typedef struct block_ctx {
    int ms;
    int32_t out_val;
    int32_t *dropped;
    int32_t *completed;
} block_ctx_t;

static void slow_ffi(void *raw) {
    block_ctx_t *c = (block_ctx_t *)raw;
    sleep_ms_raw(c->ms);
    c->out_val = 42;
    (void)__atomic_add_fetch(c->completed, 1, __ATOMIC_RELEASE);
}
static void drop_block_ctx(void *raw) {
    block_ctx_t *c = (block_ctx_t *)raw;
    (void)__atomic_add_fetch(c->dropped, 1, __ATOMIC_RELEASE);
    free(c);
}

static void cpu_bump(void *raw) {
    int32_t *cnt = (int32_t *)raw;
    volatile uint64_t acc = 0u;
    for (int i = 0; i < 2000; ++i) acc += (uint64_t)i;
    (void)acc;
    (void)__atomic_add_fetch(cnt, 1, __ATOMIC_RELEASE);
}

static void test_blocking_isolation(void) {
    int32_t dropped = 0, completed = 0;
    enum { NB = 20 };
    flick_blocking_call_t *calls[NB];
    block_ctx_t *ctxs[NB];
    for (int i = 0; i < NB; ++i) {
        block_ctx_t *ctx = (block_ctx_t *)malloc(sizeof(block_ctx_t));
        check(ctx != NULL, "alloc block ctx");
        ctx->ms = 25; ctx->out_val = 0; ctx->dropped = &dropped; ctx->completed = &completed;
        ctxs[i] = ctx;
        calls[i] = flick_async_blocking_submit(slow_ffi, drop_block_ctx, ctx);
        check(calls[i] != NULL, "submit blocking call");
    }
    /* While blocking pool is saturated, CPU pool AND async timers still progress immediately! */
    uint64_t t0 = mono_ms();
    int32_t cpu_done = 0;
    for (int i = 0; i < 64; ++i) (void)flick_par_pool_submit(cpu_bump, &cpu_done);
    while (__atomic_load_n(&cpu_done, __ATOMIC_ACQUIRE) < 64) {
        if (!flick_par_pool_help_one()) sleep_ms_raw(1);
    }
    uint64_t cpu_ms = mono_ms() - t0;
    check(cpu_ms < 500u, "CPU tasks progressed while blocking pool saturated");

    /* Cancel wait on half the blocking calls early -> drop_ctx runs safely after late completion. */
    for (int i = 0; i < NB; ++i) {
        if ((i & 1) == 0) {
            volatile int32_t intr = 1;
            int32_t rc = flick_async_blocking_wait(calls[i], -1.0, &intr);
            check(rc == FLICK_WAIT_CANCELLED || rc == FLICK_WAIT_OK, "cancelled or completed wait");
        } else {
            int32_t rc = flick_async_blocking_wait(calls[i], -1.0, NULL);
            check(rc == FLICK_WAIT_OK && ctxs[i]->out_val == 42, "blocking call returned 42");
        }
        flick_async_blocking_release(calls[i]);
    }
    /* Wait for late completions to drop their contexts cleanly. */
    for (int spin = 0; spin < 200 && __atomic_load_n(&dropped, __ATOMIC_ACQUIRE) < NB; ++spin) sleep_ms_raw(5);
    check(__atomic_load_n(&dropped, __ATOMIC_ACQUIRE) == NB, "all blocking ctx dropped safely after late completion");
    flick_async_stats_t ast;
    flick_async_get_stats(&ast);
    check(ast.blocking_completed == (uint64_t)NB, "all blocking calls accounted in stats");
}

int main(void) {
    uint32_t budget = flick_par_pool_worker_budget();
    test_nested_fork_join(budget);
    test_rc_handoff_and_cancel();
    test_async_reactor();
    test_blocking_isolation();
    flick_par_pool_shutdown();
    flick_async_shutdown();
    printf("multicore_consumer: PASS (budget=%u)\n", budget);
    return 0;
}
