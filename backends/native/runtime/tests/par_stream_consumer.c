/*
 * C99 verification harness for `par_stream.c` (#2540):
 * verifies bounded concurrency (in-flight <= W), ordered & unordered streams,
 * LIFO scoped finalizers, earliest-error cancellation, burst steady-state,
 * and zero-leak Perceus RC reclamation (`live_allocations == 0`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_native_par.h"
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

void *flick_par_scope_open_detached(void);
void *flick_par_arena_make_in(void *scope_ptr, int32_t code, int32_t bytes);
void *flick_par_bpool_make(
    void *arena_ptr, int32_t spec, int32_t elem_count, int32_t slot_count, uint64_t fill_bits);
void flick_par_scope_close_detached(void *scope_ptr, void *exit_obj);
void *flick_par_bpool_acquire(void *scope_ptr, void *pool_ptr, int32_t zeroed);
void flick_par_bpool_release(void *lease_ptr);
int32_t flick_par_bpool_free(void *pool_ptr);

static int g_inflight = 0;
static int g_peak_inflight = 0;
static int g_close_log[8];
static int g_close_len = 0;

static void check(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "par_stream_consumer FAIL: %s\n", msg);
        exit(1);
    }
}

typedef struct dummy_cl {
    flick_header_t header;
    int32_t tag;
} dummy_cl_t;

static dummy_cl_t *make_cl(int32_t tag) {
    dummy_cl_t *c = (dummy_cl_t *)flick_rc_alloc((uint32_t)sizeof(dummy_cl_t), FLICK_TAG_CLOSURE, NULL);
    check(c != NULL, "alloc closure");
    c->tag = tag;
    return c;
}

static void on_close(void *cl, void *exit_ptr) {
    dummy_cl_t *c = (dummy_cl_t *)cl;
    int ok = flick_par_exit_is_success(exit_ptr) ? 1 : 0;
    check(!flick_par_exit_has_interrupts(exit_ptr), "not interrupted");
    g_close_log[g_close_len++] = c->tag * 10 + ok;
}

static uint64_t map_ok(void *cl, uint64_t elem) {
    dummy_cl_t *c = (dummy_cl_t *)cl;
    int cur = __atomic_add_fetch(&g_inflight, 1, __ATOMIC_SEQ_CST);
    int pk = __atomic_load_n(&g_peak_inflight, __ATOMIC_SEQ_CST);
    while (cur > pk && !__atomic_compare_exchange_n(&g_peak_inflight, &pk, cur, 1, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {}
    int32_t x = (int32_t)(uint32_t)elem;
    int32_t y = (x * 37 + c->tag) % 1009;
    (void)__atomic_sub_fetch(&g_inflight, 1, __ATOMIC_SEQ_CST);
    return (uint64_t)(uint32_t)y;
}

static uint64_t map_fail_at_5(void *cl, uint64_t elem) {
    dummy_cl_t *c = (dummy_cl_t *)cl;
    int32_t x = (int32_t)(uint32_t)elem;
    if (x == 5 || x == 9) {
        dummy_cl_t *err = make_cl(x);
        flick_err_throw((uint64_t)(uintptr_t)err, 1u);
    }
    return (uint64_t)(uint32_t)((x * 37 + c->tag) % 1009);
}

static int32_t pred_even(void *cl, uint64_t elem) {
    (void)cl;
    return (((int32_t)(uint32_t)elem) % 2) == 0 ? 1 : 0;
}

typedef struct pair_acc {
    int32_t checksum;
    int32_t kept;
} pair_acc_t;

static void fold_pair(void *cl, void *acc_slot, uint64_t elem) {
    (void)cl;
    pair_acc_t *a = (pair_acc_t *)acc_slot;
    int32_t y = (int32_t)(uint32_t)elem;
    a->checksum = (a->checksum * 31 + y) % 1000003;
    a->kept += 1;
}

static void scope_ok_body(void *cl, void *scope_ptr, void *out_slot) {
    dummy_cl_t *cfg = (dummy_cl_t *)cl;
    flick_par_scope_add_close(scope_ptr, on_close, make_cl(1));
    flick_par_scope_add_close(scope_ptr, on_close, make_cl(2));

    flick_par_stream_t *s = flick_par_stream_range(1, cfg->tag);
    s = flick_par_stream_map_par(s, 4, 0, map_ok, make_cl(13), 0u);
    s = flick_par_stream_filter(s, pred_even, make_cl(0));
    pair_acc_t acc = { 0, 0 };
    flick_par_stream_run_fold(s, &acc, NULL, fold_pair, make_cl(0));
    *(pair_acc_t *)out_slot = acc;
}

static void scope_fail_body(void *cl, void *scope_ptr, void *out_slot) {
    (void)cl;
    (void)out_slot;
    flick_par_scope_add_close(scope_ptr, on_close, make_cl(3));
    flick_par_stream_t *s = flick_par_stream_range(1, 64);
    s = flick_par_stream_map_par(s, 4, 0, map_fail_at_5, make_cl(29), 0u);
    pair_acc_t acc = { 0, 0 };
    flick_par_stream_run_fold(s, &acc, NULL, fold_pair, make_cl(0));
}

static void run_fail_try(void *ctx) {
    (void)ctx;
    int32_t out = 0;
    flick_par_scope_run(scope_fail_body, make_cl(0), &out);
}

typedef struct pool_cl {
    flick_header_t header;
    flick_header_t *pool;
} pool_cl_t;

static void on_close_free(void *cl, void *exit_ptr) {
    (void)exit_ptr;
    g_close_log[g_close_len++] = flick_par_bpool_free(flick_rc_retain(((pool_cl_t *)cl)->pool));
}

static void log_free(void *scope, flick_header_t *pool) {
    pool_cl_t *c = (pool_cl_t *)flick_rc_alloc((uint32_t)sizeof(pool_cl_t), FLICK_TAG_CLOSURE, NULL);
    check(c != NULL, "alloc closure");
    c->pool = pool;
    flick_par_scope_add_close(scope, on_close_free, c);
}

static flick_header_t *borrow(void *scope, flick_header_t *pool) {
    flick_header_t *lease = (flick_header_t *)flick_par_bpool_acquire(scope, flick_rc_retain(pool), 0);
    check(lease != NULL, "a free slot");
    return lease;
}

/* A scope returns what it has left after its finalizers, and notes a pool once. */
static void scopes_return_their_leases(void) {
    void *outer = flick_par_scope_open_detached();
    flick_header_t *pool = (flick_header_t *)flick_par_bpool_make(
        flick_par_arena_make_in(outer, 0, 100), 8, 1, 3, 0u);
    check(pool != NULL, "a pool of three");

    void *inner = flick_par_scope_open_detached();
    log_free(inner, pool);
    flick_rc_release(borrow(inner, pool));
    log_free(inner, pool);
    flick_rc_release(borrow(inner, pool));
    log_free(inner, pool);
    g_close_len = 0;
    flick_par_scope_close_detached(inner, NULL);
    check(g_close_len == 3 && g_close_log[0] == 1 && g_close_log[1] == 1 && g_close_log[2] == 1,
          "finalizers run before the slots go back");
    check(flick_par_bpool_free(flick_rc_retain(pool)) == 3, "every slot went back");

    uint64_t once = 0u;
    for (int turn = 0; turn < 100; ++turn) {
        inner = flick_par_scope_open_detached();
        flick_par_bpool_release(borrow(inner, pool));
        flick_par_scope_close_detached(inner, NULL);
        flick_par_bpool_release(borrow(outer, pool));
        if (turn == 0) once = flick_alloc_stats().live_allocations;
    }
    check(flick_alloc_stats().live_allocations == once, "scopes in turn add one record each");
    flick_rc_release(pool);
    flick_par_scope_close_detached(outer, NULL);
}

/* macOS does not hold a process to RLIMIT_AS. */
#ifdef __linux__
/* The program stops, and does not use tables that it did not get. */
static void pool_without_memory_for_its_tables(void) {
    pid_t child = fork();
    check(child >= 0, "fork");
    if (child == 0) {
        void *arena = flick_par_arena_make_in(flick_par_scope_open_detached(), 0, 1 << 28);
        const struct rlimit none = { 0, 0 };
        check(arena != NULL, "arena of 256 MiB");
        check(setrlimit(RLIMIT_CORE, &none) == 0 && setrlimit(RLIMIT_AS, &none) == 0, "setrlimit");
        /* `UInt8` aligned to 1 */
        (void)flick_par_bpool_make(arena, 8, 1, 1 << 23, 0u);
        _exit(0);
    }
    int status = 0;
    check(waitpid(child, &status, 0) == child, "waitpid");
    check(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT, "a pool without tables aborts");
}
#endif

int main(void) {
#ifdef __linux__
    pool_without_memory_for_its_tables();
#endif
    flick_alloc_stats_reset();
    g_close_len = 0;
    g_peak_inflight = 0;

    pair_acc_t out = { 0, 0 };
    flick_par_scope_run(scope_ok_body, make_cl(128), &out);
    check(out.checksum == 676901 && out.kept == 65, "ordered 128 stream checksum");
    check(g_peak_inflight <= 4, "bounded concurrency <= 4");
    check(g_close_len == 2 && g_close_log[0] == 21 && g_close_log[1] == 11, "LIFO close order on ok");
    check(flick_alloc_stats().live_allocations == 0u, "zero leaks after ok scope");

    g_close_len = 0;
    uint64_t err_bits = 0u;
    uint32_t err_is_ptr = 0u;
    int32_t failed = flick_err_try_call(run_fail_try, NULL, &err_bits, &err_is_ptr);
    check(failed == 1 && err_is_ptr == 1u && err_bits != 0u, "caught earliest error");
    dummy_cl_t *err_obj = (dummy_cl_t *)(uintptr_t)err_bits;
    check(err_obj->tag == 5, "deterministic earliest error == 5");
    flick_rc_release(&err_obj->header);
    check(g_close_len == 1 && g_close_log[0] == 30, "scope closed with failed exit");
    check(flick_alloc_stats().live_allocations == 0u, "zero leaks after error cancellation");

    /* Repeated bursts + high concurrency (W=16) steady-state check. */
    for (int burst = 0; burst < 8; ++burst) {
        flick_par_stream_t *s = flick_par_stream_range(1, 2000);
        s = flick_par_stream_map_par(s, 16, 1, map_ok, make_cl(13), 0u);
        pair_acc_t acc = { 0, 0 };
        flick_par_stream_run_fold(s, &acc, NULL, fold_pair, make_cl(0));
        check(acc.kept == 2000, "unordered 2000 stream kept all items");
    }
    check(flick_alloc_stats().live_allocations == 0u, "zero leaks after 8 high-concurrency bursts");

    scopes_return_their_leases();
    check(flick_alloc_stats().live_allocations == 0u, "zero leaks after scopes with leases");
    printf("par_stream_consumer: PASS\n");
    return 0;
}
