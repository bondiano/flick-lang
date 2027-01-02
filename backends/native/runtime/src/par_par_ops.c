/* POSIX parallel_all, parallel_exits, parallel_results, and race_first/race_success. */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct par_all_state {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    flick_array_t *tasks;
    flick_eff_thunk_fn run_fn;
    uint32_t n, next_idx, active, finished, limit, out_is_ptr;
    int32_t mode; /* 0 = fail-fast (parallel_all), 1 = exits, 2 = results_exits */
    int32_t failed;
    uint64_t err_bits;
    uint32_t err_flags;
    uint64_t *results;
    uint8_t *has_result;
    flick_par_fiber_t **fibers;
    void *scope;
} par_all_state_t;

typedef struct par_slot_arg {
    flick_header_t header;
    par_all_state_t *st;
    uint32_t idx;
    void *task_cl;
} par_slot_arg_t;

static void drop_par_slot_arg(flick_header_t *hdr) {
    par_slot_arg_t *arg = (par_slot_arg_t *)hdr;
    if (arg->task_cl != NULL) {
        flick_rc_release((flick_header_t *)arg->task_cl);
        arg->task_cl = NULL;
    }
}

typedef struct thunk_run_box {
    flick_eff_thunk_fn fn;
    void *cl;
    uint64_t out;
} thunk_run_box_t;

static void run_thunk_box(void *raw) {
    thunk_run_box_t *b = (thunk_run_box_t *)raw;
    b->out = b->fn(b->cl);
}

static uint64_t par_slot_task(void *raw) {
    par_slot_arg_t *arg = (par_slot_arg_t *)raw;
    par_all_state_t *st = arg->st;
    uint32_t idx = arg->idx;
    void *tcl = arg->task_cl;
    arg->task_cl = NULL;
    thunk_run_box_t box = { st->run_fn, tcl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_thunk_box, &box, &eb, &ef);
    if (tcl != NULL) flick_rc_release((flick_header_t *)tcl);

    pthread_mutex_lock(&st->mu);
    if (st->mode == 1) {
        void *ex = (fail == 0)
            ? flick_par_exit_new(0, box.out, st->out_is_ptr)
            : flick_par_cause_from_thrown(eb, ef);
        st->results[idx] = (uint64_t)(uintptr_t)ex;
        st->has_result[idx] = 1u;
    } else if (st->mode == 2) {
        if (fail == 0) {
            st->results[idx] = (uint64_t)(uintptr_t)flick_par_exit_new(0, box.out, st->out_is_ptr);
            st->has_result[idx] = 1u;
        } else if ((ef & (FLICK_ERR_DIE_BIT | FLICK_ERR_INT_BIT)) == 0u) {
            st->results[idx] = (uint64_t)(uintptr_t)flick_par_cause_from_thrown(eb, ef);
            st->has_result[idx] = 1u;
        } else {
            if (!st->failed) { st->err_bits = eb; st->err_flags = ef; __atomic_store_n(&st->failed, 1, __ATOMIC_RELEASE); }
            else if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) flick_rc_release((flick_header_t *)(uintptr_t)eb);
        }
    } else {
        if (fail == 0) {
            st->results[idx] = box.out;
            st->has_result[idx] = 1u;
        } else {
            if (!st->failed) { st->err_bits = eb; st->err_flags = ef; __atomic_store_n(&st->failed, 1, __ATOMIC_RELEASE); }
            else if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) flick_rc_release((flick_header_t *)(uintptr_t)eb);
        }
    }
    __atomic_store_n(&st->active, st->active - 1u, __ATOMIC_RELEASE);
    st->finished += 1u;
    pthread_cond_broadcast(&st->cv);
    pthread_mutex_unlock(&st->mu);
    return 0u;
}

static void *run_parallel_list(
    int32_t limit, void *tasks_raw, flick_eff_thunk_fn run_fn,
    uint32_t out_is_ptr, int32_t mode,
    uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret,
    void *elem_box, void *elem_unbox
) {
    flick_array_t *tasks = (flick_array_t *)tasks_raw;
    uint32_t n = tasks != NULL ? tasks->len : 0u;
    if (n == 0u) {
        if (tasks != NULL) flick_rc_release(&tasks->header);
        return flick_par_array_from_bits(NULL, 0u, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    }
    uint32_t lim = (limit > 0 && (uint32_t)limit < n) ? (uint32_t)limit : n;
    par_all_state_t st;
    pthread_mutex_init(&st.mu, NULL);
    pthread_cond_init(&st.cv, NULL);
    st.tasks = tasks; st.run_fn = run_fn; st.n = n; st.next_idx = 0u;
    st.active = 0u; st.finished = 0u; st.limit = lim; st.out_is_ptr = out_is_ptr;
    st.mode = mode; st.failed = 0; st.err_bits = 0u; st.err_flags = 0u;
    uint64_t s_res[16];
    uint8_t s_has[16];
    flick_par_fiber_t *s_fib[16];
    int heap_buf = n > 16u;
    if (!heap_buf) {
        for (uint32_t i = 0u; i < n; ++i) { s_res[i] = 0u; s_has[i] = 0u; s_fib[i] = NULL; }
        st.results = s_res; st.has_result = s_has; st.fibers = s_fib;
    } else {
        st.results = (uint64_t *)calloc(n, sizeof(uint64_t));
        st.has_result = (uint8_t *)calloc(n, sizeof(uint8_t));
        st.fibers = (flick_par_fiber_t **)calloc(n, sizeof(flick_par_fiber_t *));
        if (st.results == NULL || st.has_result == NULL || st.fibers == NULL) abort();
    }
    st.scope = flick_par_scope_open_detached();

    int32_t interrupted = 0;
    pthread_mutex_lock(&st.mu);
    for (;;) {
        while (!st.failed && !interrupted && st.next_idx < n && st.active < lim) {
            uint32_t i = st.next_idx++;
            par_slot_arg_t *arg = (par_slot_arg_t *)flick_rc_alloc(
                (uint32_t)sizeof(par_slot_arg_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_slot_arg);
            if (arg == NULL) abort();
            arg->st = &st; arg->idx = i;
            arg->task_cl = flick_array_load_ptr_retained(tasks, i);
            st.active += 1u;
            pthread_mutex_unlock(&st.mu);
            st.fibers[i] = flick_par_fiber_spawn(st.scope, NULL, par_slot_task, arg, 0u);
            pthread_mutex_lock(&st.mu);
        }
        if (st.failed || interrupted || (st.next_idx == n && st.active == 0u)) break;
        pthread_mutex_unlock(&st.mu);
        struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
        uint64_t end_ns = (uint64_t)t0.tv_sec * 1000000000ull + (uint64_t)t0.tv_nsec + 250000ull;
        for (uint32_t sp = 0u; ; ++sp) {
            if (__atomic_load_n(&st.failed, __ATOMIC_ACQUIRE) != 0
                || (__atomic_load_n(&st.active, __ATOMIC_ACQUIRE) == 0u && st.next_idx == n)) break;
            if ((sp & 63u) == 63u) {
                clock_gettime(CLOCK_MONOTONIC, &t1);
                if ((uint64_t)t1.tv_sec * 1000000000ull + (uint64_t)t1.tv_nsec >= end_ns) break;
            }
#if defined(__x86_64__) || defined(__i386__)
            __builtin_ia32_pause(); __builtin_ia32_pause(); __builtin_ia32_pause(); __builtin_ia32_pause();
#endif
        }
        pthread_mutex_lock(&st.mu);
        if (st.failed || interrupted || (st.next_idx == n && st.active == 0u)) break;
        if (flick_par_fiber_wait_cond_interruptible(&st.cv, &st.mu) != 0) interrupted = 1;
    }
    pthread_mutex_unlock(&st.mu);

    flick_par_scope_close_detached(st.scope, flick_par_exit_static(st.failed || interrupted ? 1 : 0));
    for (uint32_t i = 0u; i < n; ++i) {
        if (st.fibers[i] != NULL) flick_rc_release((flick_header_t *)st.fibers[i]);
    }
    if (heap_buf) free(st.fibers);
    flick_rc_release(&tasks->header);
    pthread_cond_destroy(&st.cv);
    pthread_mutex_destroy(&st.mu);

    if (st.failed || interrupted) {
        int res_is_ptr = (mode != 0) || (out_is_ptr != 0u);
        if (res_is_ptr) {
            for (uint32_t i = 0u; i < n; ++i) {
                if (st.has_result[i] && st.results[i] != 0u) {
                    flick_rc_release((flick_header_t *)(uintptr_t)st.results[i]);
                }
            }
        }
        if (heap_buf) { free(st.results); free(st.has_result); }
        if (interrupted && !st.failed) flick_err_throw(0u, FLICK_ERR_INT_BIT);
        flick_err_throw(st.err_bits, st.err_flags);
    }
    if (mode == 0 && out_is_ptr != 0u && elem_kind == (uint32_t)FLICK_ELEM_SCALAR && elem_unbox == NULL) {
        elem_size = (uint32_t)sizeof(void *);
        elem_kind = (uint32_t)FLICK_ELEM_PTR;
        elem_drop = NULL; elem_ret = NULL; elem_box = NULL;
    }
    void *arr = flick_par_array_from_bits(
        st.results, n, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret,
        (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    if (heap_buf) { free(st.results); free(st.has_result); }
    return arr;
}

void *flick_effect_parallel_all(
    int32_t limit, void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr,
    uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret,
    void *elem_box, void *elem_unbox
) {
    if (limit <= 0) {
        if (tasks_arr != NULL) flick_rc_release((flick_header_t *)tasks_arr);
        char msg[128];
        (void)snprintf(msg, sizeof(msg), "RangeError: parallel_all needs a positive finite integer limit, not %d", limit);
        uint32_t n = 0u; while (msg[n] != '\0') ++n;
        flick_effect_die(flick_utf16_from_ascii(msg, n));
    }
    return run_parallel_list(limit, tasks_arr, run_fn, out_is_ptr, 0, elem_size, elem_kind, elem_drop, elem_ret, elem_box, elem_unbox);
}

void *flick_effect_parallel_exits(void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr) {
    return run_parallel_list(0, tasks_arr, run_fn, out_is_ptr, 1, (uint32_t)sizeof(void *), (uint32_t)FLICK_ELEM_PTR, NULL, NULL, NULL, NULL);
}

void *flick_effect_parallel_results_exits(void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr) {
    return run_parallel_list(0, tasks_arr, run_fn, out_is_ptr, 2, (uint32_t)sizeof(void *), (uint32_t)FLICK_ELEM_PTR, NULL, NULL, NULL, NULL);
}

/* ---------------- race_first / race_success ---------------- */

typedef struct race_state {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t need_success, decided, finished;
    uint32_t out_is_ptr;
    int32_t win_failed;
    uint64_t win_bits;
    uint32_t win_flags;
    void *combined_cause;
} race_state_t;

typedef struct race_branch {
    flick_header_t header;
    race_state_t *st;
    flick_eff_thunk_fn fn;
    void *cl;
} race_branch_t;

static void drop_race_branch(flick_header_t *hdr) {
    race_branch_t *br = (race_branch_t *)hdr;
    if (br->cl != NULL) {
        flick_rc_release((flick_header_t *)br->cl);
        br->cl = NULL;
    }
}

static uint64_t race_branch_run(void *raw) {
    race_branch_t *br = (race_branch_t *)raw;
    race_state_t *st = br->st;
    void *cl = br->cl;
    br->cl = NULL;
    thunk_run_box_t box = { br->fn, cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_thunk_box, &box, &eb, &ef);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);

    pthread_mutex_lock(&st->mu);
    st->finished += 1;
    if (!st->decided && (fail == 0 || !st->need_success)) {
        st->decided = 1;
        st->win_failed = fail;
        st->win_bits = (fail == 0) ? box.out : eb;
        st->win_flags = (fail == 0) ? st->out_is_ptr : ef;
    } else if (fail != 0 && !st->decided && st->need_success) {
        void *c = flick_par_cause_from_thrown(eb, ef);
        if (st->combined_cause == NULL) { st->combined_cause = c; }
        else {
            void *merged = flick_par_cause_combine(c, st->combined_cause);
            flick_rc_release((flick_header_t *)c);
            flick_rc_release((flick_header_t *)st->combined_cause);
            st->combined_cause = merged;
        }
        if (st->finished == 2) {
            st->decided = 1;
            st->win_failed = 1;
            st->win_bits = (uint64_t)(uintptr_t)st->combined_cause;
            st->win_flags = FLICK_ERR_PTR_BIT | FLICK_ERR_CAUSE_BIT;
            st->combined_cause = NULL;
        }
    } else {
        if (fail == 0) {
            if ((st->out_is_ptr & 1u) != 0u && box.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)box.out);
        } else if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)eb);
        }
    }
    pthread_cond_broadcast(&st->cv);
    pthread_mutex_unlock(&st->mu);
    return 0u;
}

uint64_t flick_effect_race(
    flick_eff_thunk_fn fn_a, void *cl_a,
    flick_eff_thunk_fn fn_b, void *cl_b,
    uint32_t out_is_ptr, int32_t need_success
) {
    race_state_t st;
    pthread_mutex_init(&st.mu, NULL);
    pthread_cond_init(&st.cv, NULL);
    st.need_success = need_success; st.decided = 0; st.finished = 0;
    st.out_is_ptr = out_is_ptr; st.win_failed = 0; st.win_bits = 0u; st.win_flags = 0u;
    st.combined_cause = NULL;
    void *sc = flick_par_scope_open_detached();
    race_branch_t *ba = (race_branch_t *)flick_rc_alloc(
        (uint32_t)sizeof(race_branch_t), (uint16_t)FLICK_TAG_FOREIGN, drop_race_branch);
    race_branch_t *bb = (race_branch_t *)flick_rc_alloc(
        (uint32_t)sizeof(race_branch_t), (uint16_t)FLICK_TAG_FOREIGN, drop_race_branch);
    if (ba == NULL || bb == NULL) abort();
    ba->st = &st; ba->fn = fn_a; ba->cl = cl_a;
    bb->st = &st; bb->fn = fn_b; bb->cl = cl_b;
    flick_par_fiber_t *fa = flick_par_fiber_spawn(sc, NULL, race_branch_run, ba, 0u);
    flick_par_fiber_t *fb = flick_par_fiber_spawn(sc, NULL, race_branch_run, bb, 0u);

    int32_t intr = 0;
    pthread_mutex_lock(&st.mu);
    while (!st.decided && !intr) {
        if (flick_par_fiber_wait_cond_interruptible(&st.cv, &st.mu) != 0) intr = 1;
    }
    pthread_mutex_unlock(&st.mu);

    /* Interrupt AND await both branches before returning so loser finalizers complete! */
    flick_par_scope_close_detached(sc, flick_par_exit_static(intr || st.win_failed ? 1 : 0));
    flick_rc_release((flick_header_t *)fa);
    flick_rc_release((flick_header_t *)fb);
    if (st.combined_cause != NULL) flick_rc_release((flick_header_t *)st.combined_cause);
    pthread_cond_destroy(&st.cv);
    pthread_mutex_destroy(&st.mu);

    if (intr && !st.decided) flick_err_throw(0u, FLICK_ERR_INT_BIT);
    if (st.win_failed) flick_err_throw(st.win_bits, st.win_flags);
    return st.win_bits;
}

typedef struct par_pair_state {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t done, failed;
    uint32_t is_ptr[2];
    uint8_t has[2];
    uint64_t val[2];
    uint64_t err_bits;
    uint32_t err_flags;
} par_pair_state_t;

typedef struct par_pair_arg {
    flick_header_t header;
    par_pair_state_t *st;
    flick_eff_thunk_fn fn;
    void *cl;
    int idx;
} par_pair_arg_t;

static void drop_par_pair_arg(flick_header_t *hdr) {
    par_pair_arg_t *a = (par_pair_arg_t *)hdr;
    if (a->cl != NULL) { flick_rc_release((flick_header_t *)a->cl); a->cl = NULL; }
}

static uint64_t par_pair_run(void *raw) {
    par_pair_arg_t *a = (par_pair_arg_t *)raw;
    par_pair_state_t *st = a->st;
    void *cl = a->cl; a->cl = NULL;
    thunk_run_box_t box = { a->fn, cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_thunk_box, &box, &eb, &ef);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    pthread_mutex_lock(&st->mu);
    if (fail == 0) {
        st->val[a->idx] = box.out;
        st->has[a->idx] = 1u;
    } else if (!st->failed) {
        st->failed = 1; st->err_bits = eb; st->err_flags = ef;
    } else if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)eb);
    }
    st->done += 1;
    pthread_cond_broadcast(&st->cv);
    pthread_mutex_unlock(&st->mu);
    return 0u;
}

void flick_effect_parallel(
    flick_eff_thunk_fn fn_a, void *cl_a, uint32_t a_is_ptr,
    flick_eff_thunk_fn fn_b, void *cl_b, uint32_t b_is_ptr,
    uint64_t *out_a, uint64_t *out_b
) {
    flick_rc_enable_mt();
    par_pair_state_t st;
    pthread_mutex_init(&st.mu, NULL);
    pthread_cond_init(&st.cv, NULL);
    st.done = 0; st.failed = 0;
    st.is_ptr[0] = a_is_ptr; st.is_ptr[1] = b_is_ptr;
    st.has[0] = 0u; st.has[1] = 0u; st.val[0] = 0u; st.val[1] = 0u;
    st.err_bits = 0u; st.err_flags = 0u;
    void *sc = flick_par_scope_open_detached();
    par_pair_arg_t *pa = (par_pair_arg_t *)flick_rc_alloc(
        (uint32_t)sizeof(par_pair_arg_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_pair_arg);
    par_pair_arg_t *pb = (par_pair_arg_t *)flick_rc_alloc(
        (uint32_t)sizeof(par_pair_arg_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_pair_arg);
    if (pa == NULL || pb == NULL) abort();
    pa->st = &st; pa->fn = fn_a; pa->cl = cl_a; pa->idx = 0;
    pb->st = &st; pb->fn = fn_b; pb->cl = cl_b; pb->idx = 1;
    flick_par_fiber_t *fa = flick_par_fiber_spawn(sc, NULL, par_pair_run, pa, 0u);
    flick_par_fiber_t *fb = flick_par_fiber_spawn(sc, NULL, par_pair_run, pb, 0u);
    int32_t intr = 0;
    pthread_mutex_lock(&st.mu);
    while (!st.failed && !intr && st.done < 2) {
        if (flick_par_fiber_wait_cond_interruptible(&st.cv, &st.mu) != 0) intr = 1;
    }
    pthread_mutex_unlock(&st.mu);
    flick_par_scope_close_detached(sc, flick_par_exit_static(st.failed || intr ? 1 : 0));
    flick_rc_release((flick_header_t *)fa);
    flick_rc_release((flick_header_t *)fb);
    pthread_cond_destroy(&st.cv);
    pthread_mutex_destroy(&st.mu);
    if (st.failed || intr) {
        if (st.has[0] && (a_is_ptr & 1u) != 0u && st.val[0] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)st.val[0]);
        if (st.has[1] && (b_is_ptr & 1u) != 0u && st.val[1] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)st.val[1]);
        if (intr && !st.failed) flick_err_throw(0u, FLICK_ERR_INT_BIT);
        flick_err_throw(st.err_bits, st.err_flags);
    }
    *out_a = st.val[0];
    *out_b = st.val[1];
}
#endif
