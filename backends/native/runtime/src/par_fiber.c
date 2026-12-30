/* POSIX scoped async fibers (`Fiber.*`) with C0-C6 closed-owner checks (`par_fiber.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_ext.h"
#include "flick_native_posix.h"
#include "flick_par_async.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

struct flick_par_fiber {
    flick_header_t header;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t done, failed, joined, interrupted, int_counted, task_state;
    uint32_t res_is_ptr, err_is_ptr;
    uint64_t res_bits, err_bits;
    double interruptor_id;
    int32_t has_interruptor_id;
    flick_par_task_fn task_fn;
    void *task_cl, *sup_cl, *svc_ctx, *memo_map, *parent_dyn, *owner_scope, *vclock;
    pthread_cond_t *wait_cv;
};

static pthread_once_t g_fib_tls_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_cur_fiber_key;
static void fib_tls_init(void) { (void)pthread_key_create(&g_cur_fiber_key, NULL); }
static void fib_tls_ensure(void) { (void)pthread_once(&g_fib_tls_once, fib_tls_init); }
static flick_par_fiber_t *cur_fiber(void) {
    fib_tls_ensure();
    return (flick_par_fiber_t *)pthread_getspecific(g_cur_fiber_key);
}

static struct timespec add_ms_deadline(double ms) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    if (ms > 0.0) {
        double secs = ms / 1000.0;
        time_t whole = (time_t)secs;
        ts.tv_sec += whole; ts.tv_nsec += (long)((secs - (double)whole) * 1e9);
        if (ts.tv_nsec >= 1000000000L) { ts.tv_sec += 1; ts.tv_nsec -= 1000000000L; }
    }
    return ts;
}

volatile int32_t flick_par_int_pending = 0;

int32_t flick_par_fiber_is_interrupted(void) {
    if (flick_par_unint_delta(0) > 0) return 0;
    flick_par_fiber_t *f = cur_fiber();
    return f != NULL && __atomic_load_n(&f->interrupted, __ATOMIC_ACQUIRE) != 0 ? 1 : 0;
}

void flick_par_check_interrupt(void) {
    if (flick_par_fiber_is_interrupted() != 0) {
        flick_err_throw(0u, FLICK_ERR_INT_BIT);
    }
}

int32_t flick_par_fiber_wait_cond_interruptible(pthread_cond_t *cv, pthread_mutex_t *mu) {
    if (flick_par_fiber_is_interrupted() != 0) return 1;
    flick_par_fiber_t *f = cur_fiber();
    if (f != NULL && flick_par_unint_delta(0) == 0) {
        __atomic_store_n(&f->wait_cv, cv, __ATOMIC_RELEASE);
        if (flick_par_fiber_is_interrupted() != 0) {
            __atomic_store_n(&f->wait_cv, (pthread_cond_t *)NULL, __ATOMIC_RELEASE);
            return 1;
        }
        struct timespec dl = add_ms_deadline(2.0);
        flick_par_pool_enter_blocking();
        (void)pthread_cond_timedwait(cv, mu, &dl);
        flick_par_pool_leave_blocking();
        __atomic_store_n(&f->wait_cv, (pthread_cond_t *)NULL, __ATOMIC_RELEASE);
        return flick_par_fiber_is_interrupted();
    }
    flick_par_pool_enter_blocking();
    (void)pthread_cond_wait(cv, mu);
    flick_par_pool_leave_blocking();
    return flick_par_fiber_is_interrupted();
}

void *flick_par_array_from_bits(
    const uint64_t *items, uint32_t len, uint32_t elem_size, uint32_t elem_kind,
    flick_elem_fn elem_drop, flick_elem_fn elem_ret, flick_elem_box_fn elem_box, flick_elem_unbox_fn elem_unbox
) {
    flick_array_t *arr = (elem_kind == (uint32_t)FLICK_ELEM_AGG_MANAGED)
        ? flick_array_new_agg(len, len, elem_size, elem_drop, elem_ret, FLICK_TAG_LIST)
        : flick_array_new(len, len, elem_size, elem_kind, FLICK_TAG_LIST);
    if (elem_box != NULL) flick_array_set_box(arr, elem_box);
    if (elem_unbox != NULL) flick_array_set_unbox(arr, elem_unbox);
    for (uint32_t i = 0u; i < len; ++i) {
        uint64_t b = items[i];
        if (elem_kind == (uint32_t)FLICK_ELEM_PTR) flick_array_store_ptr(arr, i, (flick_header_t *)(uintptr_t)b);
        else if (elem_unbox != NULL) elem_unbox(b, arr->data + (size_t)i * elem_size);
        else if (elem_size == 8u) ((uint64_t *)arr->data)[i] = b;
        else if (elem_size == 4u) ((uint32_t *)arr->data)[i] = (uint32_t)b;
        else if (elem_size == 2u) ((uint16_t *)arr->data)[i] = (uint16_t)b;
        else arr->data[i] = (uint8_t)b;
    }
    return arr;
}

void flick_par_fiber_wait_interrupt(void) {
    flick_par_fiber_t *f = cur_fiber();
    if (f != NULL) {
        pthread_mutex_lock(&f->mu);
        flick_par_pool_enter_blocking();
        while (!f->interrupted) pthread_cond_wait(&f->cv, &f->mu);
        flick_par_pool_leave_blocking();
        pthread_mutex_unlock(&f->mu);
        return;
    }
    struct timespec ts = { 1, 0 };
    for (;;) (void)nanosleep(&ts, NULL);
}

int32_t flick_par_fiber_sleep_ms(double ms) {
    if (ms <= 0.0) return flick_par_fiber_is_interrupted();
    const flick_vclock_hooks_t *vh = flick_posix_vclock_hooks();
    if (vh != NULL && vh->sleep_ms != NULL) {
        int32_t intr = 0;
        if (vh->sleep_ms(ms, &intr) != 0) return intr;
    }
    flick_par_fiber_t *f = cur_fiber();
    if (f != NULL && flick_par_unint_delta(0) == 0) {
        return flick_async_sleep_ms_interruptible(ms, &f->interrupted);
    }
    return flick_async_sleep_ms_interruptible(ms, NULL);
}

static void drop_par_fiber(flick_header_t *hdr) {
    flick_par_fiber_t *f = (flick_par_fiber_t *)hdr;
    if (!f->joined) {
        if (!f->failed && (f->res_is_ptr & 1u) != 0u && f->res_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)f->res_bits);
        } else if (f->failed && (f->err_is_ptr & 1u) != 0u && f->err_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)f->err_bits);
        }
    }
    if (f->task_cl != NULL) { flick_rc_release((flick_header_t *)f->task_cl); f->task_cl = NULL; }
    if (f->sup_cl != NULL) { flick_rc_release((flick_header_t *)f->sup_cl); f->sup_cl = NULL; }
    if (f->svc_ctx != NULL) { flick_rc_release((flick_header_t *)f->svc_ctx); f->svc_ctx = NULL; }
    if (f->memo_map != NULL) { flick_rc_release((flick_header_t *)f->memo_map); f->memo_map = NULL; }
    if (f->vclock != NULL) {
        const flick_vclock_hooks_t *vh = flick_posix_vclock_hooks();
        if (vh != NULL && vh->release_ref != NULL) vh->release_ref(f->vclock);
        f->vclock = NULL;
    }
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

typedef struct sup_call_ctx {
    void *sup_cl;
    void *fail_obj;
} sup_call_ctx_t;

static void sup_call_tramp(void *raw) {
    sup_call_ctx_t *sc = (sup_call_ctx_t *)raw;
    typedef int32_t (*sup_fn_t)(void *, void *);
    const uint8_t *base = (const uint8_t *)sc->sup_cl;
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
    sup_fn_t fn = *(sup_fn_t const *)(base + off);
    (void)fn(sc->sup_cl, sc->fail_obj);
}

static void notify_supervisor(void *sup_cl, uint64_t ebits, uint32_t eptr) {
    if (sup_cl == NULL) return;
    if ((eptr & 1u) != 0u && ebits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)ebits);
    sup_call_ctx_t sctx = { sup_cl, flick_par_cause_from_thrown(ebits, eptr) };
    uint64_t seb = 0u; uint32_t sep = 0u;
    if (flick_err_try_call(sup_call_tramp, &sctx, &seb, &sep) != 0) {
        (void)fputs("error: a supervisor failed\n", stderr);
        (void)flick_err_report_uncaught(seb, sep);
        flick_posix_mark_bg_defect();
    }
}

static void fiber_worker_job(void *raw) {
    flick_par_fiber_t *f = (flick_par_fiber_t *)raw;
    fib_tls_ensure();
    const flick_vclock_hooks_t *vh = flick_posix_vclock_hooks();
    void *prev_vc = (f->vclock != NULL && vh != NULL && vh->swap_cur != NULL) ? vh->swap_cur(f->vclock) : NULL;
    void *prev_f = pthread_getspecific(g_cur_fiber_key);
    void *prev_sc = flick_par_scope_swap(f->owner_scope);
    (void)pthread_setspecific(g_cur_fiber_key, f);
    fiber_run_ctx_t ctx = { f->task_fn, f->task_cl, 0u };
    uint64_t ebits = 0u; uint32_t eptr = 0u;
    int32_t failed = flick_dyn_try_run_inherited(f->parent_dyn, f->svc_ctx, f->memo_map, fiber_run_tramp, &ctx, &ebits, &eptr);
    (void)pthread_setspecific(g_cur_fiber_key, prev_f);
    (void)flick_par_scope_swap(prev_sc);
    if (f->vclock != NULL && vh != NULL) {
        if (vh->swap_cur != NULL) (void)vh->swap_cur(prev_vc);
        if (vh->running_delta != NULL) vh->running_delta(f->vclock, -1);
    }
    if (f->task_cl != NULL) { flick_rc_release((flick_header_t *)f->task_cl); f->task_cl = NULL; }
    if (failed != 0) notify_supervisor(f->sup_cl, ebits, eptr);
    flick_rc_flush_tls_stats();
    pthread_mutex_lock(&f->mu);
    f->failed = failed;
    if (failed) { f->err_bits = ebits; f->err_is_ptr = eptr; } else { f->res_bits = ctx.out_bits; }
    __atomic_store_n(&f->done, 1, __ATOMIC_RELEASE);
    if (f->int_counted) { f->int_counted = 0; (void)__atomic_sub_fetch(&flick_par_int_pending, 1, __ATOMIC_SEQ_CST); }
    pthread_cond_broadcast(&f->cv);
    pthread_mutex_unlock(&f->mu);
    flick_rc_release(&f->header);
}

static void fiber_wait_done_locked(flick_par_fiber_t *f) {
    while (!__atomic_load_n(&f->done, __ATOMIC_ACQUIRE)) {
        pthread_mutex_unlock(&f->mu);
        if (flick_par_pool_help_one()) { pthread_mutex_lock(&f->mu); continue; }
        struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
        uint64_t end_ns = (uint64_t)t0.tv_sec * 1000000000ull + (uint64_t)t0.tv_nsec + 250000ull;
        for (uint32_t sp = 0u; !__atomic_load_n(&f->done, __ATOMIC_ACQUIRE); ++sp) {
            if ((sp & 63u) == 63u) {
                if (flick_par_pool_help_one()) break;
                clock_gettime(CLOCK_MONOTONIC, &t1);
                if ((uint64_t)t1.tv_sec * 1000000000ull + (uint64_t)t1.tv_nsec >= end_ns) break;
            }
#if defined(__x86_64__) || defined(__i386__)
            __builtin_ia32_pause(); __builtin_ia32_pause(); __builtin_ia32_pause(); __builtin_ia32_pause();
#endif
        }
        pthread_mutex_lock(&f->mu);
        if (__atomic_load_n(&f->done, __ATOMIC_ACQUIRE)) break;
        flick_par_pool_enter_blocking();
        pthread_cond_wait(&f->cv, &f->mu);
        flick_par_pool_leave_blocking();
    }
}

static void mark_fiber_interrupted_locked(flick_par_fiber_t *f) {
    __atomic_store_n(&f->interrupted, 1, __ATOMIC_RELEASE);
    if (!f->done && !f->int_counted) {
        f->int_counted = 1;
        (void)__atomic_add_fetch(&flick_par_int_pending, 1, __ATOMIC_SEQ_CST);
    }
    pthread_cond_broadcast(&f->cv);
    pthread_cond_t *wcv = __atomic_load_n(&f->wait_cv, __ATOMIC_ACQUIRE);
    if (wcv != NULL) pthread_cond_broadcast(wcv);
    if (f->vclock != NULL) {
        const flick_vclock_hooks_t *vh = flick_posix_vclock_hooks();
        if (vh != NULL && vh->wake_all != NULL) vh->wake_all(f->vclock);
    }
}

static void fiber_scope_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    flick_par_fiber_t *f = (flick_par_fiber_t *)cl_ptr;
    if (f == NULL) return;
    pthread_mutex_lock(&f->mu);
    mark_fiber_interrupted_locked(f);
    fiber_wait_done_locked(f);
    pthread_mutex_unlock(&f->mu);
}

flick_par_fiber_t *flick_par_fiber_spawn(
    void *scope_ptr, void *sup_cl, flick_par_task_fn task_fn, void *task_cl, uint32_t res_is_ptr
) {
    flick_rc_enable_mt();
    flick_par_fiber_t *f = (flick_par_fiber_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_fiber_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_fiber);
    if (f == NULL) abort();
    pthread_mutex_init(&f->mu, NULL); pthread_cond_init(&f->cv, NULL);
    f->done = 0; f->failed = 0; f->joined = 0; f->interrupted = 0; f->int_counted = 0;
    f->task_state = FLICK_TASK_PENDING;
    f->res_is_ptr = res_is_ptr; f->err_is_ptr = 0u; f->res_bits = 0u; f->err_bits = 0u;
    f->interruptor_id = 0.0; f->has_interruptor_id = 0; f->wait_cv = NULL;
    f->task_fn = task_fn; f->task_cl = task_cl; f->sup_cl = sup_cl;
    f->svc_ctx = flick_dyn_snapshot_services();
    f->memo_map = flick_dyn_current_memo();
    f->parent_dyn = (scope_ptr == NULL) ? flick_dyn_top_get() : NULL;
    f->owner_scope = scope_ptr != NULL ? scope_ptr : flick_par_scope_current();
    const flick_vclock_hooks_t *vh = flick_posix_vclock_hooks();
    f->vclock = (vh != NULL && vh->capture_cur != NULL) ? vh->capture_cur() : NULL;
    if (f->vclock != NULL && vh->running_delta != NULL) vh->running_delta(f->vclock, 1);
    (void)flick_rc_retain(&f->header);
    if (scope_ptr != NULL) {
        if (!flick_par_scope_add_child(scope_ptr, fiber_scope_close, f)) {
            if (f->vclock != NULL && vh->running_delta != NULL) vh->running_delta(f->vclock, -1);
            flick_rc_release(&f->header);
            flick_effect_die(flick_utf16_from_ascii("cannot spawn on a closing or closed owner", 41u));
        }
    } else {
        flick_par_scope_add_close(NULL, fiber_scope_close, f);
    }
    (void)flick_rc_retain(&f->header);
    (void)flick_par_pool_submit(fiber_worker_job, f);
    return f;
}

int32_t flick_par_fiber_timed_join(void *fiber, double ms, uint64_t *out_bits) {
    flick_par_fiber_t *f = (flick_par_fiber_t *)fiber;
    if (f == NULL) return 0;
    pthread_mutex_lock(&f->mu);
    if (ms < 0.0) {
        fiber_wait_done_locked(f);
    } else {
        struct timespec dl = add_ms_deadline(ms);
        flick_par_pool_enter_blocking();
        while (!f->done) {
            if (pthread_cond_timedwait(&f->cv, &f->mu, &dl) == ETIMEDOUT) {
                flick_par_pool_leave_blocking();
                pthread_mutex_unlock(&f->mu);
                return 1;
            }
        }
        flick_par_pool_leave_blocking();
    }
    if (f->failed) { pthread_mutex_unlock(&f->mu); return -1; }
    uint64_t rb = f->res_bits; uint32_t rp = f->res_is_ptr;
    if (!f->joined) f->joined = 1;
    else if ((rp & 1u) != 0u && rb != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)rb);
    pthread_mutex_unlock(&f->mu);
    if (out_bits != NULL) *out_bits = rb;
    return 0;
}

static void fiber_join_extract(
    flick_par_fiber_t *f, int32_t *failed_out, uint64_t *rb_out, uint32_t *rp_out,
    uint64_t *eb_out, uint32_t *ep_out, int32_t *has_fid_out, double *fid_out
) {
    const flick_vclock_hooks_t *vh = flick_posix_vclock_hooks();
    void *cur_vc = (vh != NULL && vh->capture_cur != NULL) ? vh->capture_cur() : NULL;
    pthread_mutex_lock(&f->mu);
    int parked = (!f->done && cur_vc != NULL);
    if (parked && vh->running_delta != NULL) vh->running_delta(cur_vc, -1);
    fiber_wait_done_locked(f);
    if (parked && vh->running_delta != NULL) vh->running_delta(cur_vc, 1);
    if (cur_vc != NULL && vh->release_ref != NULL) vh->release_ref(cur_vc);
    int32_t failed = f->failed;
    uint64_t rb = f->res_bits, eb = f->err_bits; uint32_t rp = f->res_is_ptr, ep = f->err_is_ptr;
    if (has_fid_out) *has_fid_out = f->has_interruptor_id;
    if (fid_out) *fid_out = f->interruptor_id;
    if (!f->joined) f->joined = 1;
    else if (!failed && (rp & 1u) != 0u && rb != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)rb);
    else if (failed && (ep & 1u) != 0u && eb != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)eb);
    pthread_mutex_unlock(&f->mu);
    flick_rc_release(&f->header);
    *failed_out = failed; *rb_out = rb; *rp_out = rp; *eb_out = eb; *ep_out = ep;
}

uint64_t flick_par_fiber_join(flick_par_fiber_t *f) {
    if (f == NULL) return 0u;
    int32_t failed = 0; uint64_t rb = 0u, eb = 0u; uint32_t rp = 0u, ep = 0u;
    fiber_join_extract(f, &failed, &rb, &rp, &eb, &ep, NULL, NULL);
    if (failed) flick_err_throw(eb, ep);
    return rb;
}

void flick_par_fiber_interrupt(flick_par_fiber_t *f) { flick_par_fiber_interrupt_as(f, 0, 0.0); }

void flick_par_fiber_interrupt_as(flick_par_fiber_t *f, int32_t has_fid, double fid) {
    if (f == NULL) return;
    pthread_mutex_lock(&f->mu);
    if (has_fid && !f->has_interruptor_id) { f->has_interruptor_id = 1; f->interruptor_id = fid; }
    mark_fiber_interrupted_locked(f);
    fiber_wait_done_locked(f);
    pthread_mutex_unlock(&f->mu);
    flick_rc_release(&f->header);
}

void *flick_par_fiber_await(flick_par_fiber_t *f) {
    if (f == NULL) return flick_par_exit_static(0);
    int32_t failed = 0, has_fid = 0; uint64_t rb = 0u, eb = 0u; uint32_t rp = 0u, ep = 0u; double fid = 0.0;
    fiber_join_extract(f, &failed, &rb, &rp, &eb, &ep, &has_fid, &fid);
    if (!failed) return flick_par_exit_new(0, rb, rp);
    if ((ep & FLICK_ERR_INT_BIT) != 0u && has_fid) return flick_par_cause_interrupt(1, fid);
    return flick_par_cause_from_thrown(eb, ep);
}

void *flick_par_fiber_await_all(void *fibers_raw) {
    flick_array_t *in = (flick_array_t *)fibers_raw;
    uint32_t n = in != NULL ? in->len : 0u;
    flick_array_t *out = flick_array_new(n, n, (uint32_t)sizeof(void *), (uint32_t)FLICK_ELEM_PTR, FLICK_TAG_LIST);
    for (uint32_t i = 0u; i < n; ++i) {
        flick_par_fiber_t *f = (flick_par_fiber_t *)flick_array_load_ptr_retained(in, i);
        void *ex = flick_par_fiber_await(f);
        flick_array_store_ptr(out, i, (flick_header_t *)ex);
    }
    if (in != NULL) flick_rc_release(&in->header);
    return out;
}

void *flick_par_fiber_join_all(
    void *fibers_raw, uint32_t elem_size, uint32_t elem_kind,
    void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox
) {
    flick_array_t *in = (flick_array_t *)fibers_raw;
    uint32_t n = in != NULL ? in->len : 0u, done = 0u;
    uint64_t *vals = n > 0u ? (uint64_t *)malloc((size_t)n * sizeof(uint64_t)) : NULL;
    if (n > 0u && vals == NULL) abort();
    int32_t failed = 0; uint64_t eb = 0u; uint32_t ef = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        fiber_run_ctx_t ctx = { (flick_par_task_fn)flick_par_fiber_join, flick_array_load_ptr_retained(in, i), 0u };
        if ((failed = flick_err_try_call(fiber_run_tramp, &ctx, &eb, &ef)) != 0) break;
        vals[done++] = ctx.out_bits;
    }
    if (in != NULL) flick_rc_release(&in->header);
    if (failed != 0) {
        if (elem_kind != (uint32_t)FLICK_ELEM_SCALAR) for (uint32_t j = 0u; j < done; ++j) if (vals[j]) flick_rc_release((flick_header_t *)(uintptr_t)vals[j]);
        free(vals); flick_err_throw(eb, ef);
    }
    void *out = flick_par_array_from_bits(vals, n, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    free(vals); return out;
}

void flick_par_fiber_interrupt_all(void *fibers_raw, int32_t has_fid, double fid) {
    flick_array_t *in = (flick_array_t *)fibers_raw;
    uint32_t n = in != NULL ? in->len : 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_par_fiber_t *f = (flick_par_fiber_t *)flick_array_load_ptr_retained(in, i);
        if (f != NULL) {
            pthread_mutex_lock(&f->mu);
            if (has_fid && !f->has_interruptor_id) { f->has_interruptor_id = 1; f->interruptor_id = fid; }
            mark_fiber_interrupted_locked(f);
            pthread_mutex_unlock(&f->mu);
            flick_rc_release(&f->header);
        }
    }
    for (uint32_t i = 0u; i < n; ++i) {
        flick_par_fiber_t *f = (flick_par_fiber_t *)flick_array_load_ptr_retained(in, i);
        if (f != NULL) {
            pthread_mutex_lock(&f->mu); fiber_wait_done_locked(f); pthread_mutex_unlock(&f->mu);
            flick_rc_release(&f->header);
        }
    }
    if (in != NULL) flick_rc_release(&in->header);
}
#endif
