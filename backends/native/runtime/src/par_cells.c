/*
 * POSIX Lazy cells, runtime scoped Arenas, and ScopedRef cells for `flick/native`.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void rel_if_ptr(uint64_t bits, uint32_t flags) {
    if ((flags & FLICK_ERR_PTR_BIT) != 0u && bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)bits);
    }
}

static void ret_if_ptr(uint64_t bits, uint32_t flags) {
    if ((flags & FLICK_ERR_PTR_BIT) != 0u && bits != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    }
}

typedef struct cell_thunk_ctx {
    flick_eff_thunk_fn fn;
    void *cl;
    uint64_t out;
} cell_thunk_ctx_t;

static void run_cell_thunk(void *raw) {
    cell_thunk_ctx_t *c = (cell_thunk_ctx_t *)raw;
    c->out = c->fn(c->cl);
}

/* ---------------- Lazy Cells (`Prelude.lazy_*`) ---------------- */

typedef struct flick_par_lazy {
    flick_header_t header;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t state; /* 0=PENDING, 1=RUNNING, 2=OK, 3=ERR */
    pthread_t owner_tid;
    flick_eff_thunk_fn task_fn;
    void *task_cl;
    uint64_t val_bits;
    uint32_t val_flags;
} flick_par_lazy_t;

static void drop_par_lazy(flick_header_t *hdr) {
    flick_par_lazy_t *lz = (flick_par_lazy_t *)hdr;
    if (lz->task_cl != NULL) { flick_rc_release((flick_header_t *)lz->task_cl); lz->task_cl = NULL; }
    if (lz->state == 2 || lz->state == 3) rel_if_ptr(lz->val_bits, lz->val_flags);
    pthread_cond_destroy(&lz->cv);
    pthread_mutex_destroy(&lz->mu);
}

void *flick_par_lazy_make(flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr) {
    flick_rc_enable_mt();
    flick_par_lazy_t *lz = (flick_par_lazy_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_lazy_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_lazy);
    if (lz == NULL) abort();
    pthread_mutex_init(&lz->mu, NULL);
    pthread_cond_init(&lz->cv, NULL);
    lz->state = 0;
    lz->task_fn = task_fn;
    lz->task_cl = task_cl;
    lz->val_bits = 0u;
    lz->val_flags = val_is_ptr;
    return lz;
}

void *flick_par_lazy_done(uint64_t val_bits, uint32_t val_is_ptr) {
    flick_par_lazy_t *lz = (flick_par_lazy_t *)flick_par_lazy_make(NULL, NULL, val_is_ptr);
    lz->state = 2;
    lz->val_bits = val_bits;
    lz->val_flags = val_is_ptr;
    return lz;
}

uint64_t flick_par_lazy_force(void *lazy_ptr) {
    flick_par_lazy_t *lz = (flick_par_lazy_t *)lazy_ptr;
    if (lz == NULL) return 0u;
    pthread_mutex_lock(&lz->mu);
    for (;;) {
        if (lz->state == 2) {
            uint64_t v = lz->val_bits;
            ret_if_ptr(v, lz->val_flags);
            pthread_mutex_unlock(&lz->mu);
            flick_rc_release(&lz->header);
            return v;
        }
        if (lz->state == 3) {
            uint64_t eb = lz->val_bits; uint32_t ef = lz->val_flags;
            ret_if_ptr(eb, ef);
            pthread_mutex_unlock(&lz->mu);
            flick_rc_release(&lz->header);
            flick_err_throw(eb, ef);
        }
        if (lz->state == 1) {
            if (pthread_equal(lz->owner_tid, pthread_self())) {
                flick_utf16_t *msg = flick_utf16_from_ascii("lazy value depends on itself", 28u);
                lz->state = 3;
                lz->val_bits = (uint64_t)(uintptr_t)msg;
                lz->val_flags = FLICK_ERR_PTR_BIT | FLICK_ERR_DIE_BIT;
                pthread_cond_broadcast(&lz->cv);
                continue;
            }
            flick_par_pool_enter_blocking();
            pthread_cond_wait(&lz->cv, &lz->mu);
            flick_par_pool_leave_blocking();
            continue;
        }
        lz->state = 1;
        lz->owner_tid = pthread_self();
        flick_eff_thunk_fn fn = lz->task_fn;
        void *cl = lz->task_cl;
        if (cl != NULL) (void)flick_rc_retain((flick_header_t *)cl);
        pthread_mutex_unlock(&lz->mu);

        cell_thunk_ctx_t ctx = { fn, cl, 0u };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t failed = flick_err_try_call(run_cell_thunk, &ctx, &eb, &ef);
        if (cl != NULL) flick_rc_release((flick_header_t *)cl);

        pthread_mutex_lock(&lz->mu);
        int32_t has_int = (failed != 0)
            && (((ef & (FLICK_ERR_INT_BIT | FLICK_ERR_ABORT_BIT | FLICK_ERR_ARM_FAIL_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u)
                || ((ef & FLICK_ERR_CAUSE_BIT) != 0u
                    && flick_par_exit_has_interrupts((const void *)(uintptr_t)eb)));
        if (has_int) {
            lz->state = 0;
            pthread_cond_broadcast(&lz->cv);
            pthread_mutex_unlock(&lz->mu);
            flick_rc_release(&lz->header);
            flick_err_throw(eb, ef);
        }
        if (lz->task_cl != NULL) { flick_rc_release((flick_header_t *)lz->task_cl); lz->task_cl = NULL; }
        if (failed == 0) {
            lz->state = 2;
            lz->val_bits = ctx.out;
        } else {
            lz->state = 3;
            lz->val_bits = eb;
            lz->val_flags = ef;
        }
        pthread_cond_broadcast(&lz->cv);
    }
}

/* ---------------- Runtime Scoped Arena (`Arena.*`) ---------------- */

typedef struct flick_par_arena_val {
    flick_header_t header;
    flick_par_arena_t *arena;
    uint32_t index;
} flick_par_arena_val_t;

static void arena_release_slots(flick_par_arena_t *a) {
    for (uint32_t i = 0u; i < a->len; ++i) rel_if_ptr(a->slots[i].bits, a->slots[i].is_ptr);
    free(a->slots);
    a->slots = NULL; a->len = 0u; a->cap = 0u;
    free(a->block);
    a->block = NULL;
}

static void drop_par_arena(flick_header_t *hdr) {
    flick_par_arena_t *a = (flick_par_arena_t *)hdr;
    arena_release_slots(a);
    pthread_mutex_destroy(&a->mu);
}

static void arena_scope_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    flick_par_arena_t *a = (flick_par_arena_t *)cl_ptr;
    if (a == NULL) return;
    pthread_mutex_lock(&a->mu);
    a->closed = 1;
    arena_release_slots(a);
    pthread_mutex_unlock(&a->mu);
}

static void drop_arena_val(flick_header_t *hdr) {
    flick_par_arena_val_t *v = (flick_par_arena_val_t *)hdr;
    if (v->arena != NULL) { flick_rc_release(&v->arena->header); v->arena = NULL; }
}

void *flick_par_arena_make_detached(void) {
    flick_rc_enable_mt();
    flick_par_arena_t *a = (flick_par_arena_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_arena_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_arena);
    if (a == NULL) abort();
    pthread_mutex_init(&a->mu, NULL);
    a->slots = NULL; a->len = 0u; a->cap = 0u; a->closed = 0;
    a->block = NULL; a->budget = 0; a->offset = 0; a->requests = 0;
    return a;
}

void *flick_par_arena_make(void *scope_ptr) {
    flick_par_arena_t *a = (flick_par_arena_t *)flick_par_arena_make_detached();
    (void)flick_rc_retain(&a->header);
    flick_par_scope_add_post_close(scope_ptr, arena_scope_close, a);
    return a;
}

void *flick_par_arena_alloc(void *arena_ptr, uint64_t val_bits, uint32_t val_is_ptr) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0) {
        pthread_mutex_unlock(&a->mu);
        rel_if_ptr(val_bits, val_is_ptr);
        flick_rc_release(&a->header);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    if (a->len == a->cap) {
        uint32_t ncap = a->cap == 0u ? 8u : a->cap * 2u;
        arena_slot_t *ns = (arena_slot_t *)realloc(a->slots, (size_t)ncap * sizeof(arena_slot_t));
        if (ns == NULL) abort();
        a->slots = ns; a->cap = ncap;
    }
    uint32_t idx = a->len++;
    a->slots[idx].bits = val_bits;
    a->slots[idx].is_ptr = val_is_ptr;
    pthread_mutex_unlock(&a->mu);

    flick_par_arena_val_t *vh = (flick_par_arena_val_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_arena_val_t), (uint16_t)FLICK_TAG_FOREIGN, drop_arena_val);
    if (vh == NULL) abort();
    vh->arena = a;
    vh->index = idx;
    return vh;
}

uint64_t flick_par_arena_get(void *val_handle) {
    flick_par_arena_val_t *vh = (flick_par_arena_val_t *)val_handle;
    flick_par_arena_t *a = vh->arena;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || vh->index >= a->len) {
        pthread_mutex_unlock(&a->mu);
        flick_rc_release(&vh->header);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    uint64_t bits = a->slots[vh->index].bits;
    ret_if_ptr(bits, a->slots[vh->index].is_ptr);
    pthread_mutex_unlock(&a->mu);
    flick_rc_release(&vh->header);
    return bits;
}

/* ---------------- ScopedRef (`ScopedRef.*`) ---------------- */

typedef struct flick_par_sref {
    flick_header_t header;
    pthread_mutex_t mu;
    uint64_t val_bits;
    uint32_t val_is_ptr;
    void *sub_scope;
} flick_par_sref_t;

static void drop_par_sref(flick_header_t *hdr) {
    flick_par_sref_t *sr = (flick_par_sref_t *)hdr;
    rel_if_ptr(sr->val_bits, sr->val_is_ptr);
    if (sr->sub_scope != NULL) {
        flick_par_scope_close_detached(sr->sub_scope, flick_par_exit_static(0));
        sr->sub_scope = NULL;
    }
    pthread_mutex_destroy(&sr->mu);
}

static void sref_scope_close(void *cl_ptr, void *exit_ptr) {
    flick_par_sref_t *sr = (flick_par_sref_t *)cl_ptr;
    if (sr == NULL) return;
    pthread_mutex_lock(&sr->mu);
    void *sub = sr->sub_scope;
    sr->sub_scope = NULL;
    pthread_mutex_unlock(&sr->mu);
    if (sub != NULL) flick_par_scope_close_detached(sub, exit_ptr);
}

void *flick_par_sref_make(void *scope_ptr, uint64_t val_bits, uint32_t val_is_ptr) {
    flick_rc_enable_mt();
    flick_par_sref_t *sr = (flick_par_sref_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_sref_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_sref);
    if (sr == NULL) abort();
    pthread_mutex_init(&sr->mu, NULL);
    sr->val_bits = val_bits;
    sr->val_is_ptr = val_is_ptr;
    sr->sub_scope = NULL;
    (void)flick_rc_retain(&sr->header);
    flick_par_scope_add_close(scope_ptr, sref_scope_close, sr);
    return sr;
}

static uint64_t sref_acquire_in_sub(
    flick_eff_thunk_fn acq_fn, void *acq_cl, void **sub_out
) {
    void *sub = flick_par_scope_open_detached();
    void *prev = flick_par_scope_swap(sub);
    cell_thunk_ctx_t ctx = { acq_fn, acq_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_cell_thunk, &ctx, &eb, &ef);
    (void)flick_par_scope_swap(prev);
    if (acq_cl != NULL) flick_rc_release((flick_header_t *)acq_cl);
    if (failed != 0) {
        flick_par_scope_close_detached(sub, flick_par_exit_static(1));
        flick_err_throw(eb, ef);
    }
    *sub_out = sub;
    return ctx.out;
}

void *flick_par_sref_from_acquire(
    void *scope_ptr, flick_eff_thunk_fn acq_fn, void *acq_cl, uint32_t val_is_ptr
) {
    void *sub = NULL;
    uint64_t val = sref_acquire_in_sub(acq_fn, acq_cl, &sub);
    flick_par_sref_t *sr = (flick_par_sref_t *)flick_par_sref_make(scope_ptr, val, val_is_ptr);
    sr->sub_scope = sub;
    return sr;
}

uint64_t flick_par_sref_use(void *sref_ptr, flick_eff_unary_fn use_fn, void *use_cl) {
    flick_par_sref_t *sr = (flick_par_sref_t *)sref_ptr;
    pthread_mutex_lock(&sr->mu);
    uint64_t v = sr->val_bits;
    ret_if_ptr(v, sr->val_is_ptr);
    pthread_mutex_unlock(&sr->mu);
    uint64_t out = use_fn(use_cl, v);
    if (use_cl != NULL) flick_rc_release((flick_header_t *)use_cl);
    flick_rc_release(&sr->header);
    return out;
}

void flick_par_sref_set(
    void *sref_ptr, flick_eff_thunk_fn acq_fn, void *acq_cl, uint32_t val_is_ptr
) {
    flick_par_sref_t *sr = (flick_par_sref_t *)sref_ptr;
    void *new_sub = NULL;
    uint64_t next = sref_acquire_in_sub(acq_fn, acq_cl, &new_sub);
    pthread_mutex_lock(&sr->mu);
    uint64_t old = sr->val_bits; uint32_t old_p = sr->val_is_ptr;
    void *old_sub = sr->sub_scope;
    sr->val_bits = next; sr->val_is_ptr = val_is_ptr; sr->sub_scope = new_sub;
    pthread_mutex_unlock(&sr->mu);
    if (old_sub != NULL) flick_par_scope_close_detached(old_sub, flick_par_exit_static(0));
    rel_if_ptr(old, old_p);
    flick_rc_release(&sr->header);
}

/* ---------------- One-Shot Deferred (`Deferred.*`) ---------------- */

static volatile sig_atomic_t g_shutdown_requested = 0;
static pthread_once_t g_sig_once = PTHREAD_ONCE_INIT;

static void flick_on_shutdown_signal(int sig) { (void)sig; g_shutdown_requested = 1; }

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
    if (d->done) rel_if_ptr(d->bits, d->is_ptr);
    pthread_cond_destroy(&d->cv);
    pthread_mutex_destroy(&d->mu);
}

flick_par_deferred_t *flick_par_deferred_make(void) {
    flick_rc_enable_mt();
    flick_par_deferred_t *d = (flick_par_deferred_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_deferred_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_deferred);
    if (d == NULL) abort();
    pthread_mutex_init(&d->mu, NULL);
    pthread_cond_init(&d->cv, NULL);
    d->done = 0; d->failed = 0; d->is_ptr = 0u; d->bits = 0u;
    return d;
}

static bool deferred_complete(flick_par_deferred_t *d, int32_t failed, uint64_t bits, uint32_t is_ptr) {
    if (d == NULL) return false;
    pthread_mutex_lock(&d->mu);
    if (d->done) {
        pthread_mutex_unlock(&d->mu);
        rel_if_ptr(bits, is_ptr);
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
    if (d == NULL) return 0u;
    (void)pthread_once(&g_sig_once, flick_install_shutdown_signals);
    pthread_mutex_lock(&d->mu);
    if (!d->done && !g_shutdown_requested && flick_par_fiber_is_interrupted() == 0) {
        flick_par_pool_enter_blocking();
        while (!d->done && !g_shutdown_requested && flick_par_fiber_is_interrupted() == 0) {
            struct timespec ts;
            clock_gettime(CLOCK_REALTIME, &ts);
            ts.tv_nsec += 10000000L;
            if (ts.tv_nsec >= 1000000000L) { ts.tv_sec += 1; ts.tv_nsec -= 1000000000L; }
            (void)pthread_cond_timedwait(&d->cv, &d->mu, &ts);
        }
        flick_par_pool_leave_blocking();
    }
    int32_t done = d->done, failed = d->failed;
    uint64_t bits = d->bits; uint32_t is_ptr = d->is_ptr;
    if (done) ret_if_ptr(bits, is_ptr);
    pthread_mutex_unlock(&d->mu);
    flick_rc_release(&d->header);
    if (!done) {
        if (flick_par_fiber_is_interrupted() != 0) flick_err_throw(0u, FLICK_ERR_INT_BIT);
        return 0u;
    }
    if (failed) flick_err_throw(bits, is_ptr);
    return bits;
}

#endif /* !__wasm__ */
