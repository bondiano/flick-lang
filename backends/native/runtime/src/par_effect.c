/*
 * POSIX structured effects, resources, parallel/timeout combinators,
 * scope thunk finalizers, and debug echo for `flick/native`.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define STATIC_EXIT_HDR { 1u, (uint16_t)FLICK_TAG_FOREIGN, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_par_exit_t), 0u, NULL }
static flick_par_exit_t g_exit_ok = { STATIC_EXIT_HDR, 0, 0u, 0u, 0u, NULL, 0.0, 0, NULL };
static flick_par_exit_t g_exit_fail = { STATIC_EXIT_HDR, 1, 0u, 0u, 0u, NULL, 0.0, 0, NULL };
static flick_par_exit_t g_exit_int = { STATIC_EXIT_HDR, 2, 0u, 0u, 0u, NULL, 0.0, 0, NULL };
static flick_par_exit_t g_exit_die = { STATIC_EXIT_HDR, 3, 0u, 0u, 0u, NULL, 0.0, 0, NULL };

void *flick_par_exit_static(int32_t code) {
    if (code == 0) return &g_exit_ok;
    if (code == 2) return &g_exit_int;
    if (code == 3) return &g_exit_die;
    return &g_exit_fail;
}

static void drop_par_exit(flick_header_t *hdr) {
    flick_par_exit_t *ex = (flick_par_exit_t *)hdr;
    if ((ex->is_ptr & 1u) != 0u && ex->bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)ex->bits);
        ex->bits = 0u;
    }
    if (ex->reasons != NULL) {
        for (uint32_t i = 0u; i < ex->reason_len; ++i) {
            if (ex->reasons[i] != NULL) flick_rc_release(&ex->reasons[i]->header);
        }
        free(ex->reasons);
        ex->reasons = NULL;
        ex->reason_len = 0u;
    }
}

void *flick_par_exit_new(int32_t code, uint64_t bits, uint32_t is_ptr) {
    flick_par_exit_t *ex = (flick_par_exit_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_exit_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_exit);
    if (ex == NULL) abort();
    ex->code = code; ex->is_ptr = is_ptr & 1u; ex->bits = bits;
    ex->reason_len = 0u; ex->reasons = NULL;
    ex->fiber_id = 0.0; ex->has_fiber_id = 0; ex->frame = NULL;
    return ex;
}

static bool exit_has_reason_kind(const flick_par_exit_t *ex, int32_t kind) {
    if (ex == NULL) return false;
    if (ex->code == 5) {
        for (uint32_t i = 0u; i < ex->reason_len; ++i) {
            if (ex->reasons[i] != NULL && ex->reasons[i]->kind == kind) return true;
        }
        return false;
    }
    return ex->code == kind;
}

bool flick_par_exit_is_success(const void *p) { return p != NULL && ((const flick_par_exit_t *)p)->code == 0; }
bool flick_par_exit_has_fails(const void *p) { return exit_has_reason_kind((const flick_par_exit_t *)p, 1); }
bool flick_par_exit_has_interrupts(const void *p) { return exit_has_reason_kind((const flick_par_exit_t *)p, 2); }
bool flick_par_exit_has_dies(const void *p) { return exit_has_reason_kind((const flick_par_exit_t *)p, 3); }
int32_t flick_par_exit_code(const void *p) { return p != NULL ? ((const flick_par_exit_t *)p)->code : 1; }
uint64_t flick_par_exit_bits(const void *p) { return p != NULL ? ((const flick_par_exit_t *)p)->bits : 0u; }
uint32_t flick_par_exit_is_ptr(const void *p) { return p != NULL ? ((const flick_par_exit_t *)p)->is_ptr : 0u; }
uint64_t flick_par_exit_value_retained(const void *p) {
    if (p == NULL) return 0u;
    const flick_par_exit_t *ex = (const flick_par_exit_t *)p;
    if ((ex->is_ptr & 1u) != 0u && ex->bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)ex->bits);
    return ex->bits;
}

static int32_t is_handler_signal(uint32_t ef) {
    return (ef & (FLICK_ERR_ABORT_BIT | FLICK_ERR_ARM_FAIL_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u
        ? 1
        : 0;
}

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

typedef struct thunk_ctx {
    flick_eff_thunk_fn fn;
    void *cl;
    uint64_t out;
} thunk_ctx_t;

static void run_thunk_tramp(void *raw) {
    thunk_ctx_t *c = (thunk_ctx_t *)raw;
    c->out = c->fn(c->cl);
}

typedef struct unary_ctx {
    flick_eff_unary_fn fn;
    void *cl;
    uint64_t arg;
    uint64_t out;
} unary_ctx_t;

static void run_unary_tramp(void *raw) {
    unary_ctx_t *c = (unary_ctx_t *)raw;
    c->out = c->fn(c->cl, c->arg);
}

typedef struct release_ctx {
    flick_eff_release_fn fn;
    void *cl;
    uint64_t arg;
} release_ctx_t;

static void run_release_tramp(void *raw) {
    release_ctx_t *c = (release_ctx_t *)raw;
    c->fn(c->cl, c->arg);
}

void flick_effect_die(void *msg_utf16) {
    flick_err_throw((uint64_t)(uintptr_t)msg_utf16, FLICK_ERR_PTR_BIT | FLICK_ERR_DIE_BIT);
}

void flick_defect_ascii(const char *message) {
    flick_effect_die(flick_utf16_from_ascii(message, (uint32_t)strlen(message)));
}

void flick_effect_never(void) {
    flick_par_fiber_wait_interrupt();
    flick_err_throw(0u, FLICK_ERR_INT_BIT);
}

void flick_effect_yield_now(void) {
    if (flick_par_fiber_is_interrupted() != 0) {
        flick_err_throw(0u, FLICK_ERR_INT_BIT);
    }
    (void)sched_yield();
}

void flick_effect_sleep_ms(double ms) {
    if (flick_par_fiber_sleep_ms(ms) != 0) {
        flick_err_throw(0u, FLICK_ERR_INT_BIT);
    }
}

/* ---------------- Resource.acquire_release / bracket ---------------- */

typedef struct rel_hook_box {
    flick_header_t header;
    flick_eff_release_fn rel_fn;
    void *rel_cl;
    uint64_t val_bits;
    uint32_t val_is_ptr;
} rel_hook_box_t;

static void drop_rel_hook_box(flick_header_t *hdr) {
    rel_hook_box_t *b = (rel_hook_box_t *)hdr;
    if (b->rel_cl != NULL) { flick_rc_release((flick_header_t *)b->rel_cl); b->rel_cl = NULL; }
    rel_if_ptr(b->val_bits, b->val_is_ptr);
    b->val_bits = 0u;
}

static void rel_hook_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    rel_hook_box_t *b = (rel_hook_box_t *)cl_ptr;
    if (b == NULL || b->rel_fn == NULL) return;
    ret_if_ptr(b->val_bits, b->val_is_ptr);
    b->rel_fn(b->rel_cl, b->val_bits);
}

uint64_t flick_effect_acquire_release(
    flick_eff_thunk_fn acq_fn, void *acq_cl,
    flick_eff_release_fn rel_fn, void *rel_cl,
    uint32_t val_is_ptr
) {
    uint64_t val = acq_fn(acq_cl);
    if (acq_cl != NULL) flick_rc_release((flick_header_t *)acq_cl);
    rel_hook_box_t *box = (rel_hook_box_t *)flick_rc_alloc(
        (uint32_t)sizeof(rel_hook_box_t), (uint16_t)FLICK_TAG_FOREIGN, drop_rel_hook_box);
    if (box == NULL) abort();
    ret_if_ptr(val, val_is_ptr);
    box->rel_fn = rel_fn;
    box->rel_cl = rel_cl;
    box->val_bits = val;
    box->val_is_ptr = val_is_ptr;
    flick_par_scope_add_close(NULL, rel_hook_close, box);
    return val;
}

static void throw_body_fin_fail(uint64_t eb, uint32_t ef, uint64_t fb, uint32_t ff) {
    if (is_handler_signal(ef) && (ff & FLICK_ERR_DIE_BIT) != 0u) {
        flick_dyn_discard_signal(eb, ef);
        flick_err_throw(fb, ff);
    }
    if (is_handler_signal(ff)) {
        flick_dyn_discard_signal(fb, ff);
    } else if (!is_handler_signal(ef)) {
        void *bc = flick_par_cause_from_thrown(eb, ef);
        void *fc = flick_par_cause_from_thrown(fb, ff);
        void *joined = flick_par_cause_join_body_fin(bc, fc);
        flick_rc_release((flick_header_t *)bc);
        flick_rc_release((flick_header_t *)fc);
        flick_effect_fail_cause(joined);
    } else {
        rel_if_ptr(fb, ff);
    }
    flick_err_throw(eb, ef);
}

uint64_t flick_effect_bracket(
    flick_eff_thunk_fn acq_fn, void *acq_cl,
    flick_eff_unary_fn use_fn, void *use_cl,
    flick_eff_release_fn rel_fn, void *rel_cl,
    uint32_t val_is_ptr, uint32_t out_is_ptr
) {
    uint64_t val = acq_fn(acq_cl);
    if (acq_cl != NULL) flick_rc_release((flick_header_t *)acq_cl);
    ret_if_ptr(val, val_is_ptr);
    unary_ctx_t uctx = { use_fn, use_cl, val, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_unary_tramp, &uctx, &eb, &ef);
    if (use_cl != NULL) flick_rc_release((flick_header_t *)use_cl);
    release_ctx_t rctx = { rel_fn, rel_cl, val };
    uint64_t rb = 0u; uint32_t rf = 0u;
    int32_t rfail = flick_err_try_call(run_release_tramp, &rctx, &rb, &rf);
    if (rel_cl != NULL) flick_rc_release((flick_header_t *)rel_cl);
    if (failed != 0) {
        if (rfail != 0) throw_body_fin_fail(eb, ef, rb, rf);
        flick_err_throw(eb, ef);
    }
    if (rfail != 0) {
        rel_if_ptr(uctx.out, out_is_ptr);
        flick_err_throw(rb, rf);
    }
    return uctx.out;
}

/* ---------------- Effect.Errors combinators ---------------- */

uint64_t flick_effect_ensuring(
    flick_eff_thunk_fn fin_fn, void *fin_cl,
    flick_eff_thunk_fn task_fn, void *task_cl,
    uint32_t out_is_ptr
) {
    (void)out_is_ptr;
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    thunk_ctx_t fctx = { fin_fn, fin_cl, 0u };
    uint64_t fb = 0u; uint32_t ff = 0u;
    int32_t ffail = flick_err_try_call(run_thunk_tramp, &fctx, &fb, &ff);
    if (fin_cl != NULL) flick_rc_release((flick_header_t *)fin_cl);
    if (failed != 0) {
        if (ffail != 0) throw_body_fin_fail(eb, ef, fb, ff);
        flick_err_throw(eb, ef);
    }
    if (ffail != 0) flick_err_throw(fb, ff);
    return tctx.out;
}

uint64_t flick_effect_or_die(flick_eff_thunk_fn task_fn, void *task_cl) {
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed != 0) {
        if (!is_handler_signal(ef)) {
            if ((ef & FLICK_ERR_CAUSE_BIT) != 0u) {
                void *el = flick_par_cause_elect_mixed(eb, ef);
                flick_err_throw((uint64_t)(uintptr_t)el, FLICK_ERR_PTR_BIT | FLICK_ERR_DIE_BIT | FLICK_ERR_CAUSE_BIT);
            }
            if ((ef & (FLICK_ERR_DIE_BIT | FLICK_ERR_INT_BIT)) == 0u) {
                ef |= FLICK_ERR_DIE_BIT;
            }
        }
        flick_err_throw(eb, ef);
    }
    return tctx.out;
}

void *flick_effect_exit(flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr) {
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed == 0) return flick_par_exit_new(0, tctx.out, val_is_ptr);
    if (is_handler_signal(ef)) flick_err_throw(eb, ef);
    return flick_par_cause_from_thrown(eb, ef);
}

uint64_t flick_effect_on_error(
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl
) {
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed != 0) {
        if (is_handler_signal(ef)) {
            if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
            flick_err_throw(eb, ef);
        }
        ret_if_ptr(eb, ef);
        void *fail_obj = flick_par_cause_from_thrown(eb, ef);
        (void)cb_fn(cb_cl, (uint64_t)(uintptr_t)fail_obj);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        flick_err_throw(eb, ef);
    }
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    return tctx.out;
}

uint64_t flick_effect_on_exit(
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl,
    uint32_t val_is_ptr
) {
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    void *ex = NULL;
    if (failed == 0) {
        ret_if_ptr(tctx.out, val_is_ptr);
        ex = flick_par_exit_new(0, tctx.out, val_is_ptr);
    } else if (is_handler_signal(ef)) {
        ex = flick_par_exit_new(2, 0u, 0u);
    } else {
        ret_if_ptr(eb, ef);
        ex = flick_par_cause_from_thrown(eb, ef);
    }
    (void)cb_fn(cb_cl, (uint64_t)(uintptr_t)ex);
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    if (failed != 0) flick_err_throw(eb, ef);
    return tctx.out;
}

void flick_effect_ignore(
    flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr, int32_t ignore_all
) {
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed == 0) { rel_if_ptr(tctx.out, val_is_ptr); return; }
    if (!is_handler_signal(ef)
        && (ignore_all != 0 || (ef & (FLICK_ERR_DIE_BIT | FLICK_ERR_INT_BIT)) == 0u)) {
        rel_if_ptr(eb, ef);
        return;
    }
    flick_err_throw(eb, ef);
}

uint64_t flick_effect_catch_defect(
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl
) {
    thunk_ctx_t tctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(run_thunk_tramp, &tctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed == 0) {
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return tctx.out;
    }
    if (!is_handler_signal(ef) && (ef & FLICK_ERR_DIE_BIT) != 0u) {
        void *cause = flick_par_cause_from_thrown(eb, ef);
        void *msg = flick_par_cause_find_defect(cause);
        flick_rc_release((flick_header_t *)cause);
        if (msg == NULL) msg = flick_utf16_from_ascii("defect", 6u);
        uint64_t res = cb_fn(cb_cl, (uint64_t)(uintptr_t)msg);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return res;
    }
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    flick_err_throw(eb, ef);
    return 0u;
}

/* ---------------- Timeout ---------------- */

uint64_t flick_effect_timeout(
    double ms, flick_eff_thunk_fn task_fn, void *task_cl,
    uint32_t val_is_ptr, int32_t *timed_out_out
) {
    flick_rc_enable_mt();
    flick_par_fiber_t *f = flick_par_fiber_spawn(NULL, NULL, task_fn, task_cl, val_is_ptr);
    uint64_t out = 0u;
    int32_t st = flick_par_fiber_timed_join(f, ms < 0.0 ? 0.0 : ms, &out);
    if (st == 1) {
        if (timed_out_out != NULL) *timed_out_out = 1;
        flick_par_fiber_interrupt(f);
        return 0u;
    }
    if (timed_out_out != NULL) *timed_out_out = 0;
    if (st == 0) {
        flick_rc_release((flick_header_t *)f);
        return out;
    }
    return flick_par_fiber_join(f);
}

/* ---------------- Scope.add_finalizer & Debug.echo ---------------- */

typedef struct thunk_fin_box {
    flick_header_t header;
    flick_eff_thunk_fn fn;
    void *cl;
} thunk_fin_box_t;

static void drop_thunk_fin(flick_header_t *hdr) {
    thunk_fin_box_t *b = (thunk_fin_box_t *)hdr;
    if (b->cl != NULL) { flick_rc_release((flick_header_t *)b->cl); b->cl = NULL; }
}

static void thunk_fin_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    thunk_fin_box_t *b = (thunk_fin_box_t *)cl_ptr;
    if (b != NULL && b->fn != NULL) (void)b->fn(b->cl);
}

void flick_par_scope_add_thunk(void *scope_ptr, flick_eff_thunk_fn fn, void *cl) {
    thunk_fin_box_t *b = (thunk_fin_box_t *)flick_rc_alloc(
        (uint32_t)sizeof(thunk_fin_box_t), (uint16_t)FLICK_TAG_FOREIGN, drop_thunk_fin);
    if (b == NULL) abort();
    b->fn = fn; b->cl = cl;
    flick_par_scope_add_close(scope_ptr, thunk_fin_close, b);
}

void flick_debug_echo_str(const void *place_utf16, const void *val_utf16) {
    flick_posix_flush_stdout();
    const flick_utf16_t *p = (const flick_utf16_t *)place_utf16;
    const flick_utf16_t *v = (const flick_utf16_t *)val_utf16;
    flick_utf16_t *sep = flick_utf16_from_ascii(": ", 2u);
    flick_utf16_t *a = flick_utf16_concat(p, sep);
    flick_utf16_t *line = flick_utf16_concat(a, v);
    (void)flick_posix_eprintln_utf16(line);
    flick_rc_release(&line->header);
    flick_rc_release(&a->header);
    flick_rc_release(&sep->header);
}

uint64_t flick_effect_with_seed(double seed, flick_eff_thunk_fn task_fn, void *task_cl) {
    return flick_random_with_seed(seed, task_fn, task_cl);
}

typedef struct flick_loop_exit {
    const char *loop_id;
    int32_t is_continue;
    uint32_t is_ptr;
    uint64_t val_bits;
} flick_loop_exit_t;

void flick_loop_exit_throw(
    const char *loop_id,
    int32_t is_continue,
    uint64_t val_bits,
    uint32_t is_ptr
) {
    flick_loop_exit_t *le = (flick_loop_exit_t *)malloc(sizeof(flick_loop_exit_t));
    if (le == NULL) abort();
    le->loop_id = loop_id;
    le->is_continue = is_continue;
    le->is_ptr = is_ptr & 1u;
    le->val_bits = val_bits;
    flick_err_throw((uint64_t)(uintptr_t)le, FLICK_ERR_LOOP_EXIT_BIT);
}

int32_t flick_loop_exit_match(
    uint64_t err_bits,
    uint32_t err_flags,
    const char *loop_id,
    int32_t *is_cont_out,
    uint64_t *val_bits_out,
    uint32_t *is_ptr_out
) {
    if ((err_flags & FLICK_ERR_LOOP_EXIT_BIT) == 0u) return 0;
    flick_loop_exit_t *le = (flick_loop_exit_t *)(uintptr_t)err_bits;
    if (le == NULL || le->loop_id == NULL || loop_id == NULL) return 0;
    const char *a = le->loop_id;
    const char *b = loop_id;
    while (*a != '\0' && *a == *b) { ++a; ++b; }
    if (*a != *b) return 0;
    if (is_cont_out != NULL) *is_cont_out = le->is_continue;
    if (val_bits_out != NULL) *val_bits_out = le->val_bits;
    if (is_ptr_out != NULL) *is_ptr_out = le->is_ptr;
    free(le);
    return 1;
}

#endif /* !__wasm__ */
