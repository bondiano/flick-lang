/*
 * POSIX `Effect.Errors` cause-aware combinators (`par_effect_err.c`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <stdlib.h>

static int32_t is_ctrl_sig(uint32_t ef) {
    return (ef & (FLICK_ERR_ABORT_BIT | FLICK_ERR_ARM_FAIL_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u
        ? 1
        : 0;
}

static void rel_bits(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)bits);
    }
}

static void ret_bits(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    }
}

typedef struct err_thunk_ctx {
    flick_eff_thunk_fn fn;
    void *cl;
    uint64_t out;
} err_thunk_ctx_t;

static void run_err_thunk(void *raw) {
    err_thunk_ctx_t *c = (err_thunk_ctx_t *)raw;
    c->out = c->fn(c->cl);
}

void flick_effect_fail_cause(void *cause_ptr) {
    flick_par_exit_t *c = (flick_par_exit_t *)cause_ptr;
    if (c == NULL) flick_err_throw(0u, FLICK_ERR_DIE_BIT);
    if (c->code == 1) {
        uint64_t b = c->bits; uint32_t p = c->is_ptr;
        ret_bits(b, p);
        flick_rc_release(&c->header);
        flick_err_throw(b, p);
    }
    if (c->code == 3) {
        uint64_t b = c->bits; uint32_t p = c->is_ptr;
        ret_bits(b, p);
        flick_rc_release(&c->header);
        flick_err_throw(b, p | FLICK_ERR_DIE_BIT);
    }
    if (c->code == 2) {
        flick_rc_release(&c->header);
        flick_err_throw(0u, FLICK_ERR_INT_BIT);
    }
    uint32_t flags = FLICK_ERR_PTR_BIT | FLICK_ERR_CAUSE_BIT;
    if (flick_par_exit_has_dies(c)) flags |= FLICK_ERR_DIE_BIT;
    else if (flick_par_cause_has_interrupts_only(c)) flags |= FLICK_ERR_INT_BIT;
    flick_err_throw((uint64_t)(uintptr_t)c, flags);
}

uint64_t flick_effect_catch_cause(
    flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (!fail) {
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return t.out;
    }
    if (is_ctrl_sig(ef)) {
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        flick_err_throw(eb, ef);
    }
    void *cause = flick_par_cause_from_thrown(eb, ef);
    uint64_t res = cb_fn(cb_cl, (uint64_t)(uintptr_t)cause);
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    return res;
}

uint64_t flick_effect_catch_cause_if(
    flick_eff_unary_fn pred_fn, void *pred_cl,
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (!fail) {
        if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return t.out;
    }
    if (is_ctrl_sig(ef)) {
        if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        flick_err_throw(eb, ef);
    }
    ret_bits(eb, ef);
    void *cause = flick_par_cause_from_thrown(eb, ef);
    (void)flick_rc_retain((flick_header_t *)cause);
    uint64_t matched = pred_fn(pred_cl, (uint64_t)(uintptr_t)cause);
    if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
    if ((matched & 1u) != 0u) {
        rel_bits(eb, ef);
        uint64_t res = cb_fn(cb_cl, (uint64_t)(uintptr_t)cause);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return res;
    }
    flick_rc_release((flick_header_t *)cause);
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    flick_err_throw(eb, ef);
    return 0u;
}

uint64_t flick_effect_tap_cause(
    flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl
) {
    return flick_effect_on_error(cb_fn, cb_cl, task_fn, task_cl);
}

uint64_t flick_effect_tap_cause_if(
    flick_eff_unary_fn pred_fn, void *pred_cl,
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (!fail) {
        if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return t.out;
    }
    if (is_ctrl_sig(ef)) {
        if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        flick_err_throw(eb, ef);
    }
    ret_bits(eb, ef);
    void *cause = flick_par_cause_from_thrown(eb, ef);
    (void)flick_rc_retain((flick_header_t *)cause);
    uint64_t matched = pred_fn(pred_cl, (uint64_t)(uintptr_t)cause);
    if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
    if ((matched & 1u) != 0u) (void)cb_fn(cb_cl, (uint64_t)(uintptr_t)cause);
    else flick_rc_release((flick_header_t *)cause);
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    flick_err_throw(eb, ef);
    return 0u;
}

uint64_t flick_effect_tap_defect(
    flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (!fail) {
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return t.out;
    }
    if (!is_ctrl_sig(ef) && (ef & FLICK_ERR_DIE_BIT) != 0u) {
        ret_bits(eb, ef);
        void *cause = flick_par_cause_from_thrown(eb, ef);
        void *txt = flick_par_cause_find_defect(cause);
        flick_rc_release((flick_header_t *)cause);
        if (txt != NULL) (void)cb_fn(cb_cl, (uint64_t)(uintptr_t)txt);
    }
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    flick_err_throw(eb, ef);
    return 0u;
}

uint64_t flick_effect_match_cause(
    flick_eff_unary_fn fail_fn, void *fail_cl,
    flick_eff_unary_fn ok_fn, void *ok_cl,
    flick_eff_thunk_fn task_fn, void *task_cl
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (!fail) {
        if (fail_cl != NULL) flick_rc_release((flick_header_t *)fail_cl);
        uint64_t res = ok_fn(ok_cl, t.out);
        if (ok_cl != NULL) flick_rc_release((flick_header_t *)ok_cl);
        return res;
    }
    if (is_ctrl_sig(ef)) {
        if (fail_cl != NULL) flick_rc_release((flick_header_t *)fail_cl);
        if (ok_cl != NULL) flick_rc_release((flick_header_t *)ok_cl);
        flick_err_throw(eb, ef);
    }
    if (ok_cl != NULL) flick_rc_release((flick_header_t *)ok_cl);
    void *cause = flick_par_cause_from_thrown(eb, ef);
    uint64_t res = fail_fn(fail_cl, (uint64_t)(uintptr_t)cause);
    if (fail_cl != NULL) flick_rc_release((flick_header_t *)fail_cl);
    return res;
}

uint64_t flick_effect_on_error_if(
    flick_eff_unary_fn pred_fn, void *pred_cl,
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl
) {
    return flick_effect_tap_cause_if(pred_fn, pred_cl, cb_fn, cb_cl, task_fn, task_cl);
}

uint64_t flick_effect_on_exit_if(
    flick_eff_unary_fn pred_fn, void *pred_cl,
    flick_eff_unary_fn cb_fn, void *cb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl,
    uint32_t val_is_ptr
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    void *ex = NULL;
    if (!fail) { ret_bits(t.out, val_is_ptr); ex = flick_par_exit_new(0, t.out, val_is_ptr); }
    else if (is_ctrl_sig(ef)) ex = flick_par_exit_new(2, 0u, 0u);
    else { ret_bits(eb, ef); ex = flick_par_cause_from_thrown(eb, ef); }
    (void)flick_rc_retain((flick_header_t *)ex);
    uint64_t matched = pred_fn(pred_cl, (uint64_t)(uintptr_t)ex);
    if (pred_cl != NULL) flick_rc_release((flick_header_t *)pred_cl);
    if ((matched & 1u) != 0u) (void)cb_fn(cb_cl, (uint64_t)(uintptr_t)ex);
    else flick_rc_release((flick_header_t *)ex);
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    if (fail) flick_err_throw(eb, ef);
    return t.out;
}

uint64_t flick_effect_on_interrupt(
    flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl
) {
    err_thunk_ctx_t t = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (!fail) {
        if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
        return t.out;
    }
    if (!is_ctrl_sig(ef) && (ef & FLICK_ERR_INT_BIT) != 0u) {
        ret_bits(eb, ef);
        void *cause = flick_par_cause_from_thrown(eb, ef);
        void *ids = flick_par_cause_interruptors(cause);
        flick_rc_release((flick_header_t *)cause);
        (void)cb_fn(cb_cl, (uint64_t)(uintptr_t)ids);
    }
    if (cb_cl != NULL) flick_rc_release((flick_header_t *)cb_cl);
    flick_err_throw(eb, ef);
    return 0u;
}

uint64_t flick_effect_first_success_of(void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr) {
    (void)out_is_ptr;
    flick_array_t *arr = (flick_array_t *)tasks_arr;
    uint32_t n = arr != NULL ? flick_array_len(arr) : 0u;
    uint64_t last_eb = 0u; uint32_t last_ef = 0u; int32_t has_err = 0;
    for (uint32_t i = 0u; i < n; ++i) {
        void *cl = flick_array_load_ptr_retained(arr, i);
        err_thunk_ctx_t t = { run_fn, cl, 0u };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
        if (cl != NULL) flick_rc_release((flick_header_t *)cl);
        if (!fail) {
            if (has_err) rel_bits(last_eb, last_ef);
            if (arr != NULL) flick_rc_release(&arr->header);
            return t.out;
        }
        if ((ef & FLICK_ERR_NON_TYPED_MASK) != 0u) {
            if (has_err) rel_bits(last_eb, last_ef);
            if (arr != NULL) flick_rc_release(&arr->header);
            flick_err_throw(eb, ef);
        }
        if (has_err) rel_bits(last_eb, last_ef);
        last_eb = eb; last_ef = ef; has_err = 1;
    }
    if (arr != NULL) flick_rc_release(&arr->header);
    if (has_err) flick_err_throw(last_eb, last_ef);
    flick_effect_die(flick_utf16_from_ascii("first_success_of: empty list", 28u));
    abort();
}

uint64_t flick_effect_eventually(flick_eff_thunk_fn task_fn, void *task_cl) {
    for (;;) {
        if (task_cl != NULL) (void)flick_rc_retain((flick_header_t *)task_cl);
        err_thunk_ctx_t t = { task_fn, task_cl, 0u };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t fail = flick_err_try_call(run_err_thunk, &t, &eb, &ef);
        if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
        if (!fail) {
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            return t.out;
        }
        if ((ef & FLICK_ERR_NON_TYPED_MASK) != 0u) {
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            flick_err_throw(eb, ef);
        }
        rel_bits(eb, ef);
    }
}

#endif /* !__wasm__ */
