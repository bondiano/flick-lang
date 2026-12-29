/* POSIX Effect.repeat / retry / schedule_from runners (`par_schedule_run.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_duration.h"
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__

typedef struct srun_ctx { flick_eff_thunk_fn fn; void *cl; uint64_t out; } srun_ctx_t;
static void srun_tramp(void *raw) { srun_ctx_t *c = (srun_ctx_t *)raw; c->out = c->fn(c->cl); }

static void sched_sleep_dur(void *d) {
    if (d == NULL) return;
    double ms = flick_dur_to_millis_f64((flick_duration_t *)d);
    flick_rc_release((flick_header_t *)d);
    if (ms > 0.0) flick_effect_sleep_ms(ms);
}

uint64_t flick_effect_repeat_or_else(
    void *sched_raw, flick_eff_binary_fn fb_fn, void *fb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr
) {
    sched_inst_t *inst = flick_sched_inst_new(sched_raw);
    for (;;) {
        srun_ctx_t ctx = { task_fn, task_cl, 0u };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t failed = flick_err_try_call(srun_tramp, &ctx, &eb, &ef);
        if (failed != 0) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            if (fb_fn != NULL && (ef & FLICK_ERR_NON_TYPED_MASK) == 0u) {
                uint64_t res = fb_fn(fb_cl, eb, 0u);
                if (fb_cl != NULL) flick_rc_release((flick_header_t *)fb_cl);
                return res;
            }
            if (fb_cl != NULL) flick_rc_release((flick_header_t *)fb_cl);
            flick_err_throw(eb, ef);
        }
        double now = flick_posix_current_time_millis();
        sched_step_out_t sr = flick_sched_inst_step(inst, now, ctx.out, task_is_ptr);
        if ((task_is_ptr & 1u) != 0u && ctx.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)ctx.out);
        if (sr.done) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (fb_cl != NULL) flick_rc_release((flick_header_t *)fb_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            return sr.out;
        }
        if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
        sched_sleep_dur(sr.delay);
    }
}

uint64_t flick_effect_repeat(void *sched, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr) {
    return flick_effect_repeat_or_else(sched, NULL, NULL, task_fn, task_cl, task_is_ptr);
}

uint64_t flick_effect_retry_or_else(
    void *sched_raw, flick_eff_binary_fn fb_fn, void *fb_cl,
    flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr
) {
    (void)task_is_ptr;
    sched_inst_t *inst = flick_sched_inst_new(sched_raw);
    for (;;) {
        srun_ctx_t ctx = { task_fn, task_cl, 0u };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t failed = flick_err_try_call(srun_tramp, &ctx, &eb, &ef);
        if (failed == 0) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (fb_cl != NULL) flick_rc_release((flick_header_t *)fb_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            return ctx.out;
        }
        if ((ef & FLICK_ERR_NON_TYPED_MASK) != 0u) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (fb_cl != NULL) flick_rc_release((flick_header_t *)fb_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            flick_err_throw(eb, ef);
        }
        double now = flick_posix_current_time_millis();
        sched_step_out_t sr = flick_sched_inst_step(inst, now, eb, ef & FLICK_ERR_PTR_BIT);
        if (sr.done) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            if (fb_fn != NULL) {
                uint64_t res = fb_fn(fb_cl, eb, sr.out);
                if (fb_cl != NULL) flick_rc_release((flick_header_t *)fb_cl);
                return res;
            }
            if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
            flick_err_throw(eb, ef);
        }
        if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) flick_rc_release((flick_header_t *)(uintptr_t)eb);
        if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
        sched_sleep_dur(sr.delay);
    }
}

uint64_t flick_effect_retry(void *sched, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr) {
    return flick_effect_retry_or_else(sched, NULL, NULL, task_fn, task_cl, task_is_ptr);
}

uint64_t flick_effect_schedule_from(
    uint64_t init_bits, uint32_t init_is_ptr, void *sched_raw,
    flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr
) {
    sched_inst_t *inst = flick_sched_inst_new(sched_raw);
    uint64_t inp = init_bits; uint32_t inp_ptr = init_is_ptr;
    for (;;) {
        double now = flick_posix_current_time_millis();
        sched_step_out_t sr = flick_sched_inst_step(inst, now, inp, inp_ptr);
        if ((inp_ptr & 1u) != 0u && inp != 0u) flick_rc_release((flick_header_t *)(uintptr_t)inp);
        if (sr.done) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            return sr.out;
        }
        if ((sr.out_is_ptr & 1u) != 0u && sr.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)sr.out);
        sched_sleep_dur(sr.delay);
        srun_ctx_t ctx = { task_fn, task_cl, 0u };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t failed = flick_err_try_call(srun_tramp, &ctx, &eb, &ef);
        if (failed != 0) {
            flick_sched_inst_free(inst);
            if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
            if (sched_raw != NULL) flick_rc_release((flick_header_t *)sched_raw);
            flick_err_throw(eb, ef);
        }
        inp = ctx.out; inp_ptr = task_is_ptr;
    }
}
#endif
