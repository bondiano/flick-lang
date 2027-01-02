/*
 * POSIX structured effects, resources, lazy cells, runtime arenas, scoped refs,
 * parallel/timeout combinators, and rich Exit values for `flick/native`.
 */
#ifndef FLICK_NATIVE_EFFECT_H
#define FLICK_NATIVE_EFFECT_H

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Bitflags encoded in `err_is_ptr` for `flick_err_try_call` / `flick_err_throw`. */
#define FLICK_ERR_PTR_BIT 1u
#define FLICK_ERR_DIE_BIT 2u
#define FLICK_ERR_INT_BIT 4u
#define FLICK_ERR_ABORT_BIT 8u
#define FLICK_ERR_ARM_FAIL_BIT 16u
#define FLICK_ERR_LOOP_EXIT_BIT 32u
#define FLICK_ERR_CAUSE_BIT 64u
#define FLICK_ERR_NON_TYPED_MASK 126u

typedef uint64_t (*flick_eff_thunk_fn)(void *closure_ptr);
typedef uint64_t (*flick_eff_unary_fn)(void *closure_ptr, uint64_t arg_bits);
typedef void (*flick_eff_release_fn)(void *closure_ptr, uint64_t val_bits);

/* POSIX dynamic effect handler stack & Layer/Service dispatch. */
typedef void *(*flick_dyn_op_fn)(void *env, void *const *args, int32_t nargs, void *frame_ptr);

typedef struct flick_dyn_op_entry {
    uint64_t effect_id;
    uint32_t op_id;
    /* 0 = Tail, 1 = Abort, 2 = ControlTailOrAbort, 3 = Tail of a record, which fails at the call */
    uint32_t kind;
    int32_t arm_idx;
    flick_dyn_op_fn fn;
    void *env;
} flick_dyn_op_entry_t;

void *flick_dyn_top_get(void);
void flick_dyn_top_set(void *top);
int32_t flick_dyn_handle_run(
    const flick_dyn_op_entry_t *entries,
    int32_t count,
    void (*body_fn)(void *),
    void *body_ctx,
    int32_t *abort_arm_out,
    void **abort_args_out,
    int32_t *abort_nargs_out,
    uint64_t *err_bits_out,
    uint32_t *err_is_ptr_out
);
int32_t flick_dyn_perform(
    uint64_t effect_id,
    uint32_t op_id,
    const char *effect_utf8,
    const char *op_utf8,
    void *const *args,
    int32_t nargs,
    void **out_ptr
);
void flick_dyn_control_abort(void *frame_ptr, void *boxed_result);
void *flick_dyn_snapshot_services(void);
void *flick_dyn_run_with_services(void *svc_ctx, void *memo_map, void (*body_fn)(void *), void *body_ctx);
void *flick_dyn_current_memo(void);
void *flick_dyn_call_thunk0(void *cl);
void *flick_dyn_call_unary1(void *cl, void *arg);
void *flick_dyn_call_curried(void *cl, void *const *args, int32_t nargs);

/* Layer / Context / MemoMap API (`par_layer.c`). */
void *flick_layer_empty(void);
void *flick_layer_succeed(void *tag_utf16, void *impl_dict);
void *flick_layer_succeed_context(void *svc_ctx);
void *flick_layer_sync(void *tag_utf16, void *fn_cl);
void *flick_layer_sync_context(void *fn_cl);
void *flick_layer_effect(void *tag_utf16, void *eff_cl);
void *flick_layer_effect_context(void *eff_cl);
void *flick_layer_effect_discard(void *eff_cl);
void *flick_layer_suspend(void *fn_cl);
void *flick_layer_unwrap(void *eff_cl);
void *flick_layer_merge(void *a, void *b);
void *flick_layer_merge_all(void *first, void *rest_arr);
void *flick_layer_provide(void *deps, void *inner, int32_t keep_deps);
void *flick_layer_fresh(void *inner);
void *flick_layer_flat_map(void *fn_cl, void *inner);
void *flick_layer_tap(void *fn_cl, void *inner);
void *flick_layer_or_die(void *inner);
void *flick_layer_catch(void *fn_cl, void *inner);
void *flick_layer_update_service(void *tag_utf16, void *fn_cl, void *inner);
void *flick_layer_from_build(void *fn_cl, int32_t memoize);
void *flick_layer_run(void *layer, void *body_cl);
void *flick_layer_build(void *layer);
void *flick_layer_build_with_memo(void *memo, void *layer);
void *flick_memo_make(void);
void *flick_memo_fork(void *parent);
void *flick_memo_current(void);
void *flick_svc_ctx_lookup(const void *svc_ctx, const char *effect_utf8);
void *flick_svc_ctx_merge(void *a, void *b);

/* Rich Exit API (extends `flick_par_exit_*` in `flick_native_par.h`). */
void *flick_par_exit_new(int32_t code, uint64_t bits, uint32_t is_ptr);
bool flick_par_exit_has_fails(const void *exit_ptr);
bool flick_par_exit_has_dies(const void *exit_ptr);
int32_t flick_par_exit_code(const void *exit_ptr);
uint64_t flick_par_exit_bits(const void *exit_ptr);
uint32_t flick_par_exit_is_ptr(const void *exit_ptr);
uint64_t flick_par_exit_value_retained(const void *exit_ptr);

/* Fiber interruption helpers implemented in `par_queue.c`. */
int32_t flick_par_fiber_is_interrupted(void);
void flick_par_check_interrupt(void);
extern volatile int32_t flick_par_int_pending;
void flick_par_fiber_wait_interrupt(void);
int32_t flick_par_fiber_sleep_ms(double ms);
int32_t flick_par_fiber_timed_join(void *fiber, double ms, uint64_t *out_bits);

/* Effect.Core / Effect.Errors / Resource combinators. */
void flick_effect_die(void *msg_utf16);
void flick_defect_ascii(const char *message);
void flick_effect_never(void);
void flick_effect_yield_now(void);
void flick_effect_sleep_ms(double ms);
uint64_t flick_effect_with_seed(double seed, flick_eff_thunk_fn task_fn, void *task_cl);
void flick_loop_exit_throw(const char *loop_id, int32_t is_continue, uint64_t val_bits, uint32_t is_ptr);
int32_t flick_loop_exit_match(
    uint64_t err_bits,
    uint32_t err_flags,
    const char *loop_id,
    int32_t *is_cont_out,
    uint64_t *val_bits_out,
    uint32_t *is_ptr_out
);
uint64_t flick_effect_acquire_release(
    flick_eff_thunk_fn acq_fn,
    void *acq_cl,
    flick_eff_release_fn rel_fn,
    void *rel_cl,
    uint32_t val_is_ptr
);
uint64_t flick_effect_bracket(
    flick_eff_thunk_fn acq_fn,
    void *acq_cl,
    flick_eff_unary_fn use_fn,
    void *use_cl,
    flick_eff_release_fn rel_fn,
    void *rel_cl,
    uint32_t val_is_ptr,
    uint32_t out_is_ptr
);
uint64_t flick_effect_ensuring(
    flick_eff_thunk_fn fin_fn,
    void *fin_cl,
    flick_eff_thunk_fn task_fn,
    void *task_cl,
    uint32_t out_is_ptr
);
uint64_t flick_effect_or_die(flick_eff_thunk_fn task_fn, void *task_cl);
void *flick_effect_exit(flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr);
uint64_t flick_effect_on_error(
    flick_eff_unary_fn cb_fn,
    void *cb_cl,
    flick_eff_thunk_fn task_fn,
    void *task_cl
);
uint64_t flick_effect_on_exit(
    flick_eff_unary_fn cb_fn,
    void *cb_cl,
    flick_eff_thunk_fn task_fn,
    void *task_cl,
    uint32_t val_is_ptr
);
void flick_effect_ignore(
    flick_eff_thunk_fn task_fn,
    void *task_cl,
    uint32_t val_is_ptr,
    int32_t ignore_all
);
uint64_t flick_effect_catch_defect(
    flick_eff_unary_fn cb_fn,
    void *cb_cl,
    flick_eff_thunk_fn task_fn,
    void *task_cl
);
void flick_effect_parallel(
    flick_eff_thunk_fn fn_a,
    void *cl_a,
    uint32_t a_is_ptr,
    flick_eff_thunk_fn fn_b,
    void *cl_b,
    uint32_t b_is_ptr,
    uint64_t *out_a,
    uint64_t *out_b
);
uint64_t flick_effect_timeout(
    double ms,
    flick_eff_thunk_fn task_fn,
    void *task_cl,
    uint32_t val_is_ptr,
    int32_t *timed_out_out
);

/* Lazy cells (`Prelude.lazy_make`, `lazy_make_local`, `lazy_force`, `lazy_done`). */
void *flick_par_lazy_make(flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr);
void *flick_par_lazy_done(uint64_t val_bits, uint32_t val_is_ptr);
uint64_t flick_par_lazy_force(void *lazy_ptr);

/* Scoped runtime Arena (`Arena.make`, `Arena.alloc`, `Arena.get`). */
void *flick_par_arena_make(void *scope_ptr);
void *flick_par_arena_alloc(void *arena_ptr, uint64_t val_bits, uint32_t val_is_ptr);
uint64_t flick_par_arena_get(void *val_handle);

/* ScopedRef (`ScopedRef.from_acquire`, `make`, `use`, `set`). */
void *flick_par_sref_from_acquire(
    void *scope_ptr,
    flick_eff_thunk_fn acq_fn,
    void *acq_cl,
    uint32_t val_is_ptr
);
void *flick_par_sref_make(void *scope_ptr, uint64_t val_bits, uint32_t val_is_ptr);
uint64_t flick_par_sref_use(void *sref_ptr, flick_eff_unary_fn use_fn, void *use_cl);
void flick_par_sref_set(
    void *sref_ptr,
    flick_eff_thunk_fn acq_fn,
    void *acq_cl,
    uint32_t val_is_ptr
);

/* Scope finalizer helper (`Scope.add_finalizer`). */
void flick_par_scope_add_thunk(void *scope_ptr, flick_eff_thunk_fn fn, void *cl);

/* Debug echo (`Flick.Debug.echoed`). */
void flick_debug_echo_str(const void *place_utf16, const void *val_utf16);

/* Rich Cause / Exit / Effect.Errors API (`par_cause.c`, `par_effect_err.c`). */
void *flick_par_cause_empty(void);
void *flick_par_cause_fail(uint64_t err_bits, uint32_t is_ptr);
void *flick_par_cause_die(void *msg_utf16);
void *flick_par_cause_interrupt(int32_t has_fid, double fid);
void *flick_par_cause_from_reasons(void *reasons_arr);
void *flick_par_cause_reasons(const void *cause_ptr);
void *flick_par_cause_make_fail_reason(uint64_t err_bits, uint32_t is_ptr);
void *flick_par_cause_make_die_reason(void *msg_utf16);
void *flick_par_cause_make_interrupt_reason(int32_t has_fid, double fid);
int32_t flick_par_cause_reason_kind(const void *reason_ptr);
bool flick_par_cause_has_interrupts_only(const void *cause_ptr);
void *flick_par_cause_combine(const void *other_ptr, const void *self_ptr);
void *flick_par_cause_map(flick_eff_unary_fn fn, void *cl, const void *cause_ptr, uint32_t out_is_ptr);
void *flick_par_cause_find_fail(const void *cause_ptr);
int32_t flick_par_cause_find_error(const void *cause_ptr, uint64_t *bits_out, uint32_t *is_ptr_out);
void *flick_par_cause_find_die(const void *cause_ptr);
void *flick_par_cause_find_defect(const void *cause_ptr);
void *flick_par_cause_find_interrupt(const void *cause_ptr);
void *flick_par_cause_interruptors(const void *cause_ptr);
void *flick_par_cause_pretty(const void *cause_ptr);
void *flick_par_cause_pretty_errors(const void *cause_ptr);
void *flick_par_cause_annotate(bool overwrite, void *frame_ptr, const void *cause_ptr);
void *flick_par_cause_elect_mixed(uint64_t eb, uint32_t ef);
void *flick_par_exit_map(flick_eff_unary_fn fn, void *cl, const void *exit_ptr, uint32_t out_is_ptr);
void *flick_par_exit_map_error(flick_eff_unary_fn fn, void *cl, const void *exit_ptr, uint32_t out_is_ptr);
void *flick_par_exit_as_void(const void *exit_ptr);
void *flick_par_exit_as_void_all(const void *exits_arr);
void flick_effect_fail_cause(void *cause_ptr);
uint64_t flick_effect_catch_cause(flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_catch_cause_if(flick_eff_unary_fn pred_fn, void *pred_cl, flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_tap_cause(flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_tap_cause_if(flick_eff_unary_fn pred_fn, void *pred_cl, flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_tap_defect(flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_match_cause(flick_eff_unary_fn fail_fn, void *fail_cl, flick_eff_unary_fn ok_fn, void *ok_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_on_error_if(flick_eff_unary_fn pred_fn, void *pred_cl, flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_on_exit_if(flick_eff_unary_fn pred_fn, void *pred_cl, flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr);
uint64_t flick_effect_on_interrupt(flick_eff_unary_fn cb_fn, void *cb_cl, flick_eff_thunk_fn task_fn, void *task_cl);
uint64_t flick_effect_first_success_of(void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr);
uint64_t flick_effect_eventually(flick_eff_thunk_fn task_fn, void *task_cl);

/* Parallel collections & races (`par_par_ops.c`). */
void *flick_effect_parallel_all(
    int32_t limit,
    void *tasks_arr,
    flick_eff_thunk_fn run_fn,
    uint32_t out_is_ptr,
    uint32_t elem_size,
    uint32_t elem_kind,
    void *elem_drop,
    void *elem_ret,
    void *elem_box,
    void *elem_unbox
);
void *flick_effect_parallel_exits(void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr);
void *flick_effect_parallel_results_exits(void *tasks_arr, flick_eff_thunk_fn run_fn, uint32_t out_is_ptr);
uint64_t flick_effect_race(
    flick_eff_thunk_fn fn_a,
    void *cl_a,
    flick_eff_thunk_fn fn_b,
    void *cl_b,
    uint32_t out_is_ptr,
    int32_t need_success
);

/* Schedule & Effect.repeat / retry / schedule (`par_schedule.c`). */
typedef uint64_t (*flick_eff_binary_fn)(void *closure_ptr, uint64_t a_bits, uint64_t b_bits);
void *flick_sched_forever(void);
void *flick_sched_once(void);
void *flick_sched_identity(void);
void *flick_sched_recurs(int32_t times);
void *flick_sched_spaced(void *dur);
void *flick_sched_fixed(void *dur);
void *flick_sched_windowed(void *dur);
void *flick_sched_duration(void *dur);
void *flick_sched_during(void *dur);
void *flick_sched_exponential(void *base_dur, double factor);
void *flick_sched_fibonacci(void *one_dur);
void *flick_sched_jittered(void *inner);
void *flick_sched_passthrough(void *inner);
void *flick_sched_concat(void *second, void *first);
void *flick_sched_concat_result(void *second, void *first, uint32_t ok_tag, uint32_t err_tag);
void *flick_sched_combine(void *scheds_arr, int32_t is_max);
void *flick_sched_up_to(int32_t has_dur, void *dur, int32_t has_times, int32_t times, void *inner);
void *flick_sched_map(flick_eff_unary_fn fn, void *cl, uint32_t out_is_ptr, void *inner);
void *flick_sched_tap(flick_eff_unary_fn fn, void *cl, void *inner);
void *flick_sched_while(flick_eff_unary_fn fn, void *cl, void *inner);
void *flick_sched_add_delay(flick_eff_unary_fn fn, void *cl, void *inner);
void *flick_sched_modify_delay(flick_eff_unary_fn fn, void *cl, void *inner);
uint64_t flick_effect_repeat(void *sched, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr);
uint64_t flick_effect_repeat_or_else(void *sched, flick_eff_binary_fn fb_fn, void *fb_cl, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr);
uint64_t flick_effect_retry(void *sched, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr);
uint64_t flick_effect_retry_or_else(void *sched, flick_eff_binary_fn fb_fn, void *fb_cl, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr);
uint64_t flick_effect_schedule_from(uint64_t init_bits, uint32_t init_is_ptr, void *sched, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t task_is_ptr);

/* Scoped POSIX File API (`par_file.c`). */
void *flick_file_open(const void *path_utf16, void **err_out);
void *flick_file_read_handle(void *file_ptr, void **err_out);
void *flick_file_read(const void *path_utf16, void **err_out);
int32_t flick_file_write(const void *path_utf16, const void *content_utf16, void **err_out);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_EFFECT_H */
