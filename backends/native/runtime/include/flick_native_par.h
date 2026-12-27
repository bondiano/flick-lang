/*
 * POSIX bounded-concurrency parallel streams, scoped LIFO resource teardown,
 * and thread-local typed-error unwinding for `flick/native` (#2540).
 */
#ifndef FLICK_NATIVE_PAR_H
#define FLICK_NATIVE_PAR_H

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Enables atomic Perceus RC & thread-safe heap allocation before spawning workers. */
void flick_rc_enable_mt(void);

/* Thread-local typed error handling (zero overhead on happy path). */
typedef void (*flick_err_body_fn)(void *ctx);
int32_t flick_err_try_call(
    flick_err_body_fn body,
    void *ctx,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
);
void flick_err_throw(uint64_t err_bits, uint32_t err_is_ptr);

/* Static Perceus-safe Exit handles (0 = succeeded, 1 = failed, 2 = interrupted). */
bool flick_par_exit_is_success(const void *exit_ptr);
bool flick_par_exit_has_interrupts(const void *exit_ptr);

/* Scoped LIFO finalizers (`scope { ... }`, `Resource.make`, `Scope.defer`). */
typedef void (*flick_par_scope_body_fn)(void *closure_ptr, void *scope_ptr, void *out_slot);
typedef void (*flick_par_close_fn)(void *closure_ptr, void *exit_ptr);

void *flick_par_scope_current(void);
void *flick_par_scope_swap(void *next_scope);
/* Consumes `closure_ptr` (released when scope closes). */
void flick_par_scope_add_close(void *scope, flick_par_close_fn fn, void *closure_ptr);
/* Consumes `closure_ptr` on both normal completion and error unwind. */
void flick_par_scope_run(flick_par_scope_body_fn body_fn, void *closure_ptr, void *out_slot);

/* Bounded-concurrency parallel stream with backpressure & cancellation. */
typedef struct flick_par_stream flick_par_stream_t;
typedef int32_t (*flick_par_pred_fn)(void *closure_ptr, uint64_t elem_bits);
typedef uint64_t (*flick_par_map_fn)(void *closure_ptr, uint64_t elem_bits);
typedef void (*flick_par_fold_fn)(void *closure_ptr, void *acc_slot, uint64_t elem_bits);
typedef void (*flick_par_acc_drop_fn)(void *acc_slot);

flick_par_stream_t *flick_par_stream_range(int32_t lo, int32_t hi);
/* Consumes `src` and `pred_cl`. */
flick_par_stream_t *flick_par_stream_filter(
    flick_par_stream_t *src,
    flick_par_pred_fn pred_fn,
    void *pred_cl
);
/* Consumes `src` and `map_cl`. */
flick_par_stream_t *flick_par_stream_map_par(
    flick_par_stream_t *src,
    int32_t concurrency,
    int32_t unordered,
    flick_par_map_fn map_fn,
    void *map_cl,
    uint32_t out_is_ptr
);
/* Consumes `stream` and `fold_cl`; invokes `acc_drop(acc_slot)` on error unwind. */
void flick_par_stream_run_fold(
    flick_par_stream_t *stream,
    void *acc_slot,
    flick_par_acc_drop_fn acc_drop,
    flick_par_fold_fn fold_fn,
    void *fold_cl
);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_PAR_H */
