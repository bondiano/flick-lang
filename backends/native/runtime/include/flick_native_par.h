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
int32_t flick_err_report_uncaught(uint64_t err_bits, uint32_t err_is_ptr);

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
/* Sequential `Stream.map` / `Stream.map_effect`. Consumes `src` and `map_cl`. */
flick_par_stream_t *flick_par_stream_map(
    flick_par_stream_t *src,
    flick_par_map_fn map_fn,
    void *map_cl,
    uint32_t out_is_ptr
);
/* Queue-backed stream (`Stream.from_queue`). Consumes `queue`. */
flick_par_stream_t *flick_par_stream_from_queue(void *queue);

/* Bounded/unbounded MPMC queue (`Queue.*`). */
typedef struct flick_par_queue flick_par_queue_t;
flick_par_queue_t *flick_par_queue_make(int32_t has_cap, int32_t cap, int32_t strategy, uint32_t elem_is_ptr);
flick_par_queue_t *flick_par_queue_bounded(int32_t cap, uint32_t elem_is_ptr);
flick_par_queue_t *flick_par_queue_unbounded(uint32_t elem_is_ptr);
bool flick_par_queue_offer(flick_par_queue_t *q, uint64_t val_bits);
int32_t flick_par_queue_offer_owned(flick_par_queue_t *q, uint64_t val_bits);
int32_t flick_par_queue_offer_owned_or_cancel(
    flick_par_queue_t *q,
    uint64_t val_bits,
    void (*cancel_fn)(void *, uint64_t),
    void *cancel_cl
);
/* Consumes `arr`; borrows `q` (caller releases `q` if owned). Returns unaccepted items. */
void *flick_par_queue_offer_all_array(flick_par_queue_t *q, void *arr);
bool flick_par_queue_fail(flick_par_queue_t *q, uint64_t err_bits, uint32_t err_is_ptr);
bool flick_par_queue_fail_cause(flick_par_queue_t *q, void *cause_ptr);
bool flick_par_queue_end(flick_par_queue_t *q);
bool flick_par_queue_interrupt(flick_par_queue_t *q);
bool flick_par_queue_shutdown(flick_par_queue_t *q);
bool flick_par_queue_take_one(
    flick_par_queue_t *q,
    uint64_t *val_out,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out,
    int32_t *has_err_out
);
int32_t flick_par_queue_take_opt(flick_par_queue_t *q, uint64_t *val_out);
int32_t flick_par_queue_poll(flick_par_queue_t *q, uint64_t *val_out);
int32_t flick_par_queue_peek(flick_par_queue_t *q, uint64_t *val_out);
void *flick_par_queue_clear(flick_par_queue_t *q, uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox);
void *flick_par_queue_take_all(flick_par_queue_t *q, uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox);
void *flick_par_queue_collect(flick_par_queue_t *q, uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox);
void *flick_par_queue_take_between(flick_par_queue_t *q, int32_t min_n, int32_t max_n, uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox);
void flick_par_queue_flush(flick_par_queue_t *q);
void flick_par_queue_await(flick_par_queue_t *q);
int32_t flick_par_queue_size(const flick_par_queue_t *q);
bool flick_par_queue_is_full(const flick_par_queue_t *q);
bool flick_par_queue_into(flick_par_queue_t *q, uint64_t (*task_fn)(void *), void *task_cl, uint32_t val_is_ptr);

/* Scoped async fibers (`Fiber.spawn`, `Fiber.join`, `Fiber.await_`, `Fiber.interrupt`). */
typedef struct flick_par_fiber flick_par_fiber_t;
typedef uint64_t (*flick_par_task_fn)(void *closure_ptr);
flick_par_fiber_t *flick_par_fiber_spawn(
    void *scope_ptr,
    void *sup_cl,
    flick_par_task_fn task_fn,
    void *task_cl,
    uint32_t res_is_ptr
);
uint64_t flick_par_fiber_join(flick_par_fiber_t *fiber);
void *flick_par_fiber_await(flick_par_fiber_t *fiber);
void *flick_par_fiber_await_all(void *fibers_arr);
void *flick_par_fiber_join_all(void *fibers_arr, uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox);
void flick_par_fiber_interrupt(flick_par_fiber_t *fiber);
void flick_par_fiber_interrupt_as(flick_par_fiber_t *fiber, int32_t has_fid, double fid);
void flick_par_fiber_interrupt_all(void *fibers_arr, int32_t has_fid, double fid);

/* One-shot Deferred (`Deferred.make`, `await_`, `succeed`, `fail`, `is_done`). */
typedef struct flick_par_deferred flick_par_deferred_t;
flick_par_deferred_t *flick_par_deferred_make(void);
bool flick_par_deferred_succeed(flick_par_deferred_t *d, uint64_t val_bits, uint32_t is_ptr);
bool flick_par_deferred_fail(flick_par_deferred_t *d, uint64_t err_bits, uint32_t is_ptr);
bool flick_par_deferred_is_done(const flick_par_deferred_t *d);
uint64_t flick_par_deferred_await(flick_par_deferred_t *d);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_PAR_H */
