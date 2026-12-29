/* Bounded Chase-Lev work-stealing CPU pool & one-shot handoff (`#2567`, `#2568`). */
#ifndef FLICK_PAR_POOL_H
#define FLICK_PAR_POOL_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef void (*flick_pool_job_fn)(void *arg);

enum {
    FLICK_TASK_PENDING = 0,
    FLICK_TASK_CLAIMED = 1,
    FLICK_TASK_DONE = 2,
    FLICK_TASK_CANCELLED = 3
};

typedef struct flick_par_pool_stats {
    uint32_t configured_workers;
    uint32_t live_workers;
    uint32_t active_workers;
    uint32_t peak_overlap;
    uint32_t blocking_workers;
    uint32_t peak_blocking_workers;
    uint64_t submitted;
    uint64_t executed;
    uint64_t local_pops;
    uint64_t steals;
    uint64_t global_pops;
    uint64_t join_helps;
    uint64_t parks;
    uint64_t cancelled_before_run;
    uint64_t peak_queue_depth;
    uint64_t task_cpu_ns;
} flick_par_pool_stats_t;

/* Host-wide configured CPU worker budget (honors FLICK_MAX_WORKERS / FLICK_NUM_WORKERS). */
uint32_t flick_par_pool_worker_budget(void);

/* Current pool worker index (0..budget-1), or -1 if caller is not a CPU pool worker. */
int32_t flick_par_pool_current_worker_id(void);

/* Submit an ordinary task to the bounded host-wide CPU work-stealing pool. */
int flick_par_pool_submit(flick_pool_job_fn fn, void *arg);

/*
 * Submit a cancellable one-shot task (`#2568`): `state_cell` starts at
 * `FLICK_TASK_PENDING`. Exactly one of `fn(arg)` or `cancel_fn(arg)` executes.
 */
int flick_par_pool_submit_cancellable(
    flick_pool_job_fn fn,
    flick_pool_job_fn cancel_fn,
    void *arg,
    int32_t *state_cell
);

/* Attempt to cancel a pending one-shot task; returns 1 if cancelled before start. */
int flick_par_pool_try_cancel(int32_t *state_cell);

/* Execute one queued CPU task on the current thread to prevent join deadlocks. */
int flick_par_pool_help_one(void);

/* Notify pool that current thread is entering/leaving a blocking wait (queue/sleep/IO). */
void flick_par_pool_enter_blocking(void);
void flick_par_pool_leave_blocking(void);

/* Snapshot and reset pool counters for scaling measurements (`#2566`, `#2567`). */
void flick_par_pool_get_stats(flick_par_pool_stats_t *out);
void flick_par_pool_reset_stats(void);

/* Drain queued tasks and cleanly join all pool worker threads. */
void flick_par_pool_shutdown(void);

#ifdef __cplusplus
}
#endif

#endif
