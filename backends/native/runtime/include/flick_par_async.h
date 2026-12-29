/* Non-blocking epoll readiness, monotonic timer wheel & bounded blocking FFI pool (`#2571`). */
#ifndef FLICK_PAR_ASYNC_H
#define FLICK_PAR_ASYNC_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    FLICK_IO_READ = 1u << 0,
    FLICK_IO_WRITE = 1u << 1,
    FLICK_IO_ERR = 1u << 2,
    FLICK_IO_HUP = 1u << 3
};

enum {
    FLICK_WAIT_OK = 0,
    FLICK_WAIT_TIMEOUT = 1,
    FLICK_WAIT_CANCELLED = 2,
    FLICK_WAIT_ERROR = -1
};

typedef void (*flick_wake_cb)(void *ctx, int32_t status, uint32_t revents);
typedef void (*flick_blocking_fn)(void *ctx);
typedef void (*flick_blocking_drop_fn)(void *ctx);

typedef struct flick_async_stats {
    uint32_t reactor_started;
    uint32_t active_timers;
    uint32_t active_fd_waiters;
    uint32_t blocking_workers;
    uint32_t blocking_active;
    uint32_t blocking_backlog;
    uint32_t blocking_peak_backlog;
    uint64_t timers_fired;
    uint64_t timers_cancelled;
    uint64_t fds_woken;
    uint64_t fds_cancelled;
    uint64_t blocking_completed;
    uint64_t blocking_wait_cancelled;
    uint64_t max_timer_drift_ns;
    uint64_t last_wake_latency_ns;
} flick_async_stats_t;

/* Monotonic clock in nanoseconds (`CLOCK_MONOTONIC`). */
uint64_t flick_async_now_ns(void);

/*
 * Register a one-shot monotonic timer (`delay_ns`) with exact-once callback `cb`.
 * Returns a non-zero generation-tagged timer token (0 on failure).
 */
uint64_t flick_async_timer_add(uint64_t delay_ns, flick_wake_cb cb, void *ctx);

/*
 * Cancel a timer token. Returns 1 if cancelled before firing (callback will not run),
 * or 0 if it already fired/completed.
 */
int flick_async_timer_cancel(uint64_t token);

/*
 * Interruptible real-time sleep driven by the epoll + timerfd reactor (releases the
 * CPU worker slot while parked; zero busy-polling; checks `*cancel_flag`).
 * Returns 1 if interrupted/cancelled, 0 if full duration elapsed.
 */
int32_t flick_async_sleep_ms_interruptible(double ms, volatile int32_t *cancel_flag);

/* Register one-shot non-blocking fd readiness interest (`FLICK_IO_READ | FLICK_IO_WRITE`). */
uint64_t flick_async_fd_wait(int fd, uint32_t events, uint64_t timeout_ns, flick_wake_cb cb, void *ctx);
int flick_async_fd_cancel(uint64_t token);

/*
 * Submit an unavoidable blocking foreign call to the bounded blocking-FFI pool (`#2571`).
 * `ctx` is retained until the foreign call actually finishes, even if the caller cancels
 * its wait early; `drop_ctx(ctx)` runs exactly once after both caller and foreign worker release.
 * Returns a handle (or NULL if rejected).
 */
typedef struct flick_blocking_call flick_blocking_call_t;
flick_blocking_call_t *flick_async_blocking_submit(
    flick_blocking_fn fn,
    flick_blocking_drop_fn drop_ctx,
    void *ctx
);

/* Wait for a blocking call with optional timeout (`timeout_ms < 0` = infinite) and cancel flag. */
int32_t flick_async_blocking_wait(
    flick_blocking_call_t *call,
    double timeout_ms,
    volatile int32_t *cancel_flag
);

/* Release caller's handle to a blocking call (safe even while foreign call is still in-flight). */
void flick_async_blocking_release(flick_blocking_call_t *call);

void flick_async_get_stats(flick_async_stats_t *out);
void flick_async_shutdown(void);

#ifdef __cplusplus
}
#endif

#endif
