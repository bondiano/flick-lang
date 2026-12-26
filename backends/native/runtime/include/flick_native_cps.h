/*
 * Compact one-shot continuation frames, bounded reuse pool, bounded-stack
 * trampoline dispatch, and async cancellation/settlement for LLVM selective CPS (#2532).
 *
 * Portable C99: compiles on native POSIX hosts and freestanding wasm32-unknown-unknown.
 */
#ifndef FLICK_NATIVE_CPS_H
#define FLICK_NATIVE_CPS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Default upper bound on retained pooled frame bytes (64 KiB). */
#define FLICK_CONT_POOL_DEFAULT_MAX_BYTES ((size_t)65536u)

typedef enum flick_frame_state {
    FLICK_FRAME_ACTIVE = 0,
    FLICK_FRAME_RESUMED = 1,
    FLICK_FRAME_CANCELLED = 2,
    FLICK_FRAME_DROPPED = 3
} flick_frame_state_t;

typedef enum flick_cps_tag {
    FLICK_CPS_DONE = 0,
    FLICK_CPS_SUSPEND = 1,
    FLICK_CPS_ERROR = 2
} flick_cps_tag_t;

typedef struct flick_cps_frame flick_cps_frame_t;

/* Compact return value of a selective-CPS step function. */
typedef struct flick_cps_res {
    int32_t tag;               /* flick_cps_tag_t: 0=DONE, 1=SUSPEND, 2=ERROR */
    int32_t err_code;          /* flick_error_kind_t when tag == FLICK_CPS_ERROR */
    uint64_t val_bits;         /* return value bits when DONE; arg bits when SUSPEND */
    flick_cps_frame_t *frame;  /* NULL when DONE (0 heap allocs!); head frame when SUSPEND */
} flick_cps_res_t;

typedef int32_t (*flick_cps_step_fn)(
    flick_cps_frame_t *frame,
    uint64_t resume_bits,
    flick_cps_res_t *out
);

typedef void (*flick_cps_drop_slots_fn)(flick_cps_frame_t *frame);

/*
 * Compact continuation frame with inline `slots[live_slots]` payload immediately
 * following the fixed header (single allocation, zero dead-local padding).
 */
struct flick_cps_frame {
    flick_header_t header;
    flick_cps_step_fn resume_fn;
    flick_cps_drop_slots_fn drop_slots;
    flick_cps_frame_t *parent;
    flick_scope_t *owner_scope;
    uint64_t owner_generation;
    uint64_t effect_id;
    uint64_t arg_bits;
    uint32_t op_id;
    uint32_t resume_state;
    uint32_t live_slots;
    uint32_t frame_bytes;
    uint32_t state;            /* flick_frame_state_t */
    uint32_t host_pending;     /* >0 while an external async registration still references frame */
    /* Inline uint64_t slots[live_slots] starts here (8-byte aligned). */
};

typedef struct flick_cont_stats {
    uint64_t frames_allocated;
    uint64_t frames_reused;
    uint64_t frames_freed;
    uint64_t live_frames;
    uint64_t peak_live_frames;
    uint64_t pooled_frames;
    uint64_t pooled_bytes;
    uint64_t peak_retained_bytes;
    uint64_t total_resumes;
    uint64_t double_resumes;
    uint64_t cancellations;
    uint64_t stale_callbacks;
    uint64_t trampoline_steps;
} flick_cont_stats_t;

typedef struct flick_cps_async_reg {
    flick_cps_frame_t *frame;
    flick_scope_t *owner_scope;
    uint64_t owner_generation;
    uint32_t settled;          /* 0 = pending, 1 = settled */
    uint32_t reserved;
} flick_cps_async_reg_t;

/* Optional telemetry and bounded pool configuration. */
flick_cont_stats_t flick_cont_stats(void);
void flick_cont_stats_reset(void);
void flick_cont_pool_set_limit(size_t max_bytes);
void flick_cont_pool_drain(void);

/* Allocates (or reuses from bounded pool) a compact frame holding exactly `live_slots` 64-bit slots. */
flick_cps_frame_t *flick_cps_frame_alloc(
    flick_cps_step_fn resume_fn,
    uint32_t resume_state,
    uint32_t live_slots,
    flick_cps_drop_slots_fn drop_slots
);

/* Returns pointer to inline slot `index` (`0 <= index < frame->live_slots`). */
uint64_t *flick_cps_frame_slot_ptr(flick_cps_frame_t *frame, uint32_t index);

/* Attaches suspended operation identity (`effect_id`, `op_id`, `arg_bits`) onto `frame`. */
void flick_cps_frame_set_suspend(
    flick_cps_frame_t *frame,
    uint64_t effect_id,
    uint32_t op_id,
    uint64_t arg_bits
);

/* Accessors used by LLVM IR handler dispatch without hardcoding C struct offsets. */
uint64_t flick_cps_frame_effect_id(const flick_cps_frame_t *frame);
uint32_t flick_cps_frame_op_id(const flick_cps_frame_t *frame);
uint64_t flick_cps_frame_arg_bits(const flick_cps_frame_t *frame);
uint32_t flick_cps_frame_resume_state(const flick_cps_frame_t *frame);
uint32_t flick_cps_frame_live_slots(const flick_cps_frame_t *frame);
uint32_t flick_cps_frame_bytes(const flick_cps_frame_t *frame);

/* Links an outer caller frame as parent of an inner suspended chain (transfers ownership). */
flick_cps_frame_t *flick_cps_frame_push_parent(
    flick_cps_frame_t *inner_head,
    flick_cps_frame_t *outer_frame
);

typedef flick_owner_state_t (*flick_cps_owner_state_fn)(const flick_scope_t *scope);

/* Registers the scoped-owner state query callback (e.g. `flick_scope_state`) when arenas are linked. */
void flick_cps_set_owner_state_query(flick_cps_owner_state_fn fn);

/* Attaches an owner scope guard to `frame` so closed owners are never resurrected. */
void flick_cps_frame_bind_owner(
    flick_cps_frame_t *frame,
    flick_scope_t *scope,
    uint64_t generation
);

/*
 * Drives a one-shot continuation chain in a bounded-stack trampoline loop until
 * either the chain finishes (FLICK_CPS_DONE), suspends again (FLICK_CPS_SUSPEND),
 * or fails (FLICK_CPS_ERROR, e.g. FLICK_ERR_DOUBLE_RESUME / FLICK_ERR_CLOSED_OWNER).
 * Writes result into `out` and returns `out->tag` (portable across x86_64/aarch64/wasm32).
 */
int32_t flick_cps_frame_drive(
    flick_cps_frame_t *frame,
    uint64_t resume_bits,
    flick_cps_res_t *out
);

/* Cancels an active continuation chain, running LIFO slot cleanup exactly once. */
flick_error_t flick_cps_frame_cancel(flick_cps_frame_t *frame);

/* Drops an unused (or already-consumed) continuation reference cleanly. */
void flick_cps_frame_drop(flick_cps_frame_t *frame);

/* One-shot async host hand-off: register, complete (immediate or delayed), or cancel. */
flick_error_t flick_cps_async_register(
    flick_cps_frame_t *frame,
    flick_scope_t *owner_scope,
    uint64_t owner_generation,
    flick_cps_async_reg_t *out_reg
);
int32_t flick_cps_async_complete(
    flick_cps_async_reg_t *reg,
    uint64_t value_bits,
    flick_cps_res_t *out
);
flick_error_t flick_cps_async_cancel(flick_cps_async_reg_t *reg);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_CPS_H */
