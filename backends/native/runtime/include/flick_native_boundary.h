/*
 * Versioned Runtime ABI Boundary Contract (#2531).
 *
 * Shared across the VM Engine (`FlatHeap` adapter), AOT native/wasm32 modules,
 * and standalone C libraries. Compiles freestanding C99 with zero OS or libc
 * dependencies; depends only on `rc.c` when managed values are transferred.
 */
#ifndef FLICK_NATIVE_BOUNDARY_H
#define FLICK_NATIVE_BOUNDARY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define FLICK_BOUNDARY_ABI_VERSION 1u

typedef enum flick_profile_id {
    FLICK_PROFILE_WASM32_ILP32 = 1u,
    FLICK_PROFILE_NATIVE64_LP64 = 2u
} flick_profile_id_t;

/* Linkable runtime subset capabilities negotiated before boundary calls. */
enum {
    FLICK_CAP_NONE = 0u,
    FLICK_CAP_SCALAR = 1u << 0,
    FLICK_CAP_RC = 1u << 1,
    FLICK_CAP_UTF16 = 1u << 2,
    FLICK_CAP_CPS = 1u << 3,
    FLICK_CAP_SCOPES = 1u << 4,
    FLICK_CAP_EFFECTS = 1u << 5,
    FLICK_CAP_POSIX_HOST = 1u << 6
};

/* Target-specific object and value layout metrics checked prior to calls. */
typedef struct flick_boundary_layout {
    uint32_t profile_id;
    uint32_t pointer_bits;
    uint32_t header_bytes;
    uint32_t header_align;
    uint32_t val_bytes;
    uint32_t val_align;
    uint32_t adt_fields_offset;
    uint32_t closure_env_offset;
    uint32_t utf16_units_offset;
    uint32_t cps_frame_bytes;
    uint32_t cps_frame_align;
} flick_boundary_layout_t;

/* Versioned runtime boundary table exchanged between caller and callee. */
typedef struct flick_boundary_table {
    uint32_t abi_version;
    uint32_t capabilities;
    flick_boundary_layout_t layout;
    flick_header_t *(*rc_retain)(flick_header_t *obj);
    void (*rc_release)(flick_header_t *obj);
    flick_val_t (*val_retain)(flick_val_t val);
    void (*val_release)(flick_val_t val);
    flick_header_t *(*rc_drop_reuse)(flick_header_t *obj);
} flick_boundary_table_t;

/* Explicit four-outcome contract across every non-scalar boundary call. */
typedef enum flick_call_outcome_kind {
    FLICK_OUTCOME_RETURN = 0,
    FLICK_OUTCOME_SUSPEND = 1,
    FLICK_OUTCOME_ERROR = 2,
    FLICK_OUTCOME_INTERRUPTED = 3
} flick_call_outcome_kind_t;

typedef struct flick_call_outcome {
    flick_call_outcome_kind_t kind;
    uint32_t released;
    flick_val_t value;
    flick_cps_frame_t *suspended_frame;
    flick_error_t error;
    uint64_t interrupted_by_fiber;
} flick_call_outcome_t;

/*
 * Borrowed view across a call or region boundary.
 * Dereferencing or promoting validates scope/generation liveness and optional
 * object tag BEFORE touching `object`.
 */
typedef bool (*flick_scope_live_fn)(const flick_scope_t *scope, uint64_t generation);

typedef struct flick_borrowed_view {
    const flick_scope_t *scope;
    uint64_t generation;
    flick_header_t *object;
    uint16_t expected_tag; /* 0 accepts any live flick_tag_t */
    uint16_t reserved;
    flick_scope_live_fn live_check;
} flick_borrowed_view_t;

/*
 * Transactional transfer guard: tracks retained values transferred into an
 * aggregate so a mid-transfer error rolls back every already-transferred item
 * in LIFO order with zero leaks.
 */
typedef struct flick_transfer_guard {
    flick_val_t *items;
    uint32_t len;
    uint32_t cap;
} flick_transfer_guard_t;

/* Layout inspection and pre-call ABI/layout/capability verification. */
flick_boundary_layout_t flick_boundary_layout_current(void);
flick_boundary_layout_t flick_boundary_layout_32(void);
flick_boundary_layout_t flick_boundary_layout_64(void);
bool flick_boundary_layout_eq(
    const flick_boundary_layout_t *lhs,
    const flick_boundary_layout_t *rhs
);

flick_boundary_table_t flick_boundary_table_init(uint32_t capabilities);
flick_error_t flick_boundary_check(
    const flick_boundary_table_t *table,
    const flick_boundary_layout_t *expected_layout,
    uint32_t required_caps
);

/* Optional hooks registered by cps_frame.c / arena.c without circular deps. */
void flick_boundary_set_cps_drop_hook(void (*drop_fn)(flick_cps_frame_t *frame));
void flick_boundary_set_scope_live_hook(flick_scope_live_fn live_fn);

/* Four-outcome constructors and idempotent single-release teardown. */
flick_call_outcome_t flick_call_outcome_return(flick_val_t value);
flick_call_outcome_t flick_call_outcome_suspend(flick_cps_frame_t *frame);
flick_call_outcome_t flick_call_outcome_error(flick_error_t err);
flick_call_outcome_t flick_call_outcome_interrupted(uint64_t by_fiber);
void flick_call_outcome_release(flick_call_outcome_t *outcome);

/* Safe borrowed-view inspection and explicit borrow -> owned promotion. */
flick_header_t *flick_borrowed_view_deref(
    flick_borrowed_view_t view,
    flick_error_t *err_out
);
flick_val_t flick_borrowed_view_retain(
    flick_borrowed_view_t view,
    flick_error_t *err_out
);

/* Transactional rollback helpers for multi-field aggregate transfers. */
void flick_transfer_guard_init(
    flick_transfer_guard_t *guard,
    flick_val_t *storage,
    uint32_t cap
);
flick_error_t flick_transfer_guard_push(
    flick_transfer_guard_t *guard,
    flick_val_t owned_val
);
void flick_transfer_guard_commit(flick_transfer_guard_t *guard);
void flick_transfer_guard_rollback(flick_transfer_guard_t *guard);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_BOUNDARY_H */
