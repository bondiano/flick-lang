/*
 * Versioned Runtime ABI Boundary implementation (#2531).
 *
 * Portable freestanding C99: compiles with zero libc/OS imports on wasm32 and
 * native targets, and has zero link-time dependency on arena.c or cps_frame.c.
 */
#include "flick_native.h"

struct flick_align_header { char c; flick_header_t x; };
struct flick_align_val { char c; flick_val_t x; };
struct flick_align_cps_frame { char c; flick_cps_frame_t x; };

static void (*g_boundary_cps_drop)(flick_cps_frame_t *frame) = NULL;
static flick_scope_live_fn g_boundary_scope_live = NULL;

void flick_boundary_set_cps_drop_hook(void (*drop_fn)(flick_cps_frame_t *frame)) {
    g_boundary_cps_drop = drop_fn;
}

void flick_boundary_set_scope_live_hook(flick_scope_live_fn live_fn) {
    g_boundary_scope_live = live_fn;
}

flick_boundary_layout_t flick_boundary_layout_current(void) {
    flick_boundary_layout_t layout;
    uint32_t ptr_bits = (uint32_t)(sizeof(void *) * 8u);
    layout.profile_id = ptr_bits == 32u
        ? (uint32_t)FLICK_PROFILE_WASM32_ILP32
        : (uint32_t)FLICK_PROFILE_NATIVE64_LP64;
    layout.pointer_bits = ptr_bits;
    layout.header_bytes = (uint32_t)sizeof(flick_header_t);
    layout.header_align = (uint32_t)offsetof(struct flick_align_header, x);
    layout.val_bytes = (uint32_t)sizeof(flick_val_t);
    layout.val_align = (uint32_t)offsetof(struct flick_align_val, x);
    layout.adt_fields_offset = (uint32_t)offsetof(flick_adt_t, fields);
    layout.closure_env_offset = (uint32_t)offsetof(flick_closure_t, env);
    layout.utf16_units_offset = (uint32_t)offsetof(flick_utf16_t, units);
    layout.cps_frame_bytes = (uint32_t)sizeof(flick_cps_frame_t);
    layout.cps_frame_align = (uint32_t)offsetof(struct flick_align_cps_frame, x);
    return layout;
}

flick_boundary_layout_t flick_boundary_layout_32(void) {
    flick_boundary_layout_t layout;
    layout.profile_id = (uint32_t)FLICK_PROFILE_WASM32_ILP32;
    layout.pointer_bits = 32u;
    layout.header_bytes = 20u;
    layout.header_align = 4u;
    layout.val_bytes = 16u;
    layout.val_align = 8u;
    layout.adt_fields_offset = 32u;
    layout.closure_env_offset = 32u;
    layout.utf16_units_offset = 28u;
    layout.cps_frame_bytes = 88u;
    layout.cps_frame_align = 8u;
    return layout;
}

flick_boundary_layout_t flick_boundary_layout_64(void) {
    flick_boundary_layout_t layout;
    layout.profile_id = (uint32_t)FLICK_PROFILE_NATIVE64_LP64;
    layout.pointer_bits = 64u;
    layout.header_bytes = 24u;
    layout.header_align = 8u;
    layout.val_bytes = 16u;
    layout.val_align = 8u;
    layout.adt_fields_offset = 32u;
    layout.closure_env_offset = 40u;
    layout.utf16_units_offset = 32u;
    layout.cps_frame_bytes = 104u;
    layout.cps_frame_align = 8u;
    return layout;
}

bool flick_boundary_layout_eq(
    const flick_boundary_layout_t *lhs,
    const flick_boundary_layout_t *rhs
) {
    if (lhs == NULL || rhs == NULL) {
        return false;
    }
    return lhs->profile_id == rhs->profile_id
        && lhs->pointer_bits == rhs->pointer_bits
        && lhs->header_bytes == rhs->header_bytes
        && lhs->header_align == rhs->header_align
        && lhs->val_bytes == rhs->val_bytes
        && lhs->val_align == rhs->val_align
        && lhs->adt_fields_offset == rhs->adt_fields_offset
        && lhs->closure_env_offset == rhs->closure_env_offset
        && lhs->utf16_units_offset == rhs->utf16_units_offset
        && lhs->cps_frame_bytes == rhs->cps_frame_bytes
        && lhs->cps_frame_align == rhs->cps_frame_align;
}

flick_boundary_table_t flick_boundary_table_init(uint32_t capabilities) {
    flick_boundary_table_t table;
    table.abi_version = FLICK_BOUNDARY_ABI_VERSION;
    table.capabilities = capabilities | FLICK_CAP_SCALAR;
    table.layout = flick_boundary_layout_current();
    if ((table.capabilities & FLICK_CAP_RC) != 0u) {
        table.rc_retain = flick_rc_retain;
        table.rc_release = flick_rc_release;
        table.val_retain = flick_val_retain;
        table.val_release = flick_val_release;
        table.rc_drop_reuse = flick_rc_drop_reuse;
    } else {
        table.rc_retain = NULL;
        table.rc_release = NULL;
        table.val_retain = NULL;
        table.val_release = NULL;
        table.rc_drop_reuse = NULL;
    }
    return table;
}

flick_error_t flick_boundary_check(
    const flick_boundary_table_t *table,
    const flick_boundary_layout_t *expected_layout,
    uint32_t required_caps
) {
    if (table == NULL) {
        return flick_error_make(
            FLICK_ERR_ABI_MISMATCH,
            1,
            "null runtime boundary table"
        );
    }
    if (table->abi_version != FLICK_BOUNDARY_ABI_VERSION) {
        return flick_error_make(
            FLICK_ERR_ABI_MISMATCH,
            (int32_t)table->abi_version,
            "incompatible Flick boundary ABI version"
        );
    }
    flick_boundary_layout_t ref = expected_layout != NULL
        ? *expected_layout
        : flick_boundary_layout_current();
    if (!flick_boundary_layout_eq(&table->layout, &ref)) {
        return flick_error_make(
            FLICK_ERR_LAYOUT_MISMATCH,
            (int32_t)table->layout.pointer_bits,
            "incompatible Flick boundary layout profile"
        );
    }
    if ((table->capabilities & required_caps) != required_caps) {
        return flick_error_make(
            FLICK_ERR_UNSUPPORTED_CAP,
            (int32_t)(required_caps & ~table->capabilities),
            "missing required Flick runtime boundary capability"
        );
    }
    if ((required_caps & FLICK_CAP_RC) != 0u) {
        if (table->rc_retain == NULL
            || table->rc_release == NULL
            || table->val_retain == NULL
            || table->val_release == NULL)
        {
            return flick_error_make(
                FLICK_ERR_ABI_MISMATCH,
                2,
                "RC capability declared without RC function table entries"
            );
        }
    }
    return flick_error_ok();
}

flick_call_outcome_t flick_call_outcome_return(flick_val_t value) {
    flick_call_outcome_t out;
    out.kind = FLICK_OUTCOME_RETURN;
    out.released = 0u;
    out.value = value;
    out.suspended_frame = NULL;
    out.error = flick_error_ok();
    out.interrupted_by_fiber = 0u;
    return out;
}

flick_call_outcome_t flick_call_outcome_suspend(flick_cps_frame_t *frame) {
    flick_call_outcome_t out;
    out.kind = FLICK_OUTCOME_SUSPEND;
    out.released = 0u;
    out.value = flick_val_unit();
    out.suspended_frame = frame;
    out.error = flick_error_ok();
    out.interrupted_by_fiber = 0u;
    return out;
}

flick_call_outcome_t flick_call_outcome_error(flick_error_t err) {
    flick_call_outcome_t out;
    out.kind = FLICK_OUTCOME_ERROR;
    out.released = 0u;
    out.value = flick_val_unit();
    out.suspended_frame = NULL;
    out.error = err;
    out.interrupted_by_fiber = 0u;
    return out;
}

flick_call_outcome_t flick_call_outcome_interrupted(uint64_t by_fiber) {
    flick_call_outcome_t out;
    out.kind = FLICK_OUTCOME_INTERRUPTED;
    out.released = 0u;
    out.value = flick_val_unit();
    out.suspended_frame = NULL;
    out.error = flick_error_make(FLICK_ERR_INTERRUPTED, 0, "interrupted");
    out.interrupted_by_fiber = by_fiber;
    return out;
}

void flick_call_outcome_release(flick_call_outcome_t *outcome) {
    if (outcome == NULL || outcome->released != 0u) {
        return;
    }
    outcome->released = 1u;
    if (outcome->kind == FLICK_OUTCOME_RETURN) {
        flick_val_release(outcome->value);
        outcome->value = flick_val_unit();
    } else if (outcome->kind == FLICK_OUTCOME_SUSPEND && outcome->suspended_frame != NULL) {
        flick_cps_frame_t *frame = outcome->suspended_frame;
        outcome->suspended_frame = NULL;
        if (g_boundary_cps_drop != NULL) {
            g_boundary_cps_drop(frame);
        } else {
            flick_rc_release(&frame->header);
        }
    }
}

static bool borrowed_scope_is_live(const flick_borrowed_view_t *view) {
    if (view->scope == NULL) {
        /* Unscoped call-frame borrow requires generation == 0. */
        return view->generation == 0u;
    }
    flick_scope_live_fn check = view->live_check != NULL
        ? view->live_check
        : g_boundary_scope_live;
    if (check == NULL) {
        /* Fail closed: never dereference a scoped borrow without liveness check. */
        return false;
    }
    return check(view->scope, view->generation);
}

flick_header_t *flick_borrowed_view_deref(
    flick_borrowed_view_t view,
    flick_error_t *err_out
) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    if (!borrowed_scope_is_live(&view)) {
        if (err_out != NULL) {
            *err_out = flick_error_make(
                FLICK_ERR_EXPIRED_HANDLE,
                1,
                "borrowed boundary handle expired before dereference"
            );
        }
        return NULL;
    }
    if (view.object == NULL) {
        if (err_out != NULL) {
            *err_out = flick_error_make(
                FLICK_ERR_INVALID_ARG,
                1,
                "null object in borrowed boundary view"
            );
        }
        return NULL;
    }
    if (view.expected_tag != 0u && view.object->tag != view.expected_tag) {
        if (err_out != NULL) {
            *err_out = flick_error_make(
                FLICK_ERR_LAYOUT_MISMATCH,
                (int32_t)view.object->tag,
                "incompatible object representation tag at boundary"
            );
        }
        return NULL;
    }
    return view.object;
}

flick_val_t flick_borrowed_view_retain(
    flick_borrowed_view_t view,
    flick_error_t *err_out
) {
    flick_header_t *obj = flick_borrowed_view_deref(view, err_out);
    if (obj == NULL) {
        return flick_val_unit();
    }
    return flick_val_obj(flick_rc_retain(obj));
}

void flick_transfer_guard_init(
    flick_transfer_guard_t *guard,
    flick_val_t *storage,
    uint32_t cap
) {
    if (guard == NULL) {
        return;
    }
    guard->items = storage;
    guard->len = 0u;
    guard->cap = storage != NULL ? cap : 0u;
}

flick_error_t flick_transfer_guard_push(
    flick_transfer_guard_t *guard,
    flick_val_t owned_val
) {
    if (guard == NULL || guard->items == NULL || guard->len >= guard->cap) {
        flick_val_release(owned_val);
        return flick_error_make(FLICK_ERR_OOM, 1, "transfer guard capacity exceeded");
    }
    guard->items[guard->len++] = owned_val;
    return flick_error_ok();
}

void flick_transfer_guard_commit(flick_transfer_guard_t *guard) {
    if (guard != NULL) {
        guard->len = 0u;
    }
}

void flick_transfer_guard_rollback(flick_transfer_guard_t *guard) {
    if (guard == NULL || guard->items == NULL) {
        return;
    }
    while (guard->len > 0u) {
        guard->len -= 1u;
        flick_val_release(guard->items[guard->len]);
        guard->items[guard->len] = flick_val_unit();
    }
}
