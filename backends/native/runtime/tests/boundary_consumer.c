/*
 * Independent C99 boundary consumer for #2531 (Versioned Runtime ABI Boundary).
 *
 * Verifies:
 * - Versioned boundary table & capability negotiation before any call/deref
 * - 64-bit vs 32-bit layout profile validation & mismatch rejection
 * - Bidirectional round-trip of scalar, captured managed closure, nested ADT
 * - Aliasing (shared object released once per owner, finalizer runs once)
 * - Retained callback outliving an inner call and expiring on scope close
 * - Suspending callee (both resume-to-return and cancel-with-LIFO-drop paths)
 * - Atomic rollback on mid-aggregate transfer failure (zero leaks)
 * - Cancellation during cleanup (exactly one release on all exits)
 * - Wrong ABI version, expired handle, and bad tag rejected before dereference
 */
#include "flick_native.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond, msg)                                                           \
    do {                                                                           \
        if (!(cond)) {                                                             \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, (msg));        \
            return 1;                                                              \
        }                                                                          \
    } while (0)

typedef struct drop_tracker {
    int drops;
    int32_t tag;
} drop_tracker_t;

static void track_foreign_drop(void *payload) {
    drop_tracker_t *tr = (drop_tracker_t *)payload;
    if (tr != NULL) {
        tr->drops += 1;
    }
}

/* Closure entry: adds captured i32 + UTF-16 len + arg i32. */
static flick_val_t captured_closure_entry(
    const flick_closure_t *self,
    flick_val_t arg,
    flick_error_t *err_out
) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    int32_t base = self->env[0].as.i32;
    const flick_utf16_t *label = (const flick_utf16_t *)self->env[1].as.obj;
    int32_t len = (int32_t)flick_utf16_len(label);
    return flick_val_i32(flick_i32_add(flick_i32_add(base, len), arg.as.i32));
}

/*
 * Simulated Flick callee accepting a validated boundary table and an owned
 * nested ADT: Node(scalar, Inner(closure, utf16)).
 * Returns a new nested ADT back across the boundary (Flick -> Host).
 */
static flick_call_outcome_t flick_callee_roundtrip(
    const flick_boundary_table_t *table,
    flick_val_t incoming
) {
    flick_boundary_layout_t expected = flick_boundary_layout_current();
    flick_error_t err = flick_boundary_check(
        table,
        &expected,
        FLICK_CAP_SCALAR | FLICK_CAP_RC | FLICK_CAP_UTF16
    );
    if (err.kind != FLICK_OK) {
        flick_val_release(incoming);
        return flick_call_outcome_error(err);
    }
    if (incoming.kind != FLICK_VAL_OBJ || incoming.as.obj == NULL
        || incoming.as.obj->tag != FLICK_TAG_ADT)
    {
        flick_val_release(incoming);
        return flick_call_outcome_error(
            flick_error_make(FLICK_ERR_LAYOUT_MISMATCH, 1, "expected outer ADT")
        );
    }

    const flick_adt_t *outer = (const flick_adt_t *)incoming.as.obj;
    int32_t x = flick_adt_field_borrow(outer, 0u).as.i32;
    const flick_adt_t *inner = (const flick_adt_t *)flick_adt_field_borrow(outer, 1u).as.obj;
    flick_closure_t *cls = (flick_closure_t *)flick_adt_field_borrow(inner, 0u).as.obj;
    const flick_utf16_t *text = (const flick_utf16_t *)flick_adt_field_borrow(inner, 1u).as.obj;

    flick_error_t call_err = flick_error_ok();
    flick_val_t computed = flick_closure_call(cls, flick_val_i32(x), &call_err);
    if (call_err.kind != FLICK_OK) {
        flick_val_release(incoming);
        return flick_call_outcome_error(call_err);
    }

    flick_utf16_t *suffix = flick_utf16_from_ascii(":ok", 3u);
    flick_utf16_t *joined = flick_utf16_concat(text, suffix);
    flick_rc_release(&suffix->header);

    /* Retain closure to return it back inside a nested output ADT. */
    flick_val_t inner_fields[2] = {
        flick_val_obj(flick_rc_retain(&cls->header)),
        flick_val_obj(&joined->header)
    };
    flick_adt_t *out_inner = flick_adt_new(11u, 2u, inner_fields);

    flick_val_t outer_fields[2] = {computed, flick_val_obj(&out_inner->header)};
    flick_adt_t *out_outer = flick_adt_new(10u, 2u, outer_fields);

    flick_val_release(incoming);
    return flick_call_outcome_return(flick_val_obj(&out_outer->header));
}

static int test_version_layout_and_pre_deref_refusal(void) {
    flick_alloc_stats_reset();
    flick_boundary_layout_t cur = flick_boundary_layout_current();
    flick_boundary_layout_t p32 = flick_boundary_layout_32();
    flick_boundary_layout_t p64 = flick_boundary_layout_64();

    if (sizeof(void *) == 8u) {
        CHECK(flick_boundary_layout_eq(&cur, &p64), "64-bit host must match profile_64");
        CHECK(!flick_boundary_layout_eq(&cur, &p32), "64-bit must differ from profile_32");
    } else {
        CHECK(flick_boundary_layout_eq(&cur, &p32), "32-bit host must match profile_32");
    }

    /* Wrong ABI version rejected before call/deref. */
    flick_boundary_table_t bad_ver = flick_boundary_table_init(FLICK_CAP_RC);
    bad_ver.abi_version = 99u;
    flick_error_t err = flick_boundary_check(&bad_ver, &cur, FLICK_CAP_RC);
    CHECK(err.kind == FLICK_ERR_ABI_MISMATCH, "wrong ABI version must fail");

    /* Wrong 32-bit vs 64-bit layout rejected before call/deref. */
    flick_boundary_table_t bad_layout = flick_boundary_table_init(FLICK_CAP_RC);
    bad_layout.layout = (sizeof(void *) == 8u) ? p32 : p64;
    err = flick_boundary_check(&bad_layout, &cur, FLICK_CAP_RC);
    CHECK(err.kind == FLICK_ERR_LAYOUT_MISMATCH, "wrong layout profile must fail");

    /* Missing capability rejected before call/deref. */
    flick_boundary_table_t scalar_only = flick_boundary_table_init(FLICK_CAP_SCALAR);
    err = flick_boundary_check(&scalar_only, &cur, FLICK_CAP_RC | FLICK_CAP_CPS);
    CHECK(err.kind == FLICK_ERR_UNSUPPORTED_CAP, "missing capability must fail");

    /* Expired scope handle rejected BEFORE dereferencing invalid sentinel pointer! */
    flick_scope_t *scope = flick_scope_open(NULL);
    uint64_t live_gen = flick_scope_generation(scope);
    flick_exit_t closed = flick_scope_close(scope, flick_exit_ok(flick_val_unit()));
    flick_exit_release(&closed);

    flick_borrowed_view_t expired;
    expired.scope = scope;
    expired.generation = live_gen;
    /* Deliberately unmapped non-NULL sentinel: any dereference would segfault. */
    expired.object = (flick_header_t *)(uintptr_t)0x10u;
    expired.expected_tag = FLICK_TAG_ADT;
    expired.reserved = 0u;
    expired.live_check = flick_scope_generation_live;

    flick_error_t deref_err = flick_error_ok();
    CHECK(flick_borrowed_view_deref(expired, &deref_err) == NULL, "expired view must return NULL");
    CHECK(deref_err.kind == FLICK_ERR_EXPIRED_HANDLE, "expired view must report EXPIRED_HANDLE");
    flick_scope_destroy(scope);

    /* Wrong tag rejected on live borrowed view. */
    flick_utf16_t *s = flick_utf16_from_ascii("hi", 2u);
    flick_borrowed_view_t wrong_tag;
    wrong_tag.scope = NULL;
    wrong_tag.generation = 0u;
    wrong_tag.object = &s->header;
    wrong_tag.expected_tag = FLICK_TAG_ADT;
    wrong_tag.reserved = 0u;
    wrong_tag.live_check = NULL;
    CHECK(flick_borrowed_view_deref(wrong_tag, &deref_err) == NULL, "wrong tag must fail");
    CHECK(deref_err.kind == FLICK_ERR_LAYOUT_MISMATCH, "wrong tag must report LAYOUT_MISMATCH");
    flick_rc_release(&s->header);

    CHECK(flick_alloc_stats().live_allocations == 0u, "zero leaks after validation tests");
    return 0;
}

static int test_roundtrip_and_aliasing(void) {
    flick_alloc_stats_reset();
    flick_boundary_table_t table = flick_boundary_table_init(
        FLICK_CAP_RC | FLICK_CAP_UTF16 | FLICK_CAP_CPS | FLICK_CAP_SCOPES
    );

    drop_tracker_t tracker = {0, 42};
    flick_foreign_box_t *box = flick_foreign_new(&tracker, track_foreign_drop);
    flick_utf16_t *shared_str = flick_utf16_from_ascii("bridge", 6u);

    /* Capture scalar 10 + shared UTF-16 + tracked foreign box inside a closure. */
    flick_val_t caps[3] = {
        flick_val_i32(10),
        flick_val_obj(flick_rc_retain(&shared_str->header)),
        flick_val_obj(&box->header)
    };
    flick_closure_t *cls = flick_closure_new(captured_closure_entry, 1u, 3u, caps);

    /* Alias shared_str in both the closure capture and the nested ADT! */
    CHECK(shared_str->header.rc == 2u, "aliased string must have rc == 2");
    flick_val_t inner_fields[2] = {
        flick_val_obj(&cls->header),
        flick_val_obj(&shared_str->header)
    };
    flick_adt_t *inner = flick_adt_new(2u, 2u, inner_fields);
    flick_val_t outer_fields[2] = {flick_val_i32(26), flick_val_obj(&inner->header)};
    flick_adt_t *outer = flick_adt_new(1u, 2u, outer_fields);

    /* Host -> Flick -> Host bidirectional round-trip. */
    flick_call_outcome_t out = flick_callee_roundtrip(&table, flick_val_obj(&outer->header));
    CHECK(out.kind == FLICK_OUTCOME_RETURN, "roundtrip must return");
    CHECK(tracker.drops == 0, "captured foreign payload still live in returned closure");

    const flick_adt_t *ret_outer = (const flick_adt_t *)out.value.as.obj;
    /* 10 (captured) + 6 ("bridge") + 26 (arg) == 42 */
    CHECK(flick_adt_field_borrow(ret_outer, 0u).as.i32 == 42, "closure roundtrip sum mismatch");
    const flick_adt_t *ret_inner =
        (const flick_adt_t *)flick_adt_field_borrow(ret_outer, 1u).as.obj;
    const flick_utf16_t *ret_str =
        (const flick_utf16_t *)flick_adt_field_borrow(ret_inner, 1u).as.obj;
    flick_utf16_t *want_str = flick_utf16_from_ascii("bridge:ok", 9u);
    CHECK(flick_utf16_eq(ret_str, want_str), "UTF-16 roundtrip mismatch");
    flick_rc_release(&want_str->header);

    /* Idempotent release drops returned aggregate + captured foreign payload exactly once. */
    flick_call_outcome_release(&out);
    flick_call_outcome_release(&out);
    CHECK(tracker.drops == 1, "foreign payload must be dropped exactly once");
    CHECK(flick_alloc_stats().live_allocations == 0u, "zero leaks after roundtrip + aliasing");
    return 0;
}

/* CPS callee that captures a retained foreign box in slot 0 and suspends once. */
static void suspend_frame_drop_slots(flick_cps_frame_t *frame) {
    uint64_t *slot0 = flick_cps_frame_slot_ptr(frame, 0u);
    if (*slot0 != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)(*slot0));
        *slot0 = 0u;
    }
}

static int32_t suspend_step_fn(
    flick_cps_frame_t *frame,
    uint64_t resume_bits,
    flick_cps_res_t *out
) {
    uint64_t *slot0 = flick_cps_frame_slot_ptr(frame, 0u);
    int32_t saved = (int32_t)(*flick_cps_frame_slot_ptr(frame, 1u));
    flick_rc_release((flick_header_t *)(uintptr_t)(*slot0));
    *slot0 = 0u;
    out->tag = FLICK_CPS_DONE;
    out->err_code = FLICK_OK;
    out->val_bits = (uint64_t)(uint32_t)flick_i32_add(saved, (int32_t)resume_bits);
    out->frame = NULL;
    return FLICK_CPS_DONE;
}

static flick_call_outcome_t start_suspending_callee(drop_tracker_t *tracker, int32_t base) {
    flick_foreign_box_t *box = flick_foreign_new(tracker, track_foreign_drop);
    flick_cps_frame_t *f = flick_cps_frame_alloc(
        suspend_step_fn,
        1u,
        2u,
        suspend_frame_drop_slots
    );
    flick_cps_frame_set_suspend(f, 77u, 1u, (uint64_t)(uint32_t)base);
    *flick_cps_frame_slot_ptr(f, 0u) = (uint64_t)(uintptr_t)&box->header;
    *flick_cps_frame_slot_ptr(f, 1u) = (uint64_t)(uint32_t)base;
    return flick_call_outcome_suspend(f);
}

static int test_suspending_callee_resume_and_cancel(void) {
    flick_alloc_stats_reset();
    flick_cont_stats_reset();
    flick_boundary_set_cps_drop_hook(flick_cps_frame_drop);

    /* Path A: suspend -> resume -> DONE. */
    drop_tracker_t tr_resume = {0, 1};
    flick_call_outcome_t sus_a = start_suspending_callee(&tr_resume, 100);
    CHECK(sus_a.kind == FLICK_OUTCOME_SUSPEND && tr_resume.drops == 0, "suspended frame holds box");
    flick_cps_res_t res_a;
    int32_t tag = flick_cps_frame_drive(sus_a.suspended_frame, 23u, &res_a);
    sus_a.suspended_frame = NULL;
    sus_a.released = 1u;
    CHECK(tag == FLICK_CPS_DONE && (int32_t)res_a.val_bits == 123, "resumed value mismatch");
    CHECK(tr_resume.drops == 1, "resume must release captured box once");

    /* Path B: suspend -> cancelled/dropped without resume -> LIFO slot drop once. */
    drop_tracker_t tr_cancel = {0, 2};
    flick_call_outcome_t sus_b = start_suspending_callee(&tr_cancel, 50);
    CHECK(sus_b.kind == FLICK_OUTCOME_SUSPEND && tr_cancel.drops == 0, "slot live before cancel");
    flick_call_outcome_release(&sus_b);
    flick_call_outcome_release(&sus_b);
    CHECK(tr_cancel.drops == 1, "cancelled frame must release captured box exactly once");

    flick_cont_pool_drain();
    CHECK(flick_cont_stats().live_frames == 0u, "zero live CPS frames required");
    CHECK(flick_alloc_stats().live_allocations == 0u, "zero live RC allocations required");
    return 0;
}

typedef struct retained_cb_env {
    flick_val_t captured;
    int calls;
} retained_cb_env_t;

static flick_error_t retained_cb_invoke(flick_val_t arg, void *ud, flick_val_t *res) {
    retained_cb_env_t *env = (retained_cb_env_t *)ud;
    env->calls += 1;
    const flick_utf16_t *prefix = (const flick_utf16_t *)env->captured.as.obj;
    if (res != NULL) {
        *res = flick_val_i32((int32_t)flick_utf16_len(prefix) + arg.as.i32);
    }
    flick_val_release(arg);
    return flick_error_ok();
}

static flick_cause_t release_cb_env_finalizer(const flick_exit_t *outcome, void *ud) {
    (void)outcome;
    retained_cb_env_t *env = (retained_cb_env_t *)ud;
    flick_val_release(env->captured);
    env->captured = flick_val_unit();
    return flick_cause_empty();
}

static int test_retained_callback_rollback_and_cancel_cleanup(void) {
    flick_alloc_stats_reset();
    flick_boundary_set_scope_live_hook(flick_scope_generation_live);

    /* 1. Retained callback outlives inner call, expires cleanly when scope closes. */
    flick_scope_t *scope = flick_scope_open(NULL);
    uint64_t gen = flick_scope_generation(scope);
    flick_utf16_t *msg = flick_utf16_from_ascii("async", 5u);

    flick_borrowed_view_t view;
    view.scope = scope;
    view.generation = gen;
    view.object = &msg->header;
    view.expected_tag = FLICK_TAG_UTF16;
    view.reserved = 0u;
    view.live_check = NULL;

    flick_error_t err = flick_error_ok();
    flick_val_t promoted = flick_borrowed_view_retain(view, &err);
    CHECK(err.kind == FLICK_OK && msg->header.rc == 2u, "borrow promotion must retain");
    /* Drop original inner-frame reference: promoted callback still owns the string! */
    flick_rc_release(&msg->header);

    retained_cb_env_t cb_env;
    cb_env.captured = promoted;
    cb_env.calls = 0;

    flick_callback_handle_t cb_handle;
    CHECK(
        flick_callback_register(scope, retained_cb_invoke, &cb_env, false, &cb_handle).kind
            == FLICK_OK,
        "retained callback registration failed"
    );
    (void)flick_scope_defer(scope, release_cb_env_finalizer, &cb_env);

    flick_val_t cb_out = flick_val_unit();
    CHECK(
        flick_callback_invoke(cb_handle, flick_val_i32(7), &cb_out).kind == FLICK_OK
            && cb_out.as.i32 == 12,
        "retained callback invocation failed"
    );

    /* 2. Failed mid-aggregate transfer rolls back already-transferred elements cleanly. */
    flick_scope_t *dead_scope = flick_scope_open(NULL);
    uint64_t dead_gen = flick_scope_generation(dead_scope);
    flick_exit_t dead_ex = flick_scope_close(dead_scope, flick_exit_ok(flick_val_unit()));
    flick_exit_release(&dead_ex);

    drop_tracker_t tr_rollback = {0, 99};
    flick_val_t guard_storage[4];
    flick_transfer_guard_t guard;
    flick_transfer_guard_init(&guard, guard_storage, 4u);

    flick_foreign_box_t *f0 = flick_foreign_new(&tr_rollback, track_foreign_drop);
    flick_utf16_t *f1 = flick_utf16_from_ascii("partial", 7u);
    CHECK(flick_transfer_guard_push(&guard, flick_val_obj(&f0->header)).kind == FLICK_OK, "push 0");
    CHECK(flick_transfer_guard_push(&guard, flick_val_obj(&f1->header)).kind == FLICK_OK, "push 1");

    /* Field 2 comes from an expired scope -> fails transfer -> rollback! */
    flick_borrowed_view_t bad_field;
    bad_field.scope = dead_scope;
    bad_field.generation = dead_gen;
    bad_field.object = (flick_header_t *)(uintptr_t)0x20u;
    bad_field.expected_tag = FLICK_TAG_ADT;
    bad_field.reserved = 0u;
    bad_field.live_check = NULL;
    (void)flick_borrowed_view_retain(bad_field, &err);
    CHECK(err.kind == FLICK_ERR_EXPIRED_HANDLE, "expired field must fail transfer");
    flick_transfer_guard_rollback(&guard);
    CHECK(tr_rollback.drops == 1, "rollback must release partial fields once");
    flick_scope_destroy(dead_scope);

    /* 3. Cancellation during cleanup: scope closes with interruption cause + pending callback. */
    drop_tracker_t tr_cancel_val = {0, 55};
    flick_foreign_box_t *ret_box = flick_foreign_new(&tr_cancel_val, track_foreign_drop);
    flick_call_outcome_t intr_out = flick_call_outcome_interrupted(7u);
    flick_exit_t scope_ex = flick_scope_close(
        scope,
        flick_exit_fail(flick_cause_int(intr_out.interrupted_by_fiber))
    );
    CHECK(!scope_ex.is_ok && flick_cause_is_only_int(&scope_ex.cause), "interrupted scope exit");
    flick_exit_release(&scope_ex);
    flick_call_outcome_release(&intr_out);

    /* Late callback after cancellation/close is rejected without running user code. */
    flick_val_t late_arg = flick_val_obj(&ret_box->header);
    flick_error_t late_err = flick_callback_invoke(cb_handle, late_arg, &cb_out);
    CHECK(late_err.kind == FLICK_ERR_EXPIRED_HANDLE, "late callback after close must fail");
    CHECK(cb_env.calls == 1, "expired callback must not execute");
    CHECK(tr_cancel_val.drops == 1, "rejected late callback must release argument once");

    flick_scope_destroy(scope);
    CHECK(flick_alloc_stats().live_allocations == 0u, "zero live allocations after cleanup cancel");
    return 0;
}

int main(void) {
    if (test_version_layout_and_pre_deref_refusal() != 0) {
        return 1;
    }
    if (test_roundtrip_and_aliasing() != 0) {
        return 1;
    }
    if (test_suspending_callee_resume_and_cancel() != 0) {
        return 1;
    }
    if (test_retained_callback_rollback_and_cancel_cleanup() != 0) {
        return 1;
    }
    printf("boundary_consumer: all #2531 checks PASS\n");
    return 0;
}
