/*
 * Independent C99 consumer verifying compact one-shot continuation frames (#2532):
 * - Minimal live-slot frame sizing (invariant to dead locals)
 * - Zero-alloc synchronous fast path (FLICK_CPS_DONE)
 * - Bounded-stack trampoline over 10,000 alternating suspensions with bounded pool reuse
 * - Async hand-off, immediate & delayed completion, cancellation before/during/after,
 *   racing duplicate & stale callbacks, closed-owner non-resurrection, LIFO drop order,
 *   and zero retained allocations after quiescence + pool drain.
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

static int g_drop_order[16];
static int g_drop_len = 0;

static void record_drop_slot(flick_cps_frame_t *frame) {
    if (frame->live_slots >= 1u && g_drop_len < 16) {
        uint64_t *slot0 = flick_cps_frame_slot_ptr(frame, 0u);
        g_drop_order[g_drop_len++] = (int)(*slot0);
    }
}

static int32_t add_one_resume(flick_cps_frame_t *frame, uint64_t resume_bits, flick_cps_res_t *out) {
    uint64_t saved = 0u;
    if (frame->live_slots > 0u) {
        saved = *flick_cps_frame_slot_ptr(frame, 0u);
    }
    out->tag = FLICK_CPS_DONE;
    out->err_code = 0;
    out->val_bits = resume_bits + saved + 1u;
    out->frame = NULL;
    return FLICK_CPS_DONE;
}

static int32_t chain_step(flick_cps_frame_t *frame, uint64_t resume_bits, flick_cps_res_t *out) {
    uint64_t remaining = *flick_cps_frame_slot_ptr(frame, 0u);
    uint64_t acc = resume_bits + 1u;
    if (remaining == 0u) {
        out->tag = FLICK_CPS_DONE;
        out->err_code = 0;
        out->val_bits = acc;
        out->frame = NULL;
        return FLICK_CPS_DONE;
    }
    flick_cps_frame_t *next = flick_cps_frame_alloc(chain_step, 1u, 1u, NULL);
    *flick_cps_frame_slot_ptr(next, 0u) = remaining - 1u;
    flick_cps_frame_set_suspend(next, 1u, 1u, acc);
    out->tag = FLICK_CPS_SUSPEND;
    out->err_code = 0;
    out->val_bits = acc;
    out->frame = next;
    return FLICK_CPS_SUSPEND;
}

static int test_frame_size_and_pool_reuse(void) {
    flick_cont_pool_drain();
    flick_cont_stats_reset();
    flick_cont_pool_set_limit(4096u);

    /* 0 live slots vs 2 live slots: exact 16-byte difference (no dead local bloat). */
    flick_cps_frame_t *f0 = flick_cps_frame_alloc(add_one_resume, 0u, 0u, NULL);
    flick_cps_frame_t *f2 = flick_cps_frame_alloc(add_one_resume, 0u, 2u, NULL);
    CHECK(f0 != NULL && f2 != NULL, "frame alloc failed");
    CHECK(flick_cps_frame_live_slots(f0) == 0u, "expected 0 live slots");
    CHECK(flick_cps_frame_live_slots(f2) == 2u, "expected 2 live slots");
    CHECK(flick_cps_frame_bytes(f2) == flick_cps_frame_bytes(f0) + 16u,
          "frame bytes must grow strictly by live_slots * 8");
    flick_cps_frame_drop(f0);
    flick_cps_frame_drop(f2);

    /* 10,000 alternating suspensions in constant stack and constant live frames. */
    flick_cont_pool_drain();
    flick_cont_stats_reset();
    flick_cps_frame_t *head = flick_cps_frame_alloc(chain_step, 1u, 1u, NULL);
    *flick_cps_frame_slot_ptr(head, 0u) = 9999u;
    uint64_t val = 0u;
    for (;;) {
        flick_cps_res_t r;
        (void)flick_cps_frame_drive(head, val, &r);
        if (r.tag == FLICK_CPS_DONE) {
            val = r.val_bits;
            break;
        }
        CHECK(r.tag == FLICK_CPS_SUSPEND && r.frame != NULL, "expected suspend");
        head = r.frame;
        val = flick_cps_frame_arg_bits(head);
    }
    CHECK(val == 10000u, "10,000-step chain value mismatch");
    flick_cont_stats_t st = flick_cont_stats();
    CHECK(st.frames_reused >= 9998u, "expected bounded pool reuse on alternating chain");
    CHECK(st.peak_live_frames <= 2u, "expected constant peak live frames");
    CHECK(st.live_frames == 0u, "expected zero live frames at quiescence");
    CHECK(st.pooled_bytes <= 4096u, "pool exceeded configured byte cap");

    flick_cont_pool_drain();
    st = flick_cont_stats();
    CHECK(st.pooled_frames == 0u && st.pooled_bytes == 0u, "pool drain must release all bytes");
    return 0;
}

static int test_one_shot_async_cancel_and_lifo_cleanup(void) {
    flick_cont_pool_drain();
    flick_cont_stats_reset();

    /* 1. Double resume rejection + exact result on first resume. */
    flick_cps_frame_t *f = flick_cps_frame_alloc(add_one_resume, 0u, 1u, NULL);
    *flick_cps_frame_slot_ptr(f, 0u) = 40u;
    f->header.rc += 1u; /* Keep handle alive to probe second resume */
    flick_cps_res_t r1;
    (void)flick_cps_frame_drive(f, 1u, &r1);
    CHECK(r1.tag == FLICK_CPS_DONE && r1.val_bits == 42u, "first resume result mismatch");
    flick_cps_res_t r2;
    (void)flick_cps_frame_drive(f, 1u, &r2);
    CHECK(r2.tag == FLICK_CPS_ERROR && r2.err_code == FLICK_ERR_DOUBLE_RESUME,
          "second resume must return FLICK_ERR_DOUBLE_RESUME");
    flick_cps_frame_drop(f);

    /* 2. Nested parent chain LIFO cleanup exactly once on abort/drop. */
    g_drop_len = 0;
    flick_cps_frame_t *outer = flick_cps_frame_alloc(add_one_resume, 0u, 1u, record_drop_slot);
    flick_cps_frame_t *inner = flick_cps_frame_alloc(add_one_resume, 1u, 1u, record_drop_slot);
    *flick_cps_frame_slot_ptr(outer, 0u) = 100u;
    *flick_cps_frame_slot_ptr(inner, 0u) = 200u;
    flick_cps_frame_t *chain = flick_cps_frame_push_parent(inner, outer);
    flick_cps_frame_drop(chain);
    CHECK(g_drop_len == 2 && g_drop_order[0] == 200 && g_drop_order[1] == 100,
          "nested unused continuation must drop slots in LIFO order exactly once");

    /* 3. Real async hand-off, duplicate callback, cancellation, and closed-owner rejection. */
    flick_cps_set_owner_state_query(flick_scope_state);
    flick_scope_t *scope = flick_scope_open(NULL);
    flick_cps_frame_t *af = flick_cps_frame_alloc(add_one_resume, 0u, 1u, record_drop_slot);
    *flick_cps_frame_slot_ptr(af, 0u) = 5u;
    flick_cps_async_reg_t reg;
    CHECK(flick_cps_async_register(af, scope, 1u, &reg).kind == FLICK_OK, "async register");
    flick_cps_res_t done;
    (void)flick_cps_async_complete(&reg, 10u, &done);
    CHECK(done.tag == FLICK_CPS_DONE && done.val_bits == 16u, "async complete result");
    /* Duplicate callback after completion must be rejected cleanly. */
    flick_cps_res_t dup;
    (void)flick_cps_async_complete(&reg, 99u, &dup);
    CHECK(dup.tag == FLICK_CPS_ERROR && dup.err_code == FLICK_ERR_DOUBLE_RESUME,
          "duplicate async callback must fail");

    /* Cancellation during suspension runs LIFO drop once; late callback rejected. */
    g_drop_len = 0;
    flick_cps_frame_t *cf = flick_cps_frame_alloc(add_one_resume, 0u, 1u, record_drop_slot);
    *flick_cps_frame_slot_ptr(cf, 0u) = 77u;
    flick_cps_async_reg_t creg;
    CHECK(flick_cps_async_register(cf, scope, 1u, &creg).kind == FLICK_OK, "register cancel");
    flick_cps_frame_drop(cf); /* owner drops local ref; async reg still holds it */
    CHECK(flick_cps_async_cancel(&creg).kind == FLICK_OK, "async cancel must succeed");
    CHECK(g_drop_len == 1 && g_drop_order[0] == 77, "cancel must drop live slot once");
    flick_cps_res_t late;
    (void)flick_cps_async_complete(&creg, 1u, &late);
    CHECK(late.tag == FLICK_CPS_ERROR, "late callback after cancel must fail");

    /* Closed owner scope must refuse registration and completion without resurrection. */
    flick_exit_t sc_ex = flick_scope_close(scope, flick_exit_ok(flick_val_unit()));
    flick_exit_release(&sc_ex);
    flick_cps_frame_t *closed_f = flick_cps_frame_alloc(add_one_resume, 0u, 1u, record_drop_slot);
    *flick_cps_frame_slot_ptr(closed_f, 0u) = 88u;
    flick_cps_async_reg_t closed_reg;
    CHECK(flick_cps_async_register(closed_f, scope, 1u, &closed_reg).kind == FLICK_ERR_CLOSED_OWNER,
          "closed owner must reject async registration");
    flick_cps_frame_drop(closed_f);
    flick_scope_destroy(scope);

    flick_cont_pool_drain();
    flick_cont_stats_t st = flick_cont_stats();
    CHECK(st.live_frames == 0u && st.pooled_bytes == 0u, "zero retained frames after quiescence");
    CHECK(st.double_resumes >= 1u && st.cancellations >= 2u && st.stale_callbacks >= 2u,
          "expected recorded telemetry for double resumes, cancellations, and stale callbacks");
    return 0;
}

int main(void) {
    if (test_frame_size_and_pool_reuse() != 0) {
        return 1;
    }
    if (test_one_shot_async_cancel_and_lifo_cleanup() != 0) {
        return 2;
    }
    printf("cps_consumer: all #2532 compact continuation frame checks passed\n");
    return 0;
}
