/*
 * Independent foreign C99 consumer verifying Flick Native Runtime ABI v1 (#491).
 *
 * Exercises:
 * - ABI version & layout invariants
 * - Perceus RC retain/release, aliasing vs DropReuse/Reuse, zero live allocs
 * - M3 Ref cycle policy (acyclic refusal vs explicit break)
 * - UTF-16 BMP + surrogate pairs
 * - R1-R8 / C0-C6 scope closing order, child-before-finalizer, LIFO exactly-once
 * - SafeUse / T4' expired arena handle & late/duplicate foreign callback refusal
 * - One-shot continuation resume & double-resume rejection
 * - Portable numeric policy edge cases
 */
#include "flick_native.h"
#include "flick_native_posix.h"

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

typedef struct event_log {
    const char *items[32];
    uint32_t len;
} event_log_t;

static void log_push(event_log_t *log, const char *label) {
    if (log->len < 32u) {
        log->items[log->len++] = label;
    }
}

static int g_foreign_dropped = 0;

static void foreign_drop_cb(void *payload) {
    int *slot = (int *)payload;
    if (slot != NULL) {
        *slot += 1;
    }
    g_foreign_dropped += 1;
}

static flick_val_t adder_closure_entry(
    const flick_closure_t *self,
    flick_val_t arg,
    flick_error_t *err_out
) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    int32_t captured = self->env[0].as.i32;
    return flick_val_i32(flick_i32_add(captured, arg.as.i32));
}

static int test_rc_reuse_and_m3_cycles(void) {
    flick_alloc_stats_reset();
    CHECK(flick_native_abi_version() == FLICK_NATIVE_ABI_VERSION, "ABI version mismatch");

    /* Acyclic ADT + unique DropReuse -> Reuse */
    flick_val_t f1[2] = {flick_val_i32(10), flick_val_i32(20)};
    flick_adt_t *pair = flick_adt_new(1u, 2u, f1);
    CHECK(pair != NULL && flick_rc_is_unique(&pair->header), "fresh ADT must be unique");
    flick_header_t *token = flick_rc_drop_reuse(&pair->header);
    CHECK(token != NULL, "unique DropReuse must yield reuse token");

    flick_val_t f2[2] = {flick_val_i32(30), flick_val_i32(40)};
    flick_adt_t *reused = flick_adt_reuse(token, 2u, 2u, f2);
    CHECK(reused == pair, "Reuse of matching size must recycle memory in place");
    CHECK(flick_adt_tag(reused) == 2u, "reused ADT tag mismatch");
    CHECK(flick_adt_field_borrow(reused, 1u).as.i32 == 40, "reused ADT field mismatch");

    /* Shared/aliased ADT must NOT reuse on DropReuse */
    (void)flick_rc_retain(&reused->header);
    CHECK(!flick_rc_is_unique(&reused->header), "aliased ADT must not be unique");
    flick_header_t *aliased_tok = flick_rc_drop_reuse(&reused->header);
    CHECK(aliased_tok == NULL, "shared DropReuse must return NULL");
    flick_rc_release(&reused->header);

    /* Closure + foreign ownership transfer */
    int foreign_flag = 0;
    flick_foreign_box_t *fbox = flick_foreign_new(&foreign_flag, foreign_drop_cb);
    flick_val_t caps[2] = {flick_val_i32(17), flick_val_obj(&fbox->header)};
    flick_closure_t *cl = flick_closure_new(adder_closure_entry, 1u, 2u, caps);
    flick_error_t err;
    flick_val_t sum = flick_closure_call(cl, flick_val_i32(25), &err);
    CHECK(err.kind == FLICK_OK && sum.as.i32 == 42, "closure call result mismatch");
    CHECK(foreign_flag == 0, "foreign payload must stay live while closure lives");
    flick_rc_release(&cl->header);
    CHECK(foreign_flag == 1 && g_foreign_dropped == 1, "foreign finalizer must run once");

    /* M3 Ref cycle policy: acyclic check rejects self-cycle without leaking */
    flick_ref_t *r1 = flick_ref_new(flick_val_i32(1));
    flick_ref_t *r2 = flick_ref_new(flick_val_obj(flick_rc_retain(&r1->header)));
    flick_error_t cyc = flick_ref_set_acyclic(r1, flick_val_obj(flick_rc_retain(&r2->header)));
    CHECK(cyc.kind == FLICK_ERR_CYCLE_POLICY, "acyclic policy must reject Ref cycle");
    flick_rc_release(&r2->header);
    flick_rc_release(&r1->header);

    /* Explicit M3 cycle break: unchecked cycle stays live until cleared (no implicit GC) */
    flick_ref_t *c1 = flick_ref_new(flick_val_unit());
    flick_ref_t *c2 = flick_ref_new(flick_val_obj(flick_rc_retain(&c1->header)));
    flick_ref_set(c1, flick_val_obj(flick_rc_retain(&c2->header)));
    flick_rc_release(&c2->header);
    /* Still live because c1 <-> c2 cycle exists without GC */
    CHECK(flick_alloc_stats().live_allocations == 2u, "M3: no implicit GC breaks cycles");
    flick_ref_clear(c1);
    flick_rc_release(&c1->header);

    flick_alloc_stats_t st = flick_alloc_stats();
    CHECK(st.reuses >= 1u, "expected at least one Perceus reuse");
    CHECK(st.ref_cycles_detected == 1u, "expected recorded M3 cycle detection");
    CHECK(st.live_allocations == 0u && st.live_bytes == 0u, "zero live allocs required");
    return 0;
}

static int test_utf16_and_numeric(void) {
    flick_alloc_stats_reset();
    /* "A" + U+1F600 (surrogate pair D83D DE00) + "Z" */
    const uint16_t raw[4] = {0x0041u, 0xD83Du, 0xDE00u, 0x005Au};
    flick_utf16_t *s1 = flick_utf16_from_units(raw, 4u);
    flick_utf16_t *s2 = flick_utf16_from_ascii("!", 1u);
    flick_utf16_t *cat = flick_utf16_concat(s1, s2);
    CHECK(flick_utf16_len(cat) == 5u, "UTF-16 surrogate pair must count as 2 code units");
    CHECK(flick_utf16_unit_at(cat, 1u) == 0xD83Du, "high surrogate mismatch");
    CHECK(flick_utf16_unit_at(cat, 2u) == 0xDE00u, "low surrogate mismatch");

    flick_utf16_t *sub = flick_utf16_slice(cat, 1u, 3u);
    CHECK(flick_utf16_len(sub) == 2u, "UTF-16 slice length mismatch");
    flick_utf16_t *num = flick_utf16_from_i64(INT64_MIN);
    flick_utf16_t *want_min = flick_utf16_from_ascii("-9223372036854775808", 20u);
    CHECK(flick_utf16_eq(num, want_min), "INT64_MIN UTF-16 formatting mismatch");

    flick_rc_release(&s1->header);
    flick_rc_release(&s2->header);
    flick_rc_release(&cat->header);
    flick_rc_release(&sub->header);
    flick_rc_release(&num->header);
    flick_rc_release(&want_min->header);

    /* Portable numeric policy checks */
    CHECK(flick_i32_add(INT32_MAX, 1) == INT32_MIN, "INT32_MAX + 1 must wrap");
    CHECK(flick_i32_div(7, 0) == 0, "7 / 0 must return 0");
    CHECK(flick_i32_div(INT32_MIN, -1) == INT32_MIN, "INT32_MIN / -1 must return INT32_MIN");
    CHECK(flick_i32_rem(INT32_MIN, -1) == 0, "INT32_MIN % -1 must return 0");
    CHECK(flick_i32_div(-7, 2) == -3, "-7 / 2 must truncate toward zero");
    CHECK(flick_i32_rem(-7, 2) == -1, "-7 % 2 must preserve dividend sign");
    CHECK(flick_i32_shl(1, 32) == 1, "i32 shift must mask count mod 32");
    CHECK(flick_i32_shr_u(INT32_MIN, 31) == 1, "unsigned right shift mismatch");

    int32_t out = 0;
    CHECK(flick_i32_checked_div(INT32_MIN, -1, &out).kind == FLICK_ERR_ARITHMETIC,
          "checked_div INT32_MIN / -1 must err");
    CHECK(flick_i32_unsafe_div(7, 0, &out).kind == FLICK_ERR_DIE,
          "unsafe_div by zero must defect");
    CHECK(flick_i32_unsafe_div(INT32_MIN, -1, &out).kind == FLICK_OK && out == INT32_MIN,
          "unsafe_div INT32_MIN / -1 must return INT32_MIN");

    float nan32 = 0.0f / 0.0f;
    float inf32 = 1.0f / 0.0f;
    CHECK(flick_f32_same_value_zero(nan32, nan32), "NaN == NaN under SameValueZero");
    CHECK(flick_f32_same_value_zero(-0.0f, 0.0f), "-0.0 == 0.0 under SameValueZero");
    CHECK(flick_f32_compare_total(inf32, nan32) == -1, "Infinity < NaN in total compare");

    flick_alloc_stats_t st = flick_alloc_stats();
    CHECK(st.live_allocations == 0u, "UTF-16 tests must leave zero live allocations");
    return 0;
}

typedef struct hook_ctx {
    event_log_t *log;
    flick_scope_t *scope;
    const char *label;
    bool add_nested;
} hook_ctx_t;

static flick_cause_t scope_hook_cb(void *ud) {
    hook_ctx_t *ctx = (hook_ctx_t *)ud;
    log_push(ctx->log, ctx->label);
    if (ctx->add_nested) {
        static hook_ctx_t nested;
        nested.log = ctx->log;
        nested.scope = ctx->scope;
        nested.label = "hook2";
        nested.add_nested = false;
        (void)flick_scope_on_close(ctx->scope, scope_hook_cb, &nested);
    }
    return flick_cause_empty();
}

static flick_exit_t child_task_fn(flick_task_t *self, void *env) {
    event_log_t *log = (event_log_t *)env;
    log_push(log, flick_task_interrupt_point(self) ? "child_interrupted" : "child_ok");
    return flick_exit_fail(flick_cause_int(1u));
}

static flick_exit_t supervisor_cb(const flick_cause_t *cause, bool shutdown, void *ud) {
    (void)cause;
    event_log_t *log = (event_log_t *)ud;
    log_push(log, shutdown ? "watcher_shutdown" : "watcher_fail");
    return flick_exit_ok(flick_val_unit());
}

typedef struct fin_ctx {
    event_log_t *log;
    const char *label;
    int calls;
} fin_ctx_t;

static flick_cause_t scope_fin_cb(const flick_exit_t *outcome, void *ud) {
    (void)outcome;
    fin_ctx_t *ctx = (fin_ctx_t *)ud;
    ctx->calls += 1;
    log_push(ctx->log, ctx->label);
    return flick_cause_empty();
}

static flick_error_t foreign_cb_fn(flick_val_t arg, void *ud, flick_val_t *res) {
    int *hits = (int *)ud;
    *hits += 1;
    if (res != NULL) {
        *res = flick_val_i32(arg.as.i32 * 2);
    }
    return flick_error_ok();
}

static int test_scopes_callbacks_and_r1_r8(void) {
    flick_alloc_stats_reset();
    event_log_t log;
    memset(&log, 0, sizeof(log));

    flick_scope_t *scope = flick_scope_open(NULL);
    CHECK(scope != NULL, "scope open failed");

    void *arena_ptr = NULL;
    flick_handle_t h = flick_scope_arena_alloc(scope, 64u, &arena_ptr);
    CHECK(flick_scope_handle_valid(h) && arena_ptr != NULL, "arena handle must be valid");
    *(int32_t *)arena_ptr = 777;

    int cb_hits = 0;
    flick_callback_handle_t cb_live;
    flick_callback_handle_t cb_late;
    CHECK(flick_callback_register(scope, foreign_cb_fn, &cb_hits, true, &cb_live).kind == FLICK_OK,
          "register live callback failed");
    CHECK(flick_callback_register(scope, foreign_cb_fn, &cb_hits, false, &cb_late).kind == FLICK_OK,
          "register late callback failed");

    flick_val_t cb_res;
    CHECK(flick_callback_invoke(cb_live, flick_val_i32(21), &cb_res).kind == FLICK_OK
          && cb_res.as.i32 == 42,
          "first one-shot callback must succeed");
    /* Duplicate one-shot callback rejected */
    flick_error_t dup = flick_callback_invoke(cb_live, flick_val_i32(1), &cb_res);
    CHECK(dup.kind == FLICK_ERR_EXPIRED_HANDLE || dup.kind == FLICK_ERR_DOUBLE_RESUME,
          "duplicate one-shot callback must fail");

    /* Register C1 hook (adds hook2), C2 child + watcher, C5 LIFO finalizers */
    hook_ctx_t h1 = {&log, scope, "hook1", true};
    CHECK(flick_scope_on_close(scope, scope_hook_cb, &h1).kind == FLICK_OK, "on_close failed");

    flick_task_t *child = flick_task_cold(child_task_fn, &log, NULL);
    CHECK(!flick_task_is_started(child), "cold task must not run before spawn/join");
    CHECK(flick_scope_spawn(scope, child, supervisor_cb, &log).kind == FLICK_OK, "spawn failed");
    flick_task_release(child);

    fin_ctx_t fin1 = {&log, "fin1", 0};
    fin_ctx_t fin2 = {&log, "fin2", 0};
    flick_cause_t d1 = flick_scope_defer(scope, scope_fin_cb, &fin1);
    flick_cause_t d2 = flick_scope_defer(scope, scope_fin_cb, &fin2);
    flick_cause_free(&d1);
    flick_cause_free(&d2);

    flick_exit_t closed = flick_scope_close(scope, flick_exit_ok(flick_val_i32(99)));
    CHECK(closed.is_ok && closed.value.as.i32 == 99, "scope close outcome mismatch");
    flick_exit_release(&closed);

    /* Repeated close is idempotent (R1: exactly once) */
    flick_exit_t closed2 = flick_scope_close(scope, flick_exit_ok(flick_val_i32(100)));
    flick_exit_release(&closed2);
    CHECK(fin1.calls == 1 && fin2.calls == 1, "R1: finalizers must run exactly once");

    /* Verify C1 -> C2/C3 -> C5 LIFO order */
    const char *want[6] = {
        "hook1", "hook2", "child_interrupted", "watcher_shutdown", "fin2", "fin1"
    };
    CHECK(log.len == 6u, "unexpected C0-C6 event count");
    for (uint32_t i = 0u; i < 6u; ++i) {
        CHECK(strcmp(log.items[i], want[i]) == 0, "C0-C6 / R2 order violation");
    }

    /* SafeUse / T4': arena handle and late callback MUST fail after close */
    flick_error_t derr;
    CHECK(!flick_scope_handle_valid(h), "arena handle must be invalid after close");
    CHECK(flick_scope_handle_deref(h, &derr) == NULL && derr.kind == FLICK_ERR_EXPIRED_HANDLE,
          "deref of expired arena handle must return EXPIRED_HANDLE");
    flick_error_t late_err = flick_callback_invoke(cb_late, flick_val_i32(5), &cb_res);
    CHECK(late_err.kind == FLICK_ERR_EXPIRED_HANDLE, "late callback must be rejected");
    CHECK(cb_hits == 1, "late callback must never invoke user function");

    /* Fin-Now: deferring onto closed scope runs immediately */
    fin_ctx_t late_fin = {&log, "fin_now", 0};
    flick_cause_t df = flick_scope_defer(scope, scope_fin_cb, &late_fin);
    flick_cause_free(&df);
    CHECK(late_fin.calls == 1, "Fin-Now must run immediately on closed scope");

    /* R8 cause laws: nub combine, elect, primary fail head */
    flick_cause_t f_a = flick_cause_fail(1, "A");
    flick_cause_t f_b = flick_cause_fail(2, "B");
    flick_cause_t ab = flick_cause_combine(&f_a, &f_b);
    flick_cause_t aba = flick_cause_combine(&ab, &f_a);
    CHECK(aba.len == 2u, "R8: combine must deduplicate identical reasons");
    CHECK(flick_cause_primary_fail(&aba) != NULL && flick_cause_primary_fail(&aba)->code == 1,
          "R5/R8: primary fail must be head");

    flick_cause_t die = flick_cause_die(9, "boom", false);
    flick_cause_t mixed = flick_cause_combine(&f_a, &die);
    flick_cause_t elected = flick_cause_elect(&mixed);
    CHECK(flick_cause_primary_fail(&elected) == NULL, "R8: elect with Die hides recoverable Fail");

    flick_cause_free(&f_a);
    flick_cause_free(&f_b);
    flick_cause_free(&ab);
    flick_cause_free(&aba);
    flick_cause_free(&die);
    flick_cause_free(&mixed);
    flick_cause_free(&elected);

    flick_scope_destroy(scope);
    CHECK(flick_alloc_stats().live_allocations == 0u, "scope test must leave zero live allocs");
    return 0;
}

static flick_val_t cont_body(flick_val_t resumed, void *env, flick_error_t *err_out) {
    (void)env;
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    return flick_val_i32(resumed.as.i32 + 100);
}

static flick_val_t double_resume_arm(
    uint32_t op_id,
    flick_val_t arg,
    flick_cont_t *cont,
    void *env,
    flick_error_t *err_out
) {
    (void)op_id;
    (void)env;
    flick_error_t e1;
    flick_val_t v1 = flick_cont_resume(cont, flick_val_i32(arg.as.i32 + 1), &e1);
    if (e1.kind != FLICK_OK) {
        if (err_out != NULL) {
            *err_out = e1;
        }
        return flick_val_unit();
    }
    flick_error_t e2;
    (void)flick_cont_resume(cont, flick_val_i32(999), &e2);
    if (err_out != NULL) {
        *err_out = e2;
    }
    return v1;
}

static int test_handlers_and_oneshot_cont(void) {
    flick_alloc_stats_reset();
    flick_handler_frame_t frame;
    frame.effect_id = 42u;
    frame.arm = double_resume_arm;
    frame.env = NULL;
    frame.prev = NULL;
    flick_handler_push(&frame);

    flick_cont_t *k = flick_cont_new(cont_body, NULL, NULL);
    flick_error_t err;
    flick_val_t v = flick_handler_perform(42u, 0u, flick_val_i32(7), k, &err);
    CHECK(v.as.i32 == 108, "first resume result mismatch");
    CHECK(err.kind == FLICK_ERR_DOUBLE_RESUME, "second resume must fail with DOUBLE_RESUME");
    CHECK(flick_cont_is_consumed(k), "continuation must be marked consumed");

    flick_handler_pop(&frame);
    flick_cont_release(k);
    CHECK(flick_alloc_stats().live_allocations == 0u, "cont test must leave zero live allocs");
    return 0;
}

static int test_deep_drop_and_small_object_pool(void) {
    flick_rc_pool_drain();
    flick_alloc_stats_reset();

    /* Build a 200,000-node singly linked list and drop it without stack overflow. */
    flick_header_t *head = NULL;
    for (int32_t i = 0; i < 200000; ++i) {
        flick_val_t fields[2];
        fields[0] = flick_val_i32(i);
        fields[1] = head != NULL ? flick_val_obj(head) : flick_val_unit();
        flick_adt_t *node = flick_adt_new(1u, 2u, fields);
        CHECK(node != NULL, "deep list node allocation failed");
        head = &node->header;
    }
    flick_rc_release(head);
    CHECK(flick_alloc_stats().live_allocations == 0u, "deep list must drop all 200,000 nodes");

    /* Small-object pool should recycle freed small blocks on subsequent allocations. */
    uint64_t reuses_before = flick_alloc_stats().pool_reuses;
    flick_val_t single = flick_val_i32(42);
    flick_adt_t *a = flick_adt_new(0u, 1u, &single);
    flick_rc_release(&a->header);
    flick_adt_t *b = flick_adt_new(0u, 1u, &single);
    flick_rc_release(&b->header);
    CHECK(flick_alloc_stats().pool_reuses > reuses_before, "small-object pool must reuse blocks");

    flick_rc_pool_drain();
    CHECK(flick_alloc_stats().live_allocations == 0u, "zero live allocations after drain");
    return 0;
}

int main(void) {
    if (test_rc_reuse_and_m3_cycles() != 0) {
        return 1;
    }
    if (test_utf16_and_numeric() != 0) {
        return 2;
    }
    if (test_scopes_callbacks_and_r1_r8() != 0) {
        return 3;
    }
    if (test_handlers_and_oneshot_cont() != 0) {
        return 4;
    }
    if (test_deep_drop_and_small_object_pool() != 0) {
        return 7;
    }
    uint64_t t0 = flick_posix_monotonic_ns();
    uint64_t rss = flick_posix_peak_rss_kib();
    const char *msg = "native-runtime-c99: PASS\n";
    if (flick_posix_write_stdout((const uint8_t *)msg, strlen(msg)) != 0) {
        return 5;
    }
    if (t0 == 0u) {
        return 6;
    }
    (void)rss;
    return 0;
}
