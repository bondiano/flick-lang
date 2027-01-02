#include "flick_vm.h"
#include "flick_ui.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL line %d: %s\n", __LINE__, (msg)); \
        return 1; \
    } \
} while (0)

typedef struct {
    int calls;
    int bonus;
} bonus_ctx_t;

static flick_host_action_t host_turn_bonus(
    void *userdata,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result,
    uint64_t *out_task_id
) {
    (void)argv;
    (void)out_task_id;
    bonus_ctx_t *ctx = (bonus_ctx_t *)userdata;
    if (argc != 1) {
        *out_result = flick_val_string("expected 1 arg");
        return FLICK_HOST_FAULT;
    }
    ctx->calls += 1;
    *out_result = flick_val_int(ctx->bonus);
    return FLICK_HOST_READY;
}

typedef struct {
    uint64_t last_task_id;
    int32_t last_arg;
    int count;
} async_ctx_t;

static flick_host_action_t host_fetch_async(
    void *userdata,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result,
    uint64_t *out_task_id
) {
    (void)out_result;
    async_ctx_t *ctx = (async_ctx_t *)userdata;
    int32_t v = 0;
    if (argc != 1 || flick_val_as_int(argv[0], &v) != FLICK_OK) {
        return FLICK_HOST_FAULT;
    }
    ctx->last_task_id = *out_task_id;
    ctx->last_arg = v;
    ctx->count += 1;
    return FLICK_HOST_SUSPEND;
}

static flick_host_action_t host_may_fail(
    void *userdata,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result,
    uint64_t *out_task_id
) {
    (void)userdata;
    (void)argc;
    (void)argv;
    (void)out_task_id;
    *out_result = flick_val_string("c-typed-error");
    return FLICK_HOST_TYPED_ERROR;
}

static flick_host_action_t host_exchange(
    void *userdata,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result,
    uint64_t *out_task_id
) {
    (void)argc;
    (void)argv;
    (void)out_result;
    (void)out_task_id;
    *(int *)userdata += 1;
    return FLICK_HOST_SUSPEND;
}

static flick_val_t *make_turn(int32_t score, int32_t points) {
    flick_val_t *rec = flick_val_record_new();
    flick_val_t *s = flick_val_int(score);
    flick_val_t *p = flick_val_int(points);
    flick_val_record_set(rec, "score", s);
    flick_val_record_set(rec, "points", p);
    flick_val_free(s);
    flick_val_free(p);
    return rec;
}

int main(int argc, char **argv) {
    CHECK(argc == 2, "expected image path argument");
    const char *image_path = argv[1];
    CHECK(flick_vm_global_live_handles() == 0, "initial live handles == 0");

    /* 1. Two-turn rule + record args + host callback + suspending wakeup + step(fuel) + errors */
    {
        flick_config_t *cfg = flick_config_new();
        CHECK(cfg != NULL, "config_new");
        CHECK((FLICK_CAP_GRAPHICS | FLICK_CAP_WINDOW | FLICK_CAP_INPUT) == 0x700u, "graphics bits");
        CHECK(flick_config_set_capabilities(cfg, FLICK_CAP_ALL) == FLICK_OK, "all caps");
        CHECK(flick_config_set_capabilities(cfg, 1u << 11) == FLICK_ERR_INVALID_ARG, "reserved bit");
        CHECK(flick_config_set_capabilities(cfg, 1u << 24) == FLICK_ERR_INVALID_ARG, "high bit");
        CHECK(flick_config_set_capabilities(cfg, FLICK_CAP_PURE) == FLICK_OK, "set caps");
        flick_vm_t *vm = flick_vm_new(cfg);
        flick_config_free(cfg);
        CHECK(vm != NULL, "vm_new");

        bonus_ctx_t bonus_ctx = { 0, 1 };
        async_ctx_t async_ctx = { 0, 0, 0 };
        CHECK(
            flick_vm_register_host_fn(vm, "host", "turn_bonus", "() ->{IO} Int", host_turn_bonus, &bonus_ctx) == FLICK_OK,
            "register turn_bonus"
        );
        CHECK(
            flick_vm_register_host_fn(vm, "host:async", "fetch_async", "Int ->{IO} Int", host_fetch_async, &async_ctx) == FLICK_OK,
            "register fetch_async"
        );
        CHECK(
            flick_vm_register_host_fn(vm, "host", "may_fail", "Int ->{IO} Int", host_may_fail, NULL) == FLICK_OK,
            "register may_fail"
        );
        int exchanges = 0;
        CHECK(
            flick_vm_register_host_fn(vm, "host:radio", "exchange", "forall t m n. Lease t m n UInt8 ->{Async, IO} Unit", host_exchange, &exchanges) == FLICK_OK,
            "register exchange"
        );
        CHECK(flick_vm_load_image_file(vm, image_path) == FLICK_OK, "load_image_file");

        /* Signature mismatch after load must fail cleanly. */
        CHECK(
            flick_vm_register_host_fn(vm, "host", "turn_bonus", "String -> Int", host_turn_bonus, &bonus_ctx) == FLICK_ERR_SIGNATURE_MISMATCH,
            "signature mismatch rejected"
        );

        /* Lookup export and inspect metadata. */
        flick_fn_t *apply_turn = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "apply_turn", &apply_turn) == FLICK_OK, "lookup apply_turn");
        CHECK(flick_fn_arity(apply_turn) == 1, "apply_turn arity == 1");
        CHECK(strstr(flick_fn_type_string(apply_turn), "Int") != NULL, "type string contains Int");

        /* Turn 1: 0 + 2 + 1 = 3 */
        flick_val_t *t1 = make_turn(0, 2);
        const flick_val_t *args1[1] = { t1 };
        flick_val_t *out1 = NULL;
        CHECK(flick_vm_call(vm, apply_turn, 1, args1, &out1) == FLICK_OK, "turn 1 call");
        int32_t r1 = 0;
        CHECK(flick_val_as_int(out1, &r1) == FLICK_OK && r1 == 3, "turn 1 == 3");
        flick_val_free(out1);
        flick_val_free(t1);

        /* Turn 2: 3 + 4 + 1 = 8 */
        flick_val_t *t2 = make_turn(3, 4);
        const flick_val_t *args2[1] = { t2 };
        flick_val_t *out2 = NULL;
        CHECK(flick_vm_call(vm, apply_turn, 1, args2, &out2) == FLICK_OK, "turn 2 call");
        int32_t r2 = 0;
        CHECK(flick_val_as_int(out2, &r2) == FLICK_OK && r2 == 8, "turn 2 == 8");
        CHECK(bonus_ctx.calls == 2, "turn_bonus called twice");
        flick_val_free(out2);
        flick_val_free(t2);

        /* Missing export error path. */
        flick_fn_t *missing = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "does_not_exist", &missing) == FLICK_ERR_MISSING_EXPORT, "missing export");
        CHECK(missing == NULL, "missing fn NULL");
        CHECK(strlen(flick_vm_last_error(vm)) > 0, "last_error populated");

        /* Type mismatch error path. */
        flick_val_t *bad_arg = flick_val_int(99);
        const flick_val_t *bad_argv[1] = { bad_arg };
        flick_val_t *bad_out = NULL;
        CHECK(flick_vm_call(vm, apply_turn, 1, bad_argv, &bad_out) == FLICK_ERR_TYPE_MISMATCH, "type mismatch");
        CHECK(bad_out == NULL, "bad_out NULL");
        flick_val_free(bad_arg);
        flick_fn_free(apply_turn);

        /* Typed error from host callback. */
        flick_fn_t *may_fail_fn = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "may_fail_call", &may_fail_fn) == FLICK_OK, "lookup may_fail_call");
        flick_val_t *zero = flick_val_int(0);
        const flick_val_t *zero_argv[1] = { zero };
        flick_val_t *err_val = NULL;
        CHECK(flick_vm_call(vm, may_fail_fn, 1, zero_argv, &err_val) == FLICK_ERR_TYPED_ERROR, "typed error status");
        const char *err_str = NULL;
        size_t err_len = 0;
        CHECK(flick_val_as_string(err_val, &err_str, &err_len) == FLICK_OK, "err_val is string");
        CHECK(err_len == strlen("c-typed-error") && strcmp(err_str, "c-typed-error") == 0, "err string matches");
        flick_val_free(err_val);
        flick_val_free(zero);
        flick_fn_free(may_fail_fn);

        /* C has no way to end the use of a lease, so it never gets one. */
        flick_fn_t *send_area = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "send_area", &send_area) == FLICK_OK, "lookup send_area");
        flick_val_t *unit = flick_val_unit();
        const flick_val_t *unit_argv[1] = { unit };
        flick_val_t *send_out = NULL;
        CHECK(flick_vm_call(vm, send_area, 1, unit_argv, &send_out) == FLICK_ERR_INTERNAL, "a lease is refused");
        CHECK(exchanges == 0, "the callback did not run");
        flick_val_free(unit);
        flick_val_free(send_out);
        flick_fn_free(send_area);

        /* Step interleaving: step(25) yields multiple times and completes. */
        flick_fn_t *work_fn = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "work", &work_fn) == FLICK_OK, "lookup work");
        flick_val_t *n40 = flick_val_int(40);
        const flick_val_t *work_argv[1] = { n40 };
        CHECK(flick_vm_start_call(vm, work_fn, 1, work_argv) == FLICK_OK, "start work");
        flick_val_free(n40);
        int yields = 0;
        flick_step_result_t step;
        for (;;) {
            CHECK(flick_vm_step(vm, 25, &step) == FLICK_OK, "step work");
            if (step.kind == FLICK_STEP_YIELDED) {
                CHECK(step.fuel_used > 0, "fuel_used > 0");
                yields += 1;
            } else if (step.kind == FLICK_STEP_COMPLETED) {
                int32_t sum = 0;
                CHECK(step.status == FLICK_OK, "work completed ok");
                CHECK(flick_val_as_int(step.value, &sum) == FLICK_OK && sum == 820, "work(40) == 820");
                flick_val_free(step.value);
                break;
            } else {
                CHECK(0, "unexpected IDLE in pure work");
            }
        }
        CHECK(yields >= 2, "expected multiple step yields");
        flick_fn_free(work_fn);

        /* Suspending async host task wakeup across two suspensions. */
        flick_fn_t *fetch_fn = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "fetch_sum", &fetch_fn) == FLICK_OK, "lookup fetch_sum");
        flick_val_t *seed = flick_val_int(10);
        const flick_val_t *fetch_argv[1] = { seed };
        CHECK(flick_vm_start_call(vm, fetch_fn, 1, fetch_argv) == FLICK_OK, "start fetch_sum");
        flick_val_free(seed);

        CHECK(flick_vm_run_until_idle(vm, &step) == FLICK_OK, "idle 1");
        CHECK(step.kind == FLICK_STEP_IDLE && step.pending_tasks == 1, "parked on task 1");
        CHECK(step.first_pending_task_id == async_ctx.last_task_id && async_ctx.last_arg == 10, "task 1 id/arg");
        flick_val_t *w1 = flick_val_int(20);
        CHECK(flick_vm_wake_task(vm, step.first_pending_task_id, w1) == FLICK_OK, "wake 1");
        flick_val_free(w1);

        CHECK(flick_vm_run_until_idle(vm, &step) == FLICK_OK, "idle 2");
        CHECK(step.kind == FLICK_STEP_IDLE && step.pending_tasks == 1, "parked on task 2");
        CHECK(step.first_pending_task_id == async_ctx.last_task_id && async_ctx.last_arg == 21, "task 2 id/arg");
        flick_val_t *w2 = flick_val_int(30);
        CHECK(flick_vm_wake_task(vm, step.first_pending_task_id, w2) == FLICK_OK, "wake 2");
        flick_val_free(w2);

        CHECK(flick_vm_run_until_idle(vm, &step) == FLICK_OK, "complete async");
        CHECK(step.kind == FLICK_STEP_COMPLETED && step.status == FLICK_OK, "async completed ok");
        int32_t async_sum = 0;
        CHECK(flick_val_as_int(step.value, &async_sum) == FLICK_OK && async_sum == 50, "async_sum == 50");
        flick_val_free(step.value);
        flick_fn_free(fetch_fn);

        CHECK(flick_vm_live_handles(vm) == 0, "vm child handles == 0 before shutdown");
        CHECK(flick_vm_shutdown(vm) == FLICK_OK, "vm shutdown ok");
        flick_vm_free(vm);
        CHECK(flick_vm_global_live_handles() == 0, "global live handles == 0 after first VM");
    }

    /* 2. Fuel and heap limit error paths with zero leaked handles. */
    {
        flick_config_t *cfg = flick_config_new();
        CHECK(flick_config_set_fuel(cfg, 200) == FLICK_OK, "set fuel");
        flick_vm_t *vm = flick_vm_new(cfg);
        flick_config_free(cfg);
        CHECK(flick_vm_load_image_file(vm, image_path) == FLICK_OK, "load fuel vm");
        flick_fn_t *spin_fn = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "spin", &spin_fn) == FLICK_OK, "lookup spin");
        flick_val_t *big = flick_val_int(10000);
        const flick_val_t *spin_argv[1] = { big };
        flick_val_t *out = NULL;
        CHECK(flick_vm_call(vm, spin_fn, 1, spin_argv, &out) == FLICK_ERR_LIMIT_FUEL, "fuel limit hit");
        CHECK(out == NULL, "fuel limit out NULL");
        flick_val_free(big);
        flick_fn_free(spin_fn);
        CHECK(flick_vm_shutdown(vm) == FLICK_OK, "fuel vm shutdown ok");
        flick_vm_free(vm);
        CHECK(flick_vm_global_live_handles() == 0, "global handles == 0 after fuel limit");
    }
    {
        flick_config_t *cfg = flick_config_new();
        CHECK(flick_config_set_heap_bytes(cfg, 65536) == FLICK_OK, "set heap bytes");
        flick_vm_t *vm = flick_vm_new(cfg);
        flick_config_free(cfg);
        CHECK(flick_vm_load_image_file(vm, image_path) == FLICK_OK, "load heap vm");
        flick_fn_t *alloc_fn = NULL;
        CHECK(flick_vm_lookup_export(vm, "Game.Score", "alloc_big", &alloc_fn) == FLICK_OK, "lookup alloc_big");
        /* Peak live bytes during `[n] ++ acc` are ~32 * n bytes, so 2500
         * (~80 KiB) exceeds the 64 KiB cap without relying on ambient globals. */
        flick_val_t *cnt = flick_val_int(2500);
        flick_val_t *empty = flick_val_list_new();
        const flick_val_t *alloc_argv[2] = { cnt, empty };
        flick_val_t *out = NULL;
        CHECK(flick_vm_call(vm, alloc_fn, 2, alloc_argv, &out) == FLICK_ERR_LIMIT_HEAP, "heap limit hit");
        CHECK(out == NULL, "heap limit out NULL");
        flick_val_free(cnt);
        flick_val_free(empty);
        flick_fn_free(alloc_fn);
        CHECK(flick_vm_shutdown(vm) == FLICK_OK, "heap vm shutdown ok");
        flick_vm_free(vm);
        CHECK(flick_vm_global_live_handles() == 0, "global handles == 0 after heap limit");
    }

    return 0;
}
