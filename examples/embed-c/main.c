/*
 * Minimal C99 host embedding `flick-vm` across two game turns (#1335).
 *
 * Uses ONLY `flick-vm-c/include/flick_vm.h`:
 * - Creates ONE `flick_vm_t` in a pure sandbox
 * - Registers one deterministic host callback (`"host"` / `"turn_bonus"` -> +1)
 * - Loads ONE `.fvm` image (`Game.Score`)
 * - Turn 1: `{ score = 0; points = 2 }` -> 3
 * - Turn 2: `{ score = 3; points = 4 }` -> 8
 * - Verifies missing export returns `FLICK_ERR_MISSING_EXPORT`
 * - Releases every handle on both success and error paths and asserts
 *   `flick_vm_global_live_handles() == 0`.
 */

#include "flick_vm.h"
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    int32_t bonus;
    int calls;
} bonus_state_t;

static flick_host_action_t host_turn_bonus(
    void *userdata,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result,
    uint64_t *out_task_id
) {
    (void)argv;
    (void)out_task_id;
    bonus_state_t *state = (bonus_state_t *)userdata;
    if (argc != 1) {
        *out_result = flick_val_string("turn_bonus expects 1 Unit argument");
        return FLICK_HOST_FAULT;
    }
    state->calls += 1;
    *out_result = flick_val_int(state->bonus);
    return FLICK_HOST_READY;
}

static flick_status_t run_turn(
    flick_vm_t *vm,
    const flick_fn_t *apply_turn,
    int32_t score,
    int32_t points,
    int32_t *out_score
) {
    flick_val_t *turn = flick_val_record_new();
    flick_val_t *score_val = flick_val_int(score);
    flick_val_t *points_val = flick_val_int(points);
    flick_val_t *result = NULL;
    flick_status_t st = FLICK_ERR_INTERNAL;

    if (turn == NULL || score_val == NULL || points_val == NULL) {
        goto cleanup;
    }
    st = flick_val_record_set(turn, "score", score_val);
    if (st != FLICK_OK) {
        goto cleanup;
    }
    st = flick_val_record_set(turn, "points", points_val);
    if (st != FLICK_OK) {
        goto cleanup;
    }

    {
        const flick_val_t *argv[1] = { turn };
        st = flick_vm_call(vm, apply_turn, 1, argv, &result);
    }
    if (st != FLICK_OK) {
        goto cleanup;
    }
    st = flick_val_as_int(result, out_score);

cleanup:
    flick_val_free(result);
    flick_val_free(points_val);
    flick_val_free(score_val);
    flick_val_free(turn);
    return st;
}

int main(int argc, char **argv) {
    const char *image_path = (argc >= 2) ? argv[1] : "target/embed-examples/c/Game.Score.fvm";
    int exit_code = 1;

    flick_config_t *cfg = NULL;
    flick_vm_t *vm = NULL;
    flick_fn_t *apply_turn = NULL;
    flick_fn_t *missing_fn = NULL;
    bonus_state_t bonus = { 1, 0 };
    flick_status_t st = FLICK_OK;
    int32_t score1 = 0;
    int32_t score2 = 0;

    cfg = flick_config_new();
    if (cfg == NULL) {
        fprintf(stderr, "flick_config_new failed\n");
        goto cleanup;
    }
    st = flick_config_set_capabilities(cfg, FLICK_CAP_PURE);
    if (st != FLICK_OK) {
        fprintf(stderr, "flick_config_set_capabilities failed: %d\n", (int)st);
        goto cleanup;
    }

    vm = flick_vm_new(cfg);
    flick_config_free(cfg);
    cfg = NULL;
    if (vm == NULL) {
        fprintf(stderr, "flick_vm_new failed\n");
        goto cleanup;
    }

    st = flick_vm_register_host_fn(
        vm,
        "host",
        "turn_bonus",
        "() -> Int",
        host_turn_bonus,
        &bonus
    );
    if (st != FLICK_OK) {
        fprintf(stderr, "register_host_fn failed: %s\n", flick_vm_last_error(vm));
        goto cleanup;
    }

    st = flick_vm_load_image_file(vm, image_path);
    if (st != FLICK_OK) {
        fprintf(stderr, "load_image_file(%s) failed: %s\n", image_path, flick_vm_last_error(vm));
        goto cleanup;
    }

    st = flick_vm_lookup_export(vm, "Game.Score", "apply_turn", &apply_turn);
    if (st != FLICK_OK) {
        fprintf(stderr, "lookup_export(apply_turn) failed: %s\n", flick_vm_last_error(vm));
        goto cleanup;
    }

    /* Turn 1: { score = 0; points = 2 } + 1 -> 3 */
    st = run_turn(vm, apply_turn, 0, 2, &score1);
    if (st != FLICK_OK || score1 != 3) {
        fprintf(stderr, "turn 1 failed (status=%d, score=%d): %s\n",
                (int)st, (int)score1, flick_vm_last_error(vm));
        goto cleanup;
    }
    printf("turn 1 score: %d\n", (int)score1);

    /* Turn 2: { score = 3; points = 4 } + 1 -> 8 (same VM and image) */
    st = run_turn(vm, apply_turn, score1, 4, &score2);
    if (st != FLICK_OK || score2 != 8) {
        fprintf(stderr, "turn 2 failed (status=%d, score=%d): %s\n",
                (int)st, (int)score2, flick_vm_last_error(vm));
        goto cleanup;
    }
    if (bonus.calls != 2) {
        fprintf(stderr, "expected 2 host bonus calls, got %d\n", bonus.calls);
        goto cleanup;
    }
    printf("turn 2 score: %d\n", (int)score2);

    /* Missing export lookup must fail cleanly with FLICK_ERR_MISSING_EXPORT. */
    st = flick_vm_lookup_export(vm, "Game.Score", "missing_rule", &missing_fn);
    if (st != FLICK_ERR_MISSING_EXPORT || missing_fn != NULL) {
        fprintf(stderr, "expected FLICK_ERR_MISSING_EXPORT, got %d\n", (int)st);
        goto cleanup;
    }
    printf("missing export status: FLICK_ERR_MISSING_EXPORT\n");

    exit_code = 0;

cleanup:
    flick_fn_free(missing_fn);
    flick_fn_free(apply_turn);
    flick_config_free(cfg);
    if (vm != NULL) {
        if (flick_vm_live_handles(vm) != 0) {
            fprintf(stderr, "leaked per-VM handles: %zu\n", flick_vm_live_handles(vm));
            exit_code = 1;
        }
        if (flick_vm_shutdown(vm) != FLICK_OK) {
            fprintf(stderr, "flick_vm_shutdown failed: %s\n", flick_vm_last_error(vm));
            exit_code = 1;
        }
        flick_vm_free(vm);
    }
    if (flick_vm_global_live_handles() != 0) {
        fprintf(stderr, "leaked global handles: %zu\n", flick_vm_global_live_handles());
        return 1;
    }
    return exit_code;
}
