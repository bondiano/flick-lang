/*
 * Scoped owners (lambda-RT C0-C6, R1-R4), generation-checked scoped arenas,
 * and SafeUse/T4' foreign callback lifetime guards.
 */
#include "flick_native.h"

#include <stdlib.h>
#include <string.h>

typedef struct hook_entry {
    flick_hook_fn fn;
    void *user_data;
} hook_entry_t;

typedef struct child_entry {
    flick_task_t *task;
    flick_supervisor_fn supervisor;
    void *supervisor_data;
} child_entry_t;

typedef struct finalizer_entry {
    flick_finalizer_fn fn;
    void *user_data;
} finalizer_entry_t;

typedef struct arena_block {
    void *ptr;
    size_t size;
} arena_block_t;

typedef struct callback_slot {
    flick_callback_fn fn;
    void *user_data;
    uint64_t generation;
    bool one_shot;
    bool invoked;
    bool settled;
} callback_slot_t;

struct flick_scope {
    flick_scope_t *parent;
    flick_owner_state_t state;
    uint64_t generation;

    hook_entry_t *hooks;
    uint32_t hook_len;
    uint32_t hook_cap;

    child_entry_t *children;
    uint32_t child_len;
    uint32_t child_cap;

    finalizer_entry_t *finalizers;
    uint32_t fin_len;
    uint32_t fin_cap;

    arena_block_t *blocks;
    uint32_t block_len;
    uint32_t block_cap;
    flick_bump_arena_t *bump;

    callback_slot_t *callbacks;
    uint32_t cb_len;
    uint32_t cb_cap;

    flick_exit_t closed_outcome;
    bool has_closed_outcome;
};

static uint64_t g_next_scope_gen = 1u;

flick_scope_t *flick_scope_open(flick_scope_t *parent) {
    flick_scope_t *scope = (flick_scope_t *)calloc(1u, sizeof(flick_scope_t));
    if (scope == NULL) {
        return NULL;
    }
    scope->parent = parent;
    scope->state = FLICK_OWNER_OPEN;
    scope->generation = g_next_scope_gen++;
    scope->closed_outcome = flick_exit_ok(flick_val_unit());
    scope->has_closed_outcome = false;
    return scope;
}

flick_owner_state_t flick_scope_state(const flick_scope_t *scope) {
    return scope != NULL ? scope->state : FLICK_OWNER_CLOSED;
}

uint64_t flick_scope_generation(const flick_scope_t *scope) {
    return scope != NULL ? scope->generation : 0u;
}

bool flick_scope_generation_live(const flick_scope_t *scope, uint64_t generation) {
    if (scope == NULL || generation == 0u) {
        return false;
    }
    return scope->state < FLICK_OWNER_FINALIZING && scope->generation == generation;
}

flick_error_t flick_scope_on_close(flick_scope_t *scope, flick_hook_fn hook, void *user_data) {
    if (scope == NULL || hook == NULL) {
        return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null scope or hook");
    }
    if (scope->state != FLICK_OWNER_OPEN && scope->state != FLICK_OWNER_CLOSING) {
        return flick_error_make(FLICK_ERR_CLOSED_OWNER, 1, "owner is finalizing or closed");
    }
    if (scope->hook_len == scope->hook_cap) {
        uint32_t next_cap = scope->hook_cap == 0u ? 4u : scope->hook_cap * 2u;
        hook_entry_t *next = (hook_entry_t *)realloc(
            scope->hooks,
            (size_t)next_cap * sizeof(hook_entry_t)
        );
        if (next == NULL) {
            return flick_error_make(FLICK_ERR_OOM, 1, "hook allocation failed");
        }
        scope->hooks = next;
        scope->hook_cap = next_cap;
    }
    scope->hooks[scope->hook_len].fn = hook;
    scope->hooks[scope->hook_len].user_data = user_data;
    scope->hook_len += 1u;
    return flick_error_ok();
}

flick_cause_t flick_scope_defer(flick_scope_t *scope, flick_finalizer_fn fin, void *user_data) {
    if (scope == NULL || fin == NULL) {
        return flick_cause_empty();
    }
    /* Fin-Now: once C5 starts or scope is closed, run immediately with scope outcome. */
    if (scope->state == FLICK_OWNER_FINALIZING || scope->state == FLICK_OWNER_CLOSED) {
        return fin(&scope->closed_outcome, user_data);
    }
    if (scope->fin_len == scope->fin_cap) {
        uint32_t next_cap = scope->fin_cap == 0u ? 4u : scope->fin_cap * 2u;
        finalizer_entry_t *next = (finalizer_entry_t *)realloc(
            scope->finalizers,
            (size_t)next_cap * sizeof(finalizer_entry_t)
        );
        if (next == NULL) {
            return flick_cause_die(1, "finalizer allocation failed", false);
        }
        scope->finalizers = next;
        scope->fin_cap = next_cap;
    }
    scope->finalizers[scope->fin_len].fn = fin;
    scope->finalizers[scope->fin_len].user_data = user_data;
    scope->fin_len += 1u;
    return flick_cause_empty();
}

flick_error_t flick_scope_spawn(
    flick_scope_t *scope,
    flick_task_t *task,
    flick_supervisor_fn supervisor,
    void *supervisor_data
) {
    if (scope == NULL || task == NULL) {
        return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null scope or task");
    }
    if (scope->state != FLICK_OWNER_OPEN) {
        return flick_error_make(FLICK_ERR_CLOSED_OWNER, 1, "the owner is closing");
    }
    if (scope->child_len == scope->child_cap) {
        uint32_t next_cap = scope->child_cap == 0u ? 4u : scope->child_cap * 2u;
        child_entry_t *next = (child_entry_t *)realloc(
            scope->children,
            (size_t)next_cap * sizeof(child_entry_t)
        );
        if (next == NULL) {
            return flick_error_make(FLICK_ERR_OOM, 1, "child slot allocation failed");
        }
        scope->children = next;
        scope->child_cap = next_cap;
    }
    (void)flick_rc_retain((flick_header_t *)task);
    scope->children[scope->child_len].task = task;
    scope->children[scope->child_len].supervisor = supervisor;
    scope->children[scope->child_len].supervisor_data = supervisor_data;
    scope->child_len += 1u;
    return flick_error_ok();
}

flick_handle_t flick_scope_arena_alloc(flick_scope_t *scope, size_t size, void **ptr_out) {
    flick_handle_t empty;
    empty.scope = NULL;
    empty.generation = 0u;
    empty.slot = 0u;
    if (ptr_out != NULL) {
        *ptr_out = NULL;
    }
    if (scope == NULL || scope->state >= FLICK_OWNER_FINALIZING || size == 0u) {
        return empty;
    }
    if (scope->bump == NULL) {
        scope->bump = flick_bump_arena_create(
            FLICK_BUMP_ARENA_INIT_SLAB_BYTES,
            FLICK_BUMP_ARENA_MAX_RETAINED_BYTES
        );
        if (scope->bump == NULL) {
            return empty;
        }
    }
    void *mem = flick_bump_arena_alloc_raw(scope->bump, size, 16u);
    if (mem == NULL) {
        return empty;
    }
    memset(mem, 0, size);
    if (scope->block_len == scope->block_cap) {
        uint32_t next_cap = scope->block_cap == 0u ? 4u : scope->block_cap * 2u;
        arena_block_t *next = (arena_block_t *)realloc(
            scope->blocks,
            (size_t)next_cap * sizeof(arena_block_t)
        );
        if (next == NULL) {
            return empty;
        }
        scope->blocks = next;
        scope->block_cap = next_cap;
    }
    uint32_t slot = scope->block_len;
    scope->blocks[slot].ptr = mem;
    scope->blocks[slot].size = size;
    scope->block_len += 1u;
    if (ptr_out != NULL) {
        *ptr_out = mem;
    }
    flick_handle_t h;
    h.scope = scope;
    h.generation = scope->generation;
    h.slot = slot;
    return h;
}

bool flick_scope_handle_valid(flick_handle_t handle) {
    if (handle.scope == NULL) {
        return false;
    }
    if (handle.scope->state >= FLICK_OWNER_FINALIZING) {
        return false;
    }
    if (handle.generation != handle.scope->generation) {
        return false;
    }
    return handle.slot < handle.scope->block_len && handle.scope->blocks[handle.slot].ptr != NULL;
}

void *flick_scope_handle_deref(flick_handle_t handle, flick_error_t *err_out) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    if (!flick_scope_handle_valid(handle)) {
        if (err_out != NULL) {
            *err_out = flick_error_make(
                FLICK_ERR_EXPIRED_HANDLE,
                1,
                "SafeUse violation: arena handle expired after owner closed"
            );
        }
        return NULL;
    }
    return handle.scope->blocks[handle.slot].ptr;
}

flick_error_t flick_callback_register(
    flick_scope_t *scope,
    flick_callback_fn fn,
    void *user_data,
    bool one_shot,
    flick_callback_handle_t *out_handle
) {
    if (scope == NULL || fn == NULL || out_handle == NULL) {
        return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null callback registration arg");
    }
    if (scope->state != FLICK_OWNER_OPEN && scope->state != FLICK_OWNER_CLOSING) {
        return flick_error_make(FLICK_ERR_CLOSED_OWNER, 1, "owner closed for callback");
    }
    if (scope->cb_len == scope->cb_cap) {
        uint32_t next_cap = scope->cb_cap == 0u ? 4u : scope->cb_cap * 2u;
        callback_slot_t *next = (callback_slot_t *)realloc(
            scope->callbacks,
            (size_t)next_cap * sizeof(callback_slot_t)
        );
        if (next == NULL) {
            return flick_error_make(FLICK_ERR_OOM, 1, "callback slot allocation failed");
        }
        scope->callbacks = next;
        scope->cb_cap = next_cap;
    }
    uint32_t slot = scope->cb_len;
    scope->callbacks[slot].fn = fn;
    scope->callbacks[slot].user_data = user_data;
    scope->callbacks[slot].generation = scope->generation;
    scope->callbacks[slot].one_shot = one_shot;
    scope->callbacks[slot].invoked = false;
    scope->callbacks[slot].settled = false;
    scope->cb_len += 1u;

    out_handle->scope = scope;
    out_handle->generation = scope->generation;
    out_handle->slot = slot;
    return flick_error_ok();
}

flick_error_t flick_callback_invoke(
    flick_callback_handle_t handle,
    flick_val_t arg,
    flick_val_t *result_out
) {
    if (result_out != NULL) {
        *result_out = flick_val_unit();
    }
    if (handle.scope == NULL || handle.slot >= handle.scope->cb_len) {
        flick_val_release(arg);
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 1, "invalid callback handle");
    }
    flick_scope_t *scope = handle.scope;
    callback_slot_t *slot = &scope->callbacks[handle.slot];
    if (scope->state >= FLICK_OWNER_FINALIZING
        || handle.generation != scope->generation
        || handle.generation != slot->generation
        || slot->settled)
    {
        flick_val_release(arg);
        return flick_error_make(
            FLICK_ERR_EXPIRED_HANDLE,
            2,
            "late foreign callback rejected: owning scope has closed"
        );
    }
    if (slot->one_shot && slot->invoked) {
        flick_val_release(arg);
        return flick_error_make(
            FLICK_ERR_DOUBLE_RESUME,
            2,
            "duplicate foreign callback invocation rejected (one-shot)"
        );
    }
    slot->invoked = true;
    if (slot->one_shot) {
        slot->settled = true;
    }
    return slot->fn(arg, slot->user_data, result_out);
}

flick_error_t flick_callback_settle(flick_callback_handle_t handle) {
    if (handle.scope == NULL || handle.slot >= handle.scope->cb_len) {
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 1, "invalid callback handle");
    }
    callback_slot_t *slot = &handle.scope->callbacks[handle.slot];
    if (handle.generation != slot->generation) {
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 2, "stale callback handle");
    }
    slot->settled = true;
    return flick_error_ok();
}

static void merge_cause_combine(flick_cause_t *acc, const flick_cause_t *extra) {
    if (flick_cause_is_empty(extra)) {
        return;
    }
    flick_cause_t merged = flick_cause_combine(acc, extra);
    flick_cause_free(acc);
    *acc = merged;
}

static void merge_cause_concat(flick_cause_t *acc, const flick_cause_t *extra) {
    if (flick_cause_is_empty(extra)) {
        return;
    }
    flick_cause_t merged = flick_cause_concat(acc, extra);
    flick_cause_free(acc);
    *acc = merged;
}

static void run_hooks(flick_scope_t *scope, uint32_t *cursor, flick_cause_t *c_hooks) {
    while (*cursor < scope->hook_len) {
        hook_entry_t entry = scope->hooks[*cursor];
        *cursor += 1u;
        flick_cause_t hc = entry.fn(entry.user_data);
        merge_cause_combine(c_hooks, &hc);
        flick_cause_free(&hc);
    }
}

flick_exit_t flick_scope_close(flick_scope_t *scope, flick_exit_t body_outcome) {
    if (scope == NULL) {
        return body_outcome;
    }
    /* Idempotent once closed or already finalizing (R1). */
    if (scope->state == FLICK_OWNER_CLOSED || scope->state == FLICK_OWNER_FINALIZING) {
        return body_outcome;
    }

    /* C0: transition OPEN -> CLOSING and snapshot outcome for finalizers. */
    scope->state = FLICK_OWNER_CLOSING;
    if (body_outcome.is_ok) {
        scope->closed_outcome = flick_exit_ok(flick_val_retain(body_outcome.value));
    } else {
        scope->closed_outcome = flick_exit_fail(flick_cause_clone(&body_outcome.cause));
    }
    scope->has_closed_outcome = true;

    flick_cause_t c_hooks = flick_cause_empty();
    uint32_t hook_cursor = 0u;

    /* C1: run closing hooks FIFO, including hooks registered during C1. */
    run_hooks(scope, &hook_cursor, &c_hooks);

    /* C2 & C3: interrupt children, run/join every child, run watchers/supervisors. */
    for (uint32_t i = 0u; i < scope->child_len; ++i) {
        flick_task_interrupt(scope->children[i].task, 1u);
    }
    for (uint32_t i = 0u; i < scope->child_len; ++i) {
        child_entry_t child = scope->children[i];
        flick_exit_t ex = flick_task_join(child.task);
        if (!ex.is_ok && child.supervisor != NULL) {
            bool shutdown = flick_cause_is_only_int(&ex.cause);
            flick_exit_t sup = child.supervisor(&ex.cause, shutdown, child.supervisor_data);
            if (!sup.is_ok) {
                merge_cause_combine(&c_hooks, &sup.cause);
            }
            flick_exit_release(&sup);
        }
        flick_exit_release(&ex);
        flick_task_release(child.task);
        scope->children[i].task = NULL;
    }
    scope->child_len = 0u;

    /* Re-drain any hooks registered by children or watchers before C4. */
    run_hooks(scope, &hook_cursor, &c_hooks);

    /* C4: settle/invalidate all foreign callbacks before finalizers run. */
    for (uint32_t i = 0u; i < scope->cb_len; ++i) {
        scope->callbacks[i].settled = true;
    }
    run_hooks(scope, &hook_cursor, &c_hooks);

    /* C5: transition to FINALIZING, expire all arena/callback generations, run LIFO once. */
    scope->state = FLICK_OWNER_FINALIZING;
    scope->generation = g_next_scope_gen++;

    finalizer_entry_t *fins = scope->finalizers;
    uint32_t fin_count = scope->fin_len;
    scope->finalizers = NULL;
    scope->fin_len = 0u;
    scope->fin_cap = 0u;

    flick_cause_t c_fins = flick_cause_empty();
    for (uint32_t i = fin_count; i > 0u; --i) {
        flick_cause_t fc = fins[i - 1u].fn(&scope->closed_outcome, fins[i - 1u].user_data);
        merge_cause_concat(&c_fins, &fc);
        flick_cause_free(&fc);
    }
    free(fins);

    /* C6: free slab bump-arena storage in bulk and transition to CLOSED. */
    for (uint32_t i = 0u; i < scope->block_len; ++i) {
        scope->blocks[i].ptr = NULL;
    }
    scope->block_len = 0u;
    if (scope->bump != NULL) {
        flick_bump_arena_destroy(scope->bump);
        scope->bump = NULL;
    }
    scope->state = FLICK_OWNER_CLOSED;

    flick_cause_t combined = flick_cause_combine(&c_hooks, &c_fins);
    flick_cause_free(&c_hooks);
    flick_cause_free(&c_fins);

    if (flick_cause_is_empty(&combined)) {
        return body_outcome;
    }

    flick_cause_t total = flick_cause_empty();
    if (!body_outcome.is_ok) {
        total = flick_cause_combine(&body_outcome.cause, &combined);
        flick_cause_free(&combined);
        flick_exit_release(&body_outcome);
        return flick_exit_fail(total);
    }
    flick_exit_release(&body_outcome);
    return flick_exit_fail(combined);
}

void flick_scope_destroy(flick_scope_t *scope) {
    if (scope == NULL) {
        return;
    }
    if (scope->state == FLICK_OWNER_OPEN || scope->state == FLICK_OWNER_CLOSING) {
        flick_exit_t ex = flick_scope_close(scope, flick_exit_ok(flick_val_unit()));
        flick_exit_release(&ex);
    }
    if (scope->has_closed_outcome) {
        flick_exit_release(&scope->closed_outcome);
        scope->has_closed_outcome = false;
    }
    if (scope->bump != NULL) {
        flick_bump_arena_destroy(scope->bump);
        scope->bump = NULL;
    }
    free(scope->hooks);
    free(scope->children);
    free(scope->finalizers);
    free(scope->blocks);
    free(scope->callbacks);
    free(scope);
}
