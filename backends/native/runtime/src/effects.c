/*
 * Cause algebra (R8), cold tasks with cooperative interruption/masking,
 * handler stack, and one-shot continuations.
 */
#include "flick_native.h"

#include <stdlib.h>
#include <string.h>

/* --------------------------------------------------------------------------
 * Causes (R8: concat `++`, nub-combine `(+)`, elect, recover primary head)
 * -------------------------------------------------------------------------- */

static bool reason_eq(const flick_reason_t *a, const flick_reason_t *b) {
    if (a->kind != b->kind) {
        return false;
    }
    if (a->kind == FLICK_REASON_INT) {
        return a->fiber_id == b->fiber_id;
    }
    if (a->kind == FLICK_REASON_DIE && (a->thrown || b->thrown)) {
        /* Thrown defects compare by identity, never collapsed with each other. */
        return false;
    }
    if (a->code != b->code) {
        return false;
    }
    if (a->message == b->message) {
        return true;
    }
    if (a->message == NULL || b->message == NULL) {
        return false;
    }
    return strcmp(a->message, b->message) == 0;
}

static bool cause_push(flick_cause_t *cause, flick_reason_t reason) {
    if (cause->len == cause->cap) {
        uint32_t next_cap = cause->cap == 0u ? 4u : cause->cap * 2u;
        flick_reason_t *next = (flick_reason_t *)realloc(
            cause->reasons,
            (size_t)next_cap * sizeof(flick_reason_t)
        );
        if (next == NULL) {
            return false;
        }
        cause->reasons = next;
        cause->cap = next_cap;
    }
    cause->reasons[cause->len++] = reason;
    return true;
}

static bool cause_contains(const flick_cause_t *cause, const flick_reason_t *reason) {
    for (uint32_t i = 0u; i < cause->len; ++i) {
        if (reason_eq(&cause->reasons[i], reason)) {
            return true;
        }
    }
    return false;
}

flick_cause_t flick_cause_empty(void) {
    flick_cause_t c;
    c.reasons = NULL;
    c.len = 0u;
    c.cap = 0u;
    return c;
}

flick_cause_t flick_cause_fail(int32_t code, const char *message) {
    flick_cause_t c = flick_cause_empty();
    flick_reason_t r;
    r.kind = FLICK_REASON_FAIL;
    r.code = code;
    r.fiber_id = 0u;
    r.message = message;
    r.thrown = false;
    (void)cause_push(&c, r);
    return c;
}

flick_cause_t flick_cause_die(int32_t code, const char *message, bool thrown) {
    flick_cause_t c = flick_cause_empty();
    flick_reason_t r;
    r.kind = FLICK_REASON_DIE;
    r.code = code;
    r.fiber_id = 0u;
    r.message = message;
    r.thrown = thrown;
    (void)cause_push(&c, r);
    return c;
}

flick_cause_t flick_cause_int(uint64_t fiber_id) {
    flick_cause_t c = flick_cause_empty();
    flick_reason_t r;
    r.kind = FLICK_REASON_INT;
    r.code = 0;
    r.fiber_id = fiber_id;
    r.message = NULL;
    r.thrown = false;
    (void)cause_push(&c, r);
    return c;
}

flick_cause_t flick_cause_clone(const flick_cause_t *cause) {
    flick_cause_t out = flick_cause_empty();
    if (cause == NULL || cause->len == 0u) {
        return out;
    }
    out.reasons = (flick_reason_t *)malloc((size_t)cause->len * sizeof(flick_reason_t));
    if (out.reasons == NULL) {
        return out;
    }
    memcpy(out.reasons, cause->reasons, (size_t)cause->len * sizeof(flick_reason_t));
    out.len = cause->len;
    out.cap = cause->len;
    return out;
}

void flick_cause_free(flick_cause_t *cause) {
    if (cause == NULL) {
        return;
    }
    free(cause->reasons);
    cause->reasons = NULL;
    cause->len = 0u;
    cause->cap = 0u;
}

flick_cause_t flick_cause_concat(const flick_cause_t *lhs, const flick_cause_t *rhs) {
    flick_cause_t out = flick_cause_empty();
    if (lhs != NULL) {
        for (uint32_t i = 0u; i < lhs->len; ++i) {
            (void)cause_push(&out, lhs->reasons[i]);
        }
    }
    if (rhs != NULL) {
        for (uint32_t i = 0u; i < rhs->len; ++i) {
            (void)cause_push(&out, rhs->reasons[i]);
        }
    }
    return out;
}

flick_cause_t flick_cause_combine(const flick_cause_t *lhs, const flick_cause_t *rhs) {
    bool lhs_empty = lhs == NULL || lhs->len == 0u;
    bool rhs_empty = rhs == NULL || rhs->len == 0u;
    if (lhs_empty && rhs_empty) {
        return flick_cause_empty();
    }
    if (lhs_empty) {
        return flick_cause_clone(rhs);
    }
    if (rhs_empty) {
        return flick_cause_clone(lhs);
    }
    flick_cause_t out = flick_cause_empty();
    for (uint32_t i = 0u; i < lhs->len; ++i) {
        if (!cause_contains(&out, &lhs->reasons[i])) {
            (void)cause_push(&out, lhs->reasons[i]);
        }
    }
    for (uint32_t i = 0u; i < rhs->len; ++i) {
        if (!cause_contains(&out, &rhs->reasons[i])) {
            (void)cause_push(&out, rhs->reasons[i]);
        }
    }
    return out;
}

bool flick_cause_has_die(const flick_cause_t *cause) {
    if (cause == NULL) {
        return false;
    }
    for (uint32_t i = 0u; i < cause->len; ++i) {
        if (cause->reasons[i].kind == FLICK_REASON_DIE) {
            return true;
        }
    }
    return false;
}

bool flick_cause_is_empty(const flick_cause_t *cause) {
    return cause == NULL || cause->len == 0u;
}

bool flick_cause_is_only_int(const flick_cause_t *cause) {
    if (cause == NULL || cause->len == 0u) {
        return false;
    }
    for (uint32_t i = 0u; i < cause->len; ++i) {
        if (cause->reasons[i].kind != FLICK_REASON_INT) {
            return false;
        }
    }
    return true;
}

flick_cause_t flick_cause_elect(const flick_cause_t *cause) {
    flick_cause_t out = flick_cause_clone(cause);
    if (!flick_cause_has_die(&out)) {
        return out;
    }
    for (uint32_t i = 0u; i < out.len; ++i) {
        if (out.reasons[i].kind == FLICK_REASON_FAIL) {
            out.reasons[i].kind = FLICK_REASON_DIE;
        }
    }
    return out;
}

const flick_reason_t *flick_cause_primary_fail(const flick_cause_t *cause) {
    if (cause == NULL || flick_cause_has_die(cause)) {
        return NULL;
    }
    for (uint32_t i = 0u; i < cause->len; ++i) {
        if (cause->reasons[i].kind == FLICK_REASON_FAIL) {
            return &cause->reasons[i];
        }
    }
    return NULL;
}

flick_exit_t flick_exit_ok(flick_val_t value) {
    flick_exit_t ex;
    ex.is_ok = true;
    ex.value = value;
    ex.cause = flick_cause_empty();
    return ex;
}

flick_exit_t flick_exit_fail(flick_cause_t cause) {
    flick_exit_t ex;
    ex.is_ok = false;
    ex.value = flick_val_unit();
    ex.cause = cause;
    return ex;
}

void flick_exit_release(flick_exit_t *exit_val) {
    if (exit_val == NULL) {
        return;
    }
    if (exit_val->is_ok) {
        flick_val_release(exit_val->value);
        exit_val->value = flick_val_unit();
    }
    flick_cause_free(&exit_val->cause);
}

/* --------------------------------------------------------------------------
 * Cold tasks with sticky interruption & mask depth
 * -------------------------------------------------------------------------- */

struct flick_task {
    flick_header_t header;
    uint64_t fiber_id;
    flick_task_fn fn;
    void *env;
    void (*drop_env)(void *);
    uint32_t mask_depth;
    uint64_t interrupt_by;
    bool started;
    bool done;
    flick_exit_t outcome;
};

static uint64_t g_next_fiber_id = 1u;

static void drop_task(flick_header_t *hdr) {
    flick_task_t *task = (flick_task_t *)hdr;
    if (task->env != NULL && task->drop_env != NULL) {
        task->drop_env(task->env);
        task->env = NULL;
    }
    flick_exit_release(&task->outcome);
}

flick_task_t *flick_task_cold(flick_task_fn fn, void *env, void (*drop_env)(void *)) {
    if (fn == NULL) {
        if (env != NULL && drop_env != NULL) {
            drop_env(env);
        }
        return NULL;
    }
    flick_task_t *task = (flick_task_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_task_t),
        FLICK_TAG_TASK,
        drop_task
    );
    if (task == NULL) {
        if (env != NULL && drop_env != NULL) {
            drop_env(env);
        }
        return NULL;
    }
    task->fiber_id = g_next_fiber_id++;
    task->fn = fn;
    task->env = env;
    task->drop_env = drop_env;
    task->mask_depth = 0u;
    task->interrupt_by = 0u;
    task->started = false;
    task->done = false;
    task->outcome = flick_exit_ok(flick_val_unit());
    return task;
}

uint64_t flick_task_id(const flick_task_t *task) {
    return task != NULL ? task->fiber_id : 0u;
}

bool flick_task_is_started(const flick_task_t *task) {
    return task != NULL && task->started;
}

bool flick_task_is_done(const flick_task_t *task) {
    return task != NULL && task->done;
}

void flick_task_mask(flick_task_t *task) {
    if (task != NULL && task->mask_depth != UINT32_MAX) {
        task->mask_depth += 1u;
    }
}

void flick_task_unmask(flick_task_t *task) {
    if (task != NULL && task->mask_depth > 0u) {
        task->mask_depth -= 1u;
    }
}

bool flick_task_interrupt_point(flick_task_t *task) {
    if (task == NULL) {
        return false;
    }
    return task->mask_depth == 0u && task->interrupt_by != 0u;
}

void flick_task_interrupt(flick_task_t *task, uint64_t by_fiber) {
    if (task == NULL) {
        return;
    }
    if (task->interrupt_by == 0u) {
        task->interrupt_by = by_fiber == 0u ? 1u : by_fiber;
    }
}

static flick_exit_t clone_exit(const flick_exit_t *src) {
    if (src->is_ok) {
        return flick_exit_ok(flick_val_retain(src->value));
    }
    return flick_exit_fail(flick_cause_clone(&src->cause));
}

flick_exit_t flick_task_run(flick_task_t *task) {
    if (task == NULL) {
        return flick_exit_fail(flick_cause_die(1, "null task", false));
    }
    if (task->done) {
        return clone_exit(&task->outcome);
    }
    task->started = true;
    flick_exit_t res = task->fn(task, task->env);
    if (task->env != NULL && task->drop_env != NULL) {
        task->drop_env(task->env);
        task->env = NULL;
    }
    task->outcome = res;
    task->done = true;
    return clone_exit(&task->outcome);
}

flick_exit_t flick_task_join(flick_task_t *task) {
    return flick_task_run(task);
}

void flick_task_release(flick_task_t *task) {
    if (task != NULL) {
        flick_rc_release(&task->header);
    }
}

/* --------------------------------------------------------------------------
 * One-shot continuations and dynamic handler stack
 * -------------------------------------------------------------------------- */

struct flick_cont {
    flick_header_t header;
    flick_cont_fn fn;
    void *env;
    void (*drop_env)(void *);
    bool consumed;
};

static void drop_cont(flick_header_t *hdr) {
    flick_cont_t *cont = (flick_cont_t *)hdr;
    if (cont->env != NULL && cont->drop_env != NULL) {
        cont->drop_env(cont->env);
        cont->env = NULL;
    }
}

flick_cont_t *flick_cont_new(flick_cont_fn fn, void *env, void (*drop_env)(void *)) {
    if (fn == NULL) {
        if (env != NULL && drop_env != NULL) {
            drop_env(env);
        }
        return NULL;
    }
    flick_cont_t *cont = (flick_cont_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_cont_t),
        FLICK_TAG_CONT,
        drop_cont
    );
    if (cont == NULL) {
        if (env != NULL && drop_env != NULL) {
            drop_env(env);
        }
        return NULL;
    }
    cont->fn = fn;
    cont->env = env;
    cont->drop_env = drop_env;
    cont->consumed = false;
    return cont;
}

bool flick_cont_is_consumed(const flick_cont_t *cont) {
    return cont == NULL || cont->consumed;
}

flick_val_t flick_cont_resume(flick_cont_t *cont, flick_val_t value, flick_error_t *err_out) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    if (cont == NULL) {
        flick_val_release(value);
        if (err_out != NULL) {
            *err_out = flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null continuation");
        }
        return flick_val_unit();
    }
    if (cont->consumed) {
        flick_val_release(value);
        if (err_out != NULL) {
            *err_out = flick_error_make(
                FLICK_ERR_DOUBLE_RESUME,
                1,
                "continuation already resumed (one-shot violation)"
            );
        }
        return flick_val_unit();
    }
    cont->consumed = true;
    flick_val_t out = cont->fn(value, cont->env, err_out);
    if (cont->env != NULL && cont->drop_env != NULL) {
        cont->drop_env(cont->env);
        cont->env = NULL;
    }
    return out;
}

void flick_cont_release(flick_cont_t *cont) {
    if (cont != NULL) {
        flick_rc_release(&cont->header);
    }
}

static flick_handler_frame_t *g_handler_top = NULL;

void flick_handler_push(flick_handler_frame_t *frame) {
    if (frame == NULL) {
        return;
    }
    frame->prev = g_handler_top;
    g_handler_top = frame;
}

void flick_handler_pop(flick_handler_frame_t *frame) {
    if (frame != NULL && g_handler_top == frame) {
        g_handler_top = frame->prev;
        frame->prev = NULL;
    }
}

flick_val_t flick_handler_perform(
    uint64_t effect_id,
    uint32_t op_id,
    flick_val_t arg,
    flick_cont_t *cont,
    flick_error_t *err_out
) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    flick_handler_frame_t *cursor = g_handler_top;
    while (cursor != NULL) {
        if (cursor->effect_id == effect_id) {
            return cursor->arm(op_id, arg, cont, cursor->env, err_out);
        }
        cursor = cursor->prev;
    }
    flick_val_release(arg);
    if (err_out != NULL) {
        *err_out = flick_error_make(FLICK_ERR_DIE, 1, "unhandled effect operation");
    }
    return flick_val_unit();
}
