/*
 * Compact one-shot continuation frames, bounded freelist pool, bounded-stack
 * trampoline driver, and async cancellation/settlement (#2532).
 *
 * Compiles identically for native C99 hosts and freestanding wasm32-unknown-unknown.
 */
#include "flick_native.h"

#ifdef __wasm__
extern void *flick_wasm_calloc(size_t count, size_t size);
extern void flick_wasm_free(void *ptr);
static void *cps_alloc_zero(size_t nbytes) { return flick_wasm_calloc(1u, nbytes); }
static void cps_free_raw(void *ptr) { flick_wasm_free(ptr); }
static void cps_zero_mem(void *ptr, size_t nbytes) {
    unsigned char *p = (unsigned char *)ptr;
    for (size_t i = 0u; i < nbytes; ++i) {
        p[i] = 0u;
    }
}
#else
#include <stdlib.h>
#include <string.h>
static void *cps_alloc_zero(size_t nbytes) { return calloc(1u, nbytes); }
static void cps_free_raw(void *ptr) { free(ptr); }
static void cps_zero_mem(void *ptr, size_t nbytes) { memset(ptr, 0, nbytes); }
#endif

/* Bounded pool segmented by exact slot count for small frames (0..=8 live slots). */
#define FLICK_POOL_MAX_SLOTS 9u

static flick_cps_frame_t *g_pool_heads[FLICK_POOL_MAX_SLOTS] = {0};
static size_t g_pool_max_bytes = FLICK_CONT_POOL_DEFAULT_MAX_BYTES;
static flick_cont_stats_t g_cps_stats = {0};

static uint32_t frame_total_bytes(uint32_t live_slots) {
    size_t hdr = (sizeof(flick_cps_frame_t) + 7u) & ~(size_t)7u;
    size_t total = hdr + (size_t)live_slots * sizeof(uint64_t);
    return (uint32_t)total;
}

static uint64_t *frame_slots_base(flick_cps_frame_t *frame) {
    size_t hdr = (sizeof(flick_cps_frame_t) + 7u) & ~(size_t)7u;
    return (uint64_t *)(((unsigned char *)frame) + hdr);
}

static void record_retained_peak(void) {
    uint64_t total_retained = g_cps_stats.pooled_bytes;
    if (total_retained > g_cps_stats.peak_retained_bytes) {
        g_cps_stats.peak_retained_bytes = total_retained;
    }
}

flick_cont_stats_t flick_cont_stats(void) {
    return g_cps_stats;
}

void flick_cont_stats_reset(void) {
    cps_zero_mem(&g_cps_stats, sizeof(g_cps_stats));
}

void flick_cont_pool_set_limit(size_t max_bytes) {
    g_pool_max_bytes = max_bytes;
    if (g_cps_stats.pooled_bytes > (uint64_t)g_pool_max_bytes) {
        flick_cont_pool_drain();
    }
}

void flick_cont_pool_drain(void) {
    for (uint32_t i = 0u; i < FLICK_POOL_MAX_SLOTS; ++i) {
        flick_cps_frame_t *node = g_pool_heads[i];
        g_pool_heads[i] = NULL;
        while (node != NULL) {
            flick_cps_frame_t *next = node->parent;
            uint32_t sz = node->frame_bytes;
            if (g_cps_stats.pooled_frames > 0u) {
                g_cps_stats.pooled_frames -= 1u;
            }
            if (g_cps_stats.pooled_bytes >= (uint64_t)sz) {
                g_cps_stats.pooled_bytes -= (uint64_t)sz;
            } else {
                g_cps_stats.pooled_bytes = 0u;
            }
            g_cps_stats.frames_freed += 1u;
            cps_free_raw(node);
            node = next;
        }
    }
}

static void frame_release_storage(flick_cps_frame_t *frame) {
    if (frame == NULL) {
        return;
    }
    uint32_t sz = frame->frame_bytes;
    uint32_t slots = frame->live_slots;
    if (g_cps_stats.live_frames > 0u) {
        g_cps_stats.live_frames -= 1u;
    }
    /* Never reuse a frame if an external host registration still holds it or pool cap is full. */
    if (frame->host_pending == 0u
        && slots < FLICK_POOL_MAX_SLOTS
        && g_cps_stats.pooled_bytes + (uint64_t)sz <= (uint64_t)g_pool_max_bytes)
    {
        if (frame->owner_scope != NULL) {
            frame->owner_scope = NULL;
            frame->owner_generation = 0u;
        }
        frame->header.rc = 1u;
        frame->parent = g_pool_heads[slots];
        g_pool_heads[slots] = frame;
        g_cps_stats.pooled_frames += 1u;
        g_cps_stats.pooled_bytes += (uint64_t)sz;
        record_retained_peak();
        return;
    }
    g_cps_stats.frames_freed += 1u;
    cps_free_raw(frame);
}

static void frame_cleanup_slots_once(flick_cps_frame_t *frame) {
    if (frame == NULL) {
        return;
    }
    if (frame->drop_slots != NULL) {
        flick_cps_drop_slots_fn drop = frame->drop_slots;
        frame->drop_slots = NULL;
        drop(frame);
    }
}

static flick_cps_owner_state_fn g_owner_state_fn = NULL;

void flick_cps_set_owner_state_query(flick_cps_owner_state_fn fn) {
    g_owner_state_fn = fn;
}

static bool owner_is_closed(const flick_cps_frame_t *frame) {
    if (frame == NULL || frame->owner_scope == NULL || g_owner_state_fn == NULL) {
        return false;
    }
    return g_owner_state_fn(frame->owner_scope) >= FLICK_OWNER_FINALIZING;
}

flick_cps_frame_t *flick_cps_frame_alloc(
    flick_cps_step_fn resume_fn,
    uint32_t resume_state,
    uint32_t live_slots,
    flick_cps_drop_slots_fn drop_slots
) {
    flick_cps_frame_t *frame = NULL;
    if (live_slots < FLICK_POOL_MAX_SLOTS && g_pool_heads[live_slots] != NULL) {
        frame = g_pool_heads[live_slots];
        g_pool_heads[live_slots] = frame->parent;
        frame->parent = NULL;
        g_cps_stats.pooled_frames -= 1u;
        g_cps_stats.pooled_bytes -= (uint64_t)frame->frame_bytes;
        if (drop_slots != NULL && live_slots > 0u) {
            uint64_t *slots = frame_slots_base(frame);
            for (uint32_t i = 0u; i < live_slots; ++i) { slots[i] = 0u; }
        }
        frame->resume_fn = resume_fn;
        frame->drop_slots = drop_slots;
        frame->resume_state = resume_state;
        frame->state = FLICK_FRAME_ACTIVE;
        g_cps_stats.frames_reused += 1u;
    } else {
        uint32_t total = frame_total_bytes(live_slots);
        frame = (flick_cps_frame_t *)cps_alloc_zero((size_t)total);
        if (frame == NULL) {
            return NULL;
        }
        frame->header.rc = 1u;
        frame->header.tag = FLICK_TAG_CONT;
        frame->header.size = total;
        frame->resume_fn = resume_fn;
        frame->drop_slots = drop_slots;
        frame->resume_state = resume_state;
        frame->live_slots = live_slots;
        frame->frame_bytes = total;
        frame->state = FLICK_FRAME_ACTIVE;
        g_cps_stats.frames_allocated += 1u;
    }

    g_cps_stats.live_frames += 1u;
    if (g_cps_stats.live_frames > g_cps_stats.peak_live_frames) {
        g_cps_stats.peak_live_frames = g_cps_stats.live_frames;
    }
    return frame;
}

uint64_t *flick_cps_frame_slot_ptr(flick_cps_frame_t *frame, uint32_t index) {
    if (frame == NULL || index >= frame->live_slots) {
        return NULL;
    }
    return frame_slots_base(frame) + index;
}

void flick_cps_frame_set_suspend(
    flick_cps_frame_t *frame,
    uint64_t effect_id,
    uint32_t op_id,
    uint64_t arg_bits
) {
    if (frame == NULL) {
        return;
    }
    frame->effect_id = effect_id;
    frame->op_id = op_id;
    frame->arg_bits = arg_bits;
}

uint64_t flick_cps_frame_effect_id(const flick_cps_frame_t *frame) {
    return frame != NULL ? frame->effect_id : 0u;
}

uint32_t flick_cps_frame_op_id(const flick_cps_frame_t *frame) {
    return frame != NULL ? frame->op_id : 0u;
}

uint64_t flick_cps_frame_arg_bits(const flick_cps_frame_t *frame) {
    return frame != NULL ? frame->arg_bits : 0u;
}

uint32_t flick_cps_frame_resume_state(const flick_cps_frame_t *frame) {
    return frame != NULL ? frame->resume_state : 0u;
}

uint32_t flick_cps_frame_live_slots(const flick_cps_frame_t *frame) {
    return frame != NULL ? frame->live_slots : 0u;
}

uint32_t flick_cps_frame_bytes(const flick_cps_frame_t *frame) {
    return frame != NULL ? frame->frame_bytes : 0u;
}

flick_cps_frame_t *flick_cps_frame_push_parent(
    flick_cps_frame_t *inner_head,
    flick_cps_frame_t *outer_frame
) {
    if (inner_head == NULL) {
        return outer_frame;
    }
    if (outer_frame == NULL) {
        return inner_head;
    }
    flick_cps_frame_t *tail = inner_head;
    while (tail->parent != NULL) {
        tail = tail->parent;
    }
    tail->parent = outer_frame;
    return inner_head;
}

void flick_cps_frame_bind_owner(
    flick_cps_frame_t *frame,
    flick_scope_t *scope,
    uint64_t generation
) {
    if (frame == NULL) {
        return;
    }
    frame->owner_scope = scope;
    frame->owner_generation = generation;
}

static int32_t write_cps_err(flick_cps_res_t *out, flick_error_kind_t kind) {
    if (out != NULL) {
        out->tag = FLICK_CPS_ERROR;
        out->err_code = (int32_t)kind;
        out->val_bits = 0u;
        out->frame = NULL;
    }
    return FLICK_CPS_ERROR;
}

void flick_cps_frame_drop(flick_cps_frame_t *frame) {
    /* Iteratively drop the continuation chain in LIFO (innermost-first) order. */
    flick_cps_frame_t *cur = frame;
    while (cur != NULL) {
        flick_cps_frame_t *next = cur->parent;
        if (cur->header.rc > 1u) {
            cur->header.rc -= 1u;
            return;
        }
        cur->parent = NULL;
        if (cur->state == FLICK_FRAME_ACTIVE) {
            cur->state = FLICK_FRAME_DROPPED;
            frame_cleanup_slots_once(cur);
        }
        frame_release_storage(cur);
        cur = next;
    }
}

flick_error_t flick_cps_frame_cancel(flick_cps_frame_t *frame) {
    if (frame == NULL) {
        return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null continuation frame");
    }
    if (frame->state != FLICK_FRAME_ACTIVE) {
        g_cps_stats.stale_callbacks += 1u;
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 1, "continuation already settled");
    }
    /* Settle entire chain as CANCELLED and release live slots in LIFO order. */
    flick_cps_frame_t *cur = frame;
    while (cur != NULL) {
        if (cur->state == FLICK_FRAME_ACTIVE) {
            cur->state = FLICK_FRAME_CANCELLED;
            frame_cleanup_slots_once(cur);
        }
        cur = cur->parent;
    }
    g_cps_stats.cancellations += 1u;
    return flick_error_ok();
}

int32_t flick_cps_frame_drive(
    flick_cps_frame_t *frame,
    uint64_t resume_bits,
    flick_cps_res_t *out
) {
    if (frame == NULL || out == NULL) {
        return write_cps_err(out, FLICK_ERR_INVALID_ARG);
    }
    if (frame->state != FLICK_FRAME_ACTIVE) {
        g_cps_stats.double_resumes += 1u;
        return write_cps_err(
            out,
            frame->state == FLICK_FRAME_RESUMED ? FLICK_ERR_DOUBLE_RESUME : FLICK_ERR_EXPIRED_HANDLE
        );
    }
    /* Fast path: unowned single-frame resume writes directly into `out` with zero copies. */
    if (frame->owner_scope == NULL && frame->parent == NULL && frame->header.rc <= 1u) {
        frame->state = FLICK_FRAME_RESUMED;
        g_cps_stats.total_resumes += 1u;
        g_cps_stats.trampoline_steps += 1u;
        flick_cps_step_fn step = frame->resume_fn;
        int32_t tag = step(frame, resume_bits, out);
        out->tag = tag;
        frame->drop_slots = NULL;
        frame_release_storage(frame);
        return tag;
    }
    if (owner_is_closed(frame)) {
        (void)flick_cps_frame_cancel(frame);
        return write_cps_err(out, FLICK_ERR_CLOSED_OWNER);
    }

    flick_cps_frame_t *cur = frame;
    uint64_t val = resume_bits;

    /* Flat bounded-stack trampoline over the continuation chain. */
    for (;;) {
        if (cur->state != FLICK_FRAME_ACTIVE) {
            g_cps_stats.double_resumes += 1u;
            return write_cps_err(out, FLICK_ERR_DOUBLE_RESUME);
        }
        if (owner_is_closed(cur)) {
            (void)flick_cps_frame_cancel(cur);
            return write_cps_err(out, FLICK_ERR_CLOSED_OWNER);
        }
        cur->state = FLICK_FRAME_RESUMED;
        g_cps_stats.total_resumes += 1u;
        g_cps_stats.trampoline_steps += 1u;

        flick_cps_frame_t *parent = cur->parent;
        cur->parent = NULL;
        /* Step function owns reading live slots from `cur`; clear drop hook after step. */
        flick_cps_step_fn step = cur->resume_fn;
        flick_cps_res_t step_res = {FLICK_CPS_DONE, 0, 0u, NULL};
        int32_t tag = step(cur, val, &step_res);
        step_res.tag = tag;
        cur->drop_slots = NULL;
        if (cur->header.rc <= 1u) {
            frame_release_storage(cur);
        } else {
            cur->header.rc -= 1u;
        }

        if (step_res.tag == FLICK_CPS_SUSPEND) {
            if (parent != NULL) {
                step_res.frame = flick_cps_frame_push_parent(step_res.frame, parent);
            }
            *out = step_res;
            return FLICK_CPS_SUSPEND;
        }
        if (step_res.tag == FLICK_CPS_ERROR) {
            if (parent != NULL) {
                flick_cps_frame_drop(parent);
            }
            *out = step_res;
            return FLICK_CPS_ERROR;
        }
        /* FLICK_CPS_DONE: feed value into parent frame if any, else return directly. */
        if (parent == NULL) {
            *out = step_res;
            return FLICK_CPS_DONE;
        }
        val = step_res.val_bits;
        cur = parent;
    }
}

flick_error_t flick_cps_async_register(
    flick_cps_frame_t *frame,
    flick_scope_t *owner_scope,
    uint64_t owner_generation,
    flick_cps_async_reg_t *out_reg
) {
    if (frame == NULL || out_reg == NULL) {
        return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null async registration arg");
    }
    if (frame->state != FLICK_FRAME_ACTIVE) {
        g_cps_stats.stale_callbacks += 1u;
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 1, "cannot register settled frame");
    }
    if (owner_scope != NULL) {
        flick_cps_frame_bind_owner(frame, owner_scope, owner_generation);
        if (owner_is_closed(frame)) {
            (void)flick_cps_frame_cancel(frame);
            return flick_error_make(FLICK_ERR_CLOSED_OWNER, 1, "owner scope already closed");
        }
    }
    frame->host_pending += 1u;
    frame->header.rc += 1u;
    out_reg->frame = frame;
    out_reg->owner_scope = owner_scope;
    out_reg->owner_generation = owner_generation;
    out_reg->settled = 0u;
    out_reg->reserved = 0u;
    return flick_error_ok();
}

int32_t flick_cps_async_complete(
    flick_cps_async_reg_t *reg,
    uint64_t value_bits,
    flick_cps_res_t *out
) {
    if (reg == NULL || out == NULL) {
        g_cps_stats.stale_callbacks += 1u;
        return write_cps_err(out, FLICK_ERR_INVALID_ARG);
    }
    if (reg->settled != 0u) {
        g_cps_stats.stale_callbacks += 1u;
        return write_cps_err(out, FLICK_ERR_DOUBLE_RESUME);
    }
    if (reg->frame == NULL) {
        g_cps_stats.stale_callbacks += 1u;
        return write_cps_err(out, FLICK_ERR_INVALID_ARG);
    }
    reg->settled = 1u;
    flick_cps_frame_t *frame = reg->frame;
    reg->frame = NULL;
    if (frame->host_pending > 0u) {
        frame->host_pending -= 1u;
    }
    if (frame->state != FLICK_FRAME_ACTIVE) {
        g_cps_stats.stale_callbacks += 1u;
        flick_cps_frame_drop(frame);
        return write_cps_err(out, FLICK_ERR_EXPIRED_HANDLE);
    }
    if (owner_is_closed(frame)) {
        (void)flick_cps_frame_cancel(frame);
        flick_cps_frame_drop(frame);
        return write_cps_err(out, FLICK_ERR_CLOSED_OWNER);
    }
    /* Release the registration's extra RC hold before driving so frame recycles on completion. */
    if (frame->header.rc > 1u) {
        frame->header.rc -= 1u;
    }
    return flick_cps_frame_drive(frame, value_bits, out);
}

flick_error_t flick_cps_async_cancel(flick_cps_async_reg_t *reg) {
    if (reg == NULL || reg->frame == NULL) {
        g_cps_stats.stale_callbacks += 1u;
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 1, "async registration already settled");
    }
    if (reg->settled != 0u) {
        g_cps_stats.stale_callbacks += 1u;
        return flick_error_make(FLICK_ERR_EXPIRED_HANDLE, 1, "async registration already settled");
    }
    reg->settled = 1u;
    flick_cps_frame_t *frame = reg->frame;
    reg->frame = NULL;
    if (frame->host_pending > 0u) {
        frame->host_pending -= 1u;
    }
    flick_error_t err = flick_cps_frame_cancel(frame);
    flick_cps_frame_drop(frame);
    return err;
}
