/*
 * Perceus reference-counting allocator, DropReuse/Reuse, aggregates, closures,
 * foreign ownership boxes, and M3 Ref cycle-policy helpers.
 */
#include "flick_native.h"

#include <stdlib.h>
#include <string.h>

static flick_alloc_stats_t g_stats = {0};

uint32_t flick_native_abi_version(void) {
    return FLICK_NATIVE_ABI_VERSION;
}

flick_alloc_stats_t flick_alloc_stats(void) {
    return g_stats;
}

void flick_alloc_stats_reset(void) {
    memset(&g_stats, 0, sizeof(g_stats));
}

static void record_alloc(uint32_t size) {
    g_stats.allocations += 1u;
    g_stats.live_allocations += 1u;
    g_stats.live_bytes += (uint64_t)size;
    if (g_stats.live_allocations > g_stats.peak_live_allocations) {
        g_stats.peak_live_allocations = g_stats.live_allocations;
    }
    if (g_stats.live_bytes > g_stats.peak_live_bytes) {
        g_stats.peak_live_bytes = g_stats.live_bytes;
    }
}

static void record_free(uint32_t size) {
    g_stats.frees += 1u;
    if (g_stats.live_allocations > 0u) {
        g_stats.live_allocations -= 1u;
    }
    if (g_stats.live_bytes >= (uint64_t)size) {
        g_stats.live_bytes -= (uint64_t)size;
    } else {
        g_stats.live_bytes = 0u;
    }
}

flick_header_t *flick_rc_alloc(uint32_t total_size, uint16_t tag, flick_drop_fn drop) {
    if (total_size < (uint32_t)sizeof(flick_header_t)) {
        total_size = (uint32_t)sizeof(flick_header_t);
    }
    flick_header_t *hdr = (flick_header_t *)calloc(1u, (size_t)total_size);
    if (hdr == NULL) {
        return NULL;
    }
    hdr->rc = 1u;
    hdr->tag = tag;
    hdr->flags = FLICK_FLAG_NONE;
    hdr->size = total_size;
    hdr->arena_gen = 0u;
    hdr->drop = drop;
    record_alloc(total_size);
    return hdr;
}

flick_header_t *flick_rc_retain(flick_header_t *obj) {
    if (obj == NULL) {
        return NULL;
    }
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        return obj;
    }
    if (obj->rc != UINT32_MAX) {
        obj->rc += 1u;
    }
    return obj;
}

bool flick_rc_is_unique(const flick_header_t *obj) {
    if (obj == NULL) {
        return false;
    }
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        return false;
    }
    return obj->rc == 1u;
}

void flick_rc_release(flick_header_t *obj) {
    if (obj == NULL) {
        return;
    }
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        return;
    }
    if (obj->rc > 1u) {
        obj->rc -= 1u;
        return;
    }
    uint32_t sz = obj->size;
    flick_drop_fn drop = obj->drop;
    obj->rc = 0u;
    if (drop != NULL) {
        drop(obj);
    }
    record_free(sz);
    free(obj);
}

flick_header_t *flick_rc_drop_reuse(flick_header_t *obj) {
    if (obj == NULL) {
        return NULL;
    }
    if (!flick_rc_is_unique(obj)) {
        flick_rc_release(obj);
        return NULL;
    }
    if (obj->drop != NULL) {
        obj->drop(obj);
        obj->drop = NULL;
    }
    obj->flags |= FLICK_FLAG_UNIQUE_REUSED;
    return obj;
}

flick_header_t *flick_rc_reuse(
    flick_header_t *token,
    uint32_t total_size,
    uint16_t tag,
    flick_drop_fn drop
) {
    if (total_size < (uint32_t)sizeof(flick_header_t)) {
        total_size = (uint32_t)sizeof(flick_header_t);
    }
    if (token != NULL && token->size == total_size) {
        uint8_t *payload = ((uint8_t *)token) + sizeof(flick_header_t);
        size_t payload_len = (size_t)total_size - sizeof(flick_header_t);
        if (payload_len > 0u) {
            memset(payload, 0, payload_len);
        }
        token->rc = 1u;
        token->tag = tag;
        token->flags = FLICK_FLAG_UNIQUE_REUSED;
        token->drop = drop;
        g_stats.reuses += 1u;
        return token;
    }
    if (token != NULL) {
        uint32_t old_size = token->size;
        record_free(old_size);
        free(token);
    }
    return flick_rc_alloc(total_size, tag, drop);
}

flick_val_t flick_val_retain(flick_val_t val) {
    if (val.kind == FLICK_VAL_OBJ && val.as.obj != NULL) {
        (void)flick_rc_retain(val.as.obj);
    }
    return val;
}

void flick_val_release(flick_val_t val) {
    if (val.kind == FLICK_VAL_OBJ && val.as.obj != NULL) {
        flick_rc_release(val.as.obj);
    }
}

static void drop_adt(flick_header_t *hdr) {
    flick_adt_t *adt = (flick_adt_t *)hdr;
    for (uint32_t i = 0u; i < adt->field_count; ++i) {
        flick_val_release(adt->fields[i]);
        adt->fields[i] = flick_val_unit();
    }
}

static uint32_t adt_total_size(uint32_t field_count) {
    size_t extra = field_count > 1u ? (size_t)(field_count - 1u) * sizeof(flick_val_t) : 0u;
    return (uint32_t)(sizeof(flick_adt_t) + extra);
}

flick_adt_t *flick_adt_new(uint32_t ctor_tag, uint32_t field_count, const flick_val_t *fields) {
    return flick_adt_reuse(NULL, ctor_tag, field_count, fields);
}

flick_adt_t *flick_adt_reuse(
    flick_header_t *token,
    uint32_t ctor_tag,
    uint32_t field_count,
    const flick_val_t *fields
) {
    uint32_t total = adt_total_size(field_count);
    flick_adt_t *adt = (flick_adt_t *)flick_rc_reuse(token, total, FLICK_TAG_ADT, drop_adt);
    if (adt == NULL) {
        return NULL;
    }
    adt->ctor_tag = ctor_tag;
    adt->field_count = field_count;
    for (uint32_t i = 0u; i < field_count; ++i) {
        adt->fields[i] = fields != NULL ? fields[i] : flick_val_unit();
    }
    return adt;
}

uint32_t flick_adt_tag(const flick_adt_t *adt) {
    return adt != NULL ? adt->ctor_tag : 0u;
}

uint32_t flick_adt_field_count(const flick_adt_t *adt) {
    return adt != NULL ? adt->field_count : 0u;
}

flick_val_t flick_adt_field_borrow(const flick_adt_t *adt, uint32_t index) {
    if (adt == NULL || index >= adt->field_count) {
        return flick_val_unit();
    }
    return adt->fields[index];
}

static void drop_closure(flick_header_t *hdr) {
    flick_closure_t *closure = (flick_closure_t *)hdr;
    for (uint32_t i = 0u; i < closure->env_len; ++i) {
        flick_val_release(closure->env[i]);
        closure->env[i] = flick_val_unit();
    }
}

flick_closure_t *flick_closure_new(
    flick_closure_fn entry,
    uint32_t arity,
    uint32_t env_len,
    const flick_val_t *captures
) {
    if (entry == NULL) {
        return NULL;
    }
    size_t extra = env_len > 1u ? (size_t)(env_len - 1u) * sizeof(flick_val_t) : 0u;
    uint32_t total = (uint32_t)(sizeof(flick_closure_t) + extra);
    flick_closure_t *closure = (flick_closure_t *)flick_rc_alloc(
        total,
        FLICK_TAG_CLOSURE,
        drop_closure
    );
    if (closure == NULL) {
        return NULL;
    }
    closure->entry = entry;
    closure->arity = arity;
    closure->env_len = env_len;
    for (uint32_t i = 0u; i < env_len; ++i) {
        closure->env[i] = captures != NULL ? captures[i] : flick_val_unit();
    }
    return closure;
}

flick_val_t flick_closure_call(
    flick_closure_t *closure,
    flick_val_t arg,
    flick_error_t *err_out
) {
    if (err_out != NULL) {
        *err_out = flick_error_ok();
    }
    if (closure == NULL || closure->entry == NULL) {
        if (err_out != NULL) {
            *err_out = flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null closure");
        }
        return flick_val_unit();
    }
    return closure->entry(closure, arg, err_out);
}

static void drop_ref(flick_header_t *hdr) {
    flick_ref_t *ref = (flick_ref_t *)hdr;
    flick_val_t val = ref->value;
    ref->value = flick_val_unit();
    flick_val_release(val);
}

flick_ref_t *flick_ref_new(flick_val_t initial) {
    flick_ref_t *ref = (flick_ref_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_ref_t),
        FLICK_TAG_REF,
        drop_ref
    );
    if (ref == NULL) {
        flick_val_release(initial);
        return NULL;
    }
    ref->value = initial;
    return ref;
}

flick_val_t flick_ref_get_retained(const flick_ref_t *ref) {
    if (ref == NULL) {
        return flick_val_unit();
    }
    return flick_val_retain(ref->value);
}

void flick_ref_set(flick_ref_t *ref, flick_val_t next_value) {
    if (ref == NULL) {
        flick_val_release(next_value);
        return;
    }
    flick_val_t old = ref->value;
    ref->value = next_value;
    flick_val_release(old);
}

static bool reaches_target(const flick_header_t *root, const flick_header_t *target, uint32_t depth) {
    if (root == NULL || depth > 256u) {
        return false;
    }
    if (root == target) {
        return true;
    }
    if (root->tag == FLICK_TAG_REF) {
        const flick_ref_t *ref = (const flick_ref_t *)root;
        if (ref->value.kind == FLICK_VAL_OBJ) {
            return reaches_target(ref->value.as.obj, target, depth + 1u);
        }
        return false;
    }
    if (root->tag == FLICK_TAG_ADT) {
        const flick_adt_t *adt = (const flick_adt_t *)root;
        for (uint32_t i = 0u; i < adt->field_count; ++i) {
            if (adt->fields[i].kind == FLICK_VAL_OBJ
                && reaches_target(adt->fields[i].as.obj, target, depth + 1u))
            {
                return true;
            }
        }
        return false;
    }
    if (root->tag == FLICK_TAG_CLOSURE) {
        const flick_closure_t *cl = (const flick_closure_t *)root;
        for (uint32_t i = 0u; i < cl->env_len; ++i) {
            if (cl->env[i].kind == FLICK_VAL_OBJ
                && reaches_target(cl->env[i].as.obj, target, depth + 1u))
            {
                return true;
            }
        }
    }
    return false;
}

flick_error_t flick_ref_set_acyclic(flick_ref_t *ref, flick_val_t next_value) {
    if (ref == NULL) {
        flick_val_release(next_value);
        return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null ref");
    }
    if (next_value.kind == FLICK_VAL_OBJ
        && reaches_target(next_value.as.obj, &ref->header, 0u))
    {
        g_stats.ref_cycles_detected += 1u;
        flick_val_release(next_value);
        return flick_error_make(
            FLICK_ERR_CYCLE_POLICY,
            1,
            "M3 cycle policy: Ref write would form a reference cycle"
        );
    }
    flick_ref_set(ref, next_value);
    return flick_error_ok();
}

void flick_ref_clear(flick_ref_t *ref) {
    flick_ref_set(ref, flick_val_unit());
}

static void drop_foreign(flick_header_t *hdr) {
    flick_foreign_box_t *box = (flick_foreign_box_t *)hdr;
    void *payload = box->payload;
    void (*finalizer)(void *) = box->finalizer;
    box->payload = NULL;
    box->finalizer = NULL;
    if (finalizer != NULL) {
        finalizer(payload);
    }
}

flick_foreign_box_t *flick_foreign_new(void *payload, void (*finalizer)(void *payload)) {
    flick_foreign_box_t *box = (flick_foreign_box_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_foreign_box_t),
        FLICK_TAG_FOREIGN,
        drop_foreign
    );
    if (box == NULL) {
        if (finalizer != NULL) {
            finalizer(payload);
        }
        return NULL;
    }
    box->payload = payload;
    box->finalizer = finalizer;
    return box;
}

void *flick_foreign_payload(const flick_foreign_box_t *box) {
    return box != NULL ? box->payload : NULL;
}
