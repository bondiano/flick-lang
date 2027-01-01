/*
 * The slots of an `Arena`: strong values released together when its scope closes.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_storage.h"

static void rel_if_ptr(uint64_t bits, uint32_t flags) {
    if ((flags & FLICK_ERR_PTR_BIT) != 0u && bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)bits);
    }
}

static void ret_if_ptr(uint64_t bits, uint32_t flags) {
    if ((flags & FLICK_ERR_PTR_BIT) != 0u && bits != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    }
}

typedef struct flick_par_arena_val {
    flick_header_t header;
    flick_par_arena_t *arena;
    uint32_t index;
} flick_par_arena_val_t;

static void arena_release_slots(flick_par_arena_t *a) {
    for (uint32_t i = 0u; i < a->len; ++i) rel_if_ptr(a->slots[i].bits, a->slots[i].is_ptr);
    if (a->slots != NULL) FLICK_RECORD_GIVEN(a->cap * sizeof(arena_slot_t));
    free(a->slots);
    a->slots = NULL; a->len = 0u; a->cap = 0u;
    if (a->block != NULL) FLICK_PAYLOAD_GIVEN(a->budget);
    free(a->block);
    a->block = NULL;
}

static void drop_par_arena(flick_header_t *hdr) {
    flick_par_arena_t *a = (flick_par_arena_t *)hdr;
    arena_release_slots(a);
    FLICK_RECORD_GIVEN(sizeof(flick_par_arena_t));
    pthread_mutex_destroy(&a->mu);
}

static void arena_scope_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    flick_par_arena_t *a = (flick_par_arena_t *)cl_ptr;
    if (a == NULL) return;
    pthread_mutex_lock(&a->mu);
    a->closed = 1;
    arena_release_slots(a);
    pthread_mutex_unlock(&a->mu);
}

static void drop_arena_val(flick_header_t *hdr) {
    flick_par_arena_val_t *v = (flick_par_arena_val_t *)hdr;
    if (v->arena != NULL) { flick_rc_release(&v->arena->header); v->arena = NULL; }
    FLICK_RECORD_GIVEN(sizeof(flick_par_arena_val_t));
}

flick_par_arena_t *flick_par_arena_open(void *scope_ptr, bool detached, int32_t bytes) {
    flick_rc_enable_mt();
    flick_par_arena_t *a = (flick_par_arena_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_arena_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_arena);
    if (a == NULL) return NULL;
    FLICK_RECORD_TAKEN(sizeof(flick_par_arena_t));
    pthread_mutex_init(&a->mu, NULL);
    a->slots = NULL; a->len = 0u; a->cap = 0u; a->closed = 0;
    a->block = NULL; a->budget = (int64_t)bytes; a->offset = 0; a->requests = 0;

    /* The block comes last: it is what most likely does not fit. */
    void *fin = detached ? NULL : flick_par_scope_fin(arena_scope_close, a);
    if ((detached || fin != NULL) && bytes > 0) {
        a->block = (uint8_t *)calloc(1u, (size_t)bytes);
        if (a->block != NULL) FLICK_PAYLOAD_TAKEN(bytes);
    }
    if ((!detached && fin == NULL) || (bytes > 0 && a->block == NULL)) {
        free(fin);
        flick_rc_release(&a->header);
        return NULL;
    }
    if (!detached) {
        (void)flick_rc_retain(&a->header);
        flick_par_scope_add_post_close(scope_ptr, fin);
    }
    return a;
}

void *flick_par_arena_make(void *scope_ptr) {
    flick_par_arena_t *a = flick_par_arena_open(scope_ptr, false, 0);
    if (a == NULL) abort();
    return a;
}

void *flick_par_arena_alloc(void *arena_ptr, uint64_t val_bits, uint32_t val_is_ptr) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0) {
        pthread_mutex_unlock(&a->mu);
        rel_if_ptr(val_bits, val_is_ptr);
        flick_rc_release(&a->header);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    if (a->len == a->cap) {
        uint32_t ncap = a->cap == 0u ? 8u : a->cap * 2u;
        arena_slot_t *ns = (arena_slot_t *)calloc((size_t)ncap, sizeof(arena_slot_t));
        if (ns == NULL) abort();
        if (a->len > 0u) memcpy(ns, a->slots, (size_t)a->len * sizeof(arena_slot_t));
        FLICK_RECORD_TAKEN(ncap * sizeof(arena_slot_t));
        FLICK_RECORD_GIVEN(a->cap * sizeof(arena_slot_t));
        free(a->slots);
        a->slots = ns; a->cap = ncap;
    }
    uint32_t idx = a->len++;
    a->slots[idx].bits = val_bits;
    a->slots[idx].is_ptr = val_is_ptr;
    pthread_mutex_unlock(&a->mu);

    flick_par_arena_val_t *vh = (flick_par_arena_val_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_arena_val_t), (uint16_t)FLICK_TAG_FOREIGN, drop_arena_val);
    if (vh == NULL) abort();
    FLICK_RECORD_TAKEN(sizeof(flick_par_arena_val_t));
    vh->arena = a;
    vh->index = idx;
    return vh;
}

uint64_t flick_par_arena_get(void *val_handle) {
    flick_par_arena_val_t *vh = (flick_par_arena_val_t *)val_handle;
    flick_par_arena_t *a = vh->arena;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || vh->index >= a->len) {
        pthread_mutex_unlock(&a->mu);
        flick_rc_release(&vh->header);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    uint64_t bits = a->slots[vh->index].bits;
    ret_if_ptr(bits, a->slots[vh->index].is_ptr);
    pthread_mutex_unlock(&a->mu);
    flick_rc_release(&vh->header);
    return bits;
}
