/*
 * What `Arena`, `BufferPool` and `Static.area` need from their host: a scope to
 * register with, a lock, and memory. A POSIX host gives them its own. A
 * freestanding wasm32 module has one thread, so there a lock does nothing, and
 * it counts the bytes of the reserved blocks and of the records about them.
 */
#ifndef FLICK_STORAGE_H
#define FLICK_STORAGE_H

#include "flick_native_effect.h"
#include "flick_native_ext.h"
#include "flick_native_par.h"

#ifdef __wasm__
/* The code of `Arena.linear_memory`, where every block of such a module lies. */
enum { FLICK_LINEAR_LOCATION = 1 };
typedef struct flick_storage_bytes { uint32_t now, most; } flick_storage_bytes_t;
extern flick_storage_bytes_t g_flick_storage_payload, g_flick_storage_records;

static inline void flick_storage_take(flick_storage_bytes_t *count, size_t bytes) {
    count->now += (uint32_t)bytes;
    if (count->now > count->most) count->most = count->now;
}
#define FLICK_PAYLOAD_TAKEN(n) flick_storage_take(&g_flick_storage_payload, (size_t)(n))
#define FLICK_PAYLOAD_GIVEN(n) (g_flick_storage_payload.now -= (uint32_t)(n))
#define FLICK_RECORD_TAKEN(n) flick_storage_take(&g_flick_storage_records, (size_t)(n))
#define FLICK_RECORD_GIVEN(n) (g_flick_storage_records.now -= (uint32_t)(n))

typedef uint8_t pthread_mutex_t;
#define pthread_mutex_init(mu, attr) (*(mu) = 0u)
#define pthread_mutex_destroy(mu) ((void)(mu))
#define pthread_mutex_lock(mu) ((void)(mu))
#define pthread_mutex_unlock(mu) ((void)(mu))
#define flick_rc_enable_mt() ((void)0)
#define calloc flick_wasm_try_calloc
#define free flick_wasm_free
#define abort __builtin_trap

static inline void *memcpy(void *dst, const void *src, size_t n) {
    for (size_t i = 0u; i < n; ++i) ((uint8_t *)dst)[i] = ((const uint8_t *)src)[i];
    return dst;
}
static inline void *memset(void *dst, int value, size_t n) {
    for (size_t i = 0u; i < n; ++i) ((uint8_t *)dst)[i] = (uint8_t)value;
    return dst;
}
/* A defect stops the instance: nothing here can catch it or read its message. */
#define flick_defect_ascii(message) __builtin_trap()
#else
enum { FLICK_LINEAR_LOCATION = -1 };
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#define FLICK_PAYLOAD_TAKEN(n) ((void)(n))
#define FLICK_PAYLOAD_GIVEN(n) ((void)(n))
#define FLICK_RECORD_TAKEN(n) ((void)(n))
#define FLICK_RECORD_GIVEN(n) ((void)(n))
#endif

typedef struct arena_slot { uint64_t bits; uint32_t is_ptr; } arena_slot_t;

typedef struct flick_par_arena {
    flick_header_t header;
    pthread_mutex_t mu;
    arena_slot_t *slots;
    uint32_t len, cap;
    int32_t closed;
    uint8_t *block;
    int64_t budget;
    int64_t offset;
    int64_t requests;
} flick_par_arena_t;

/* An arena with a block of `bytes`, none when that is 0, which closes with its
   scope unless `detached`. NULL without memory for it: then nothing stays. */
flick_par_arena_t *flick_par_arena_open(void *scope_ptr, bool detached, int32_t bytes);

/* What a scope closes with after every finalizer of the user, so they still see
   the storage: a record, NULL without memory, and then its registration. */
void *flick_par_scope_fin(flick_par_close_fn fn, void *closure_ptr);
void flick_par_scope_add_post_close(void *scope_ptr, void *fin);

/* The leases of `pool` that one scope returns. `flick_par_scope_reclaim` finds
   the one a scope closes with, or NULL. */
typedef struct flick_par_reclaim { flick_header_t header; void *pool; } flick_par_reclaim_t;
flick_par_reclaim_t *flick_par_scope_reclaim(void *scope_ptr, flick_par_close_fn fn, const void *pool);

#endif
