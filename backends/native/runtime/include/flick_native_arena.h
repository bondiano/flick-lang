/*
 * Bounded slab bump-pointer arena for inferred short-lived allocations (#2564).
 *
 * Freestanding C99 (zero libc/WASI imports under __wasm__). Objects allocated
 * from a bump arena carry FLICK_FLAG_ARENA in flick_header_t so RC retain/
 * release/uniqueness checks skip all refcount traffic in O(1). Objects holding
 * ordinary RC-managed children register their drop callback on the arena's
 * LIFO finalizer list so reset/destroy never leaks RC children or external
 * resources, and oversized spike slabs above max_retained_bytes are returned
 * to the OS immediately on reset.
 */
#ifndef FLICK_NATIVE_ARENA_H
#define FLICK_NATIVE_ARENA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define FLICK_BUMP_ARENA_INIT_SLAB_BYTES 8192u
#define FLICK_BUMP_ARENA_MAX_RETAINED_BYTES 262144u

typedef struct flick_bump_arena flick_bump_arena_t;

typedef struct flick_arena_stats {
    uint64_t arenas_created;
    uint64_t arenas_destroyed;
    uint64_t arena_resets;
    uint64_t arena_allocs;
    uint64_t arena_bytes;
    uint64_t rc_ops_skipped;
    uint64_t finalizers_registered;
    uint64_t finalizers_run;
    uint64_t spike_slabs_freed;
    uint64_t live_arena_bytes;
    uint64_t peak_arena_bytes;
} flick_arena_stats_t;

/* Implemented in rc.c so rc.c has zero link dependency on bump_arena.c. */
uint64_t flick_rc_arena_skips(void);
void flick_rc_arena_skips_reset(void);
void flick_rc_record_arena_skip(uint64_t count);

flick_arena_stats_t flick_arena_stats(void);
void flick_arena_stats_reset(void);

flick_bump_arena_t *flick_bump_arena_create(
    uint32_t initial_slab_bytes,
    uint32_t max_retained_bytes
);
void *flick_bump_arena_alloc_raw(
    flick_bump_arena_t *arena,
    size_t size,
    size_t align
);
flick_header_t *flick_bump_arena_alloc(
    flick_bump_arena_t *arena,
    uint32_t total_size,
    uint16_t tag,
    flick_drop_fn drop
);
void flick_bump_arena_register_finalizer(
    flick_bump_arena_t *arena,
    flick_header_t *obj,
    flick_drop_fn drop
);
void flick_bump_arena_reset(flick_bump_arena_t *arena);
void flick_bump_arena_destroy(flick_bump_arena_t *arena);

uint64_t flick_bump_arena_live_bytes(const flick_bump_arena_t *arena);
uint64_t flick_bump_arena_used_bytes(const flick_bump_arena_t *arena);
uint32_t flick_bump_arena_generation(const flick_bump_arena_t *arena);

/* Arena-backed UTF-16 string, Bytes, and contiguous Array helpers. */
flick_utf16_t *flick_bump_arena_utf16_from_units(
    flick_bump_arena_t *arena,
    const uint16_t *units,
    uint32_t len
);
flick_utf16_t *flick_bump_arena_utf16_from_ascii(
    flick_bump_arena_t *arena,
    const char *ascii,
    uint32_t len
);
flick_utf16_t *flick_bump_arena_utf16_concat(
    flick_bump_arena_t *arena,
    const flick_utf16_t *lhs,
    const flick_utf16_t *rhs
);
flick_utf16_t *flick_bump_arena_utf16_slice_i32(
    flick_bump_arena_t *arena,
    const flick_utf16_t *str,
    int32_t start,
    int32_t end
);
flick_utf16_t *flick_bump_arena_utf16_from_i64(
    flick_bump_arena_t *arena,
    int64_t value
);
flick_bytes_t *flick_bump_arena_bytes_new(
    flick_bump_arena_t *arena,
    const uint8_t *src,
    uint32_t len
);
flick_array_t *flick_bump_arena_array_new(
    flick_bump_arena_t *arena,
    uint32_t len,
    uint32_t cap,
    uint32_t elem_size,
    uint32_t elem_kind,
    uint16_t tag
);

/* Explicit promotion from arena-backed storage to independent Perceus RC. */
flick_utf16_t *flick_utf16_promote_rc(const flick_utf16_t *str);
flick_bytes_t *flick_bytes_promote_rc(const flick_bytes_t *b);

#endif /* FLICK_NATIVE_ARENA_H */
