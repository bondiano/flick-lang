/*
 * Freestanding C99 bounded slab bump-pointer arena (#2564).
 *
 * - Geometric slab growth from initial_slab_bytes (default 8 KiB) up to
 *   max_retained_bytes (default 256 KiB).
 * - Oversized spike slabs (> max_retained_bytes) are freed immediately on
 *   flick_bump_arena_reset() so sustained workloads recover after spikes.
 * - Every typed object receives FLICK_FLAG_ARENA in flick_header_t so RC
 *   retain/release/uniqueness skip refcount traffic in O(1).
 * - Mixed objects holding ordinary RC children register a drop callback on a
 *   chunked LIFO stack that runs deterministically on reset and destroy.
 * - Compiles cleanly on native Linux/macOS and freestanding wasm32 with zero
 *   libc/WASI imports.
 */
#include "flick_native.h"

#ifdef __wasm__
static void *ba_alloc_mem(size_t bytes) {
    return flick_wasm_calloc(1u, bytes);
}

static void ba_free_mem(void *ptr) {
    flick_wasm_free(ptr);
}

static void ba_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = s[i];
    }
}

static void ba_memzero(void *dst, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = 0u;
    }
}
#else
#include <stdlib.h>
#include <string.h>

static void *ba_alloc_mem(size_t bytes) {
    return malloc(bytes);
}

static void ba_free_mem(void *ptr) {
    free(ptr);
}

static void ba_memcpy(void *dst, const void *src, size_t n) {
    if (n > 0u) {
        memcpy(dst, src, n);
    }
}

static void ba_memzero(void *dst, size_t n) {
    if (n > 0u) {
        memset(dst, 0, n);
    }
}
#endif

#define FLICK_FIN_CHUNK_CAP 64u
#define FLICK_BUMP_ALIGN 16u

typedef struct bump_slab {
    struct bump_slab *next;
    size_t cap;
    size_t used;
    bool is_spike;
} bump_slab_t;

typedef struct fin_entry {
    flick_header_t *obj;
    flick_drop_fn drop;
} fin_entry_t;

typedef struct fin_chunk {
    struct fin_chunk *prev;
    uint32_t len;
    fin_entry_t entries[FLICK_FIN_CHUNK_CAP];
} fin_chunk_t;

struct flick_bump_arena {
    bump_slab_t *slabs;
    bump_slab_t *current;
    fin_chunk_t *fin_tail;
    struct flick_bump_arena *next_idle;
    uint32_t initial_slab_bytes;
    uint32_t max_retained_bytes;
    uint32_t generation;
    uint64_t live_bytes;
    uint64_t used_bytes;
};

static flick_arena_stats_t g_arena_stats = {0};
#if !defined(__wasm__) && (defined(__GNUC__) || defined(__clang__))
#define FLICK_ARENA_IDLE_CAP 4u
static __thread flick_bump_arena_t *g_idle_arenas = NULL;
static __thread uint32_t g_idle_arena_count = 0u;
#endif

static size_t align_up(size_t value, size_t align) {
    if (align < 1u) {
        align = 1u;
    }
    return (value + (align - 1u)) & ~(align - 1u);
}

static size_t slab_header_bytes(void) {
    return align_up(sizeof(bump_slab_t), FLICK_BUMP_ALIGN);
}

static uint8_t *slab_payload(bump_slab_t *slab) {
    return ((uint8_t *)slab) + slab_header_bytes();
}

static bump_slab_t *slab_alloc(size_t cap, bool is_spike) {
    size_t hdr = slab_header_bytes();
    size_t aligned_cap = align_up(cap, FLICK_BUMP_ALIGN);
    bump_slab_t *slab = (bump_slab_t *)ba_alloc_mem(hdr + aligned_cap);
    if (slab == NULL) {
        return NULL;
    }
    slab->next = NULL;
    slab->cap = aligned_cap;
    slab->used = 0u;
    slab->is_spike = is_spike;
    return slab;
}

static void record_live_add(flick_bump_arena_t *arena, size_t bytes) {
    arena->live_bytes += (uint64_t)bytes;
    g_arena_stats.live_arena_bytes += (uint64_t)bytes;
    if (g_arena_stats.live_arena_bytes > g_arena_stats.peak_arena_bytes) {
        g_arena_stats.peak_arena_bytes = g_arena_stats.live_arena_bytes;
    }
}

static void record_live_sub(flick_bump_arena_t *arena, size_t bytes) {
    if (arena->live_bytes >= (uint64_t)bytes) {
        arena->live_bytes -= (uint64_t)bytes;
    } else {
        arena->live_bytes = 0u;
    }
    if (g_arena_stats.live_arena_bytes >= (uint64_t)bytes) {
        g_arena_stats.live_arena_bytes -= (uint64_t)bytes;
    } else {
        g_arena_stats.live_arena_bytes = 0u;
    }
}

flick_arena_stats_t flick_arena_stats(void) {
    flick_arena_stats_t snap = g_arena_stats;
    snap.rc_ops_skipped += flick_rc_arena_skips();
    return snap;
}

void flick_arena_stats_reset(void) {
    uint64_t live = g_arena_stats.live_arena_bytes;
    ba_memzero(&g_arena_stats, sizeof(g_arena_stats));
    g_arena_stats.live_arena_bytes = live;
    g_arena_stats.peak_arena_bytes = live;
    flick_rc_arena_skips_reset();
}

flick_bump_arena_t *flick_bump_arena_create(uint32_t initial_slab_bytes, uint32_t max_retained_bytes) {
    if (initial_slab_bytes == 0u) initial_slab_bytes = FLICK_BUMP_ARENA_INIT_SLAB_BYTES;
    if (max_retained_bytes == 0u) max_retained_bytes = FLICK_BUMP_ARENA_MAX_RETAINED_BYTES;
    if (max_retained_bytes < initial_slab_bytes) max_retained_bytes = initial_slab_bytes;
#if !defined(__wasm__) && (defined(__GNUC__) || defined(__clang__))
    if (g_idle_arenas != NULL) {
        size_t want_cap = align_up((size_t)initial_slab_bytes, FLICK_BUMP_ALIGN);
        flick_bump_arena_t **pp = &g_idle_arenas;
        while (*pp != NULL) {
            flick_bump_arena_t *cand = *pp;
            if (cand->slabs != NULL && cand->slabs->cap == want_cap) {
                *pp = cand->next_idle;
                g_idle_arena_count -= 1u;
                cand->next_idle = NULL;
                cand->initial_slab_bytes = initial_slab_bytes;
                cand->max_retained_bytes = max_retained_bytes;
                cand->generation = 1u;
                cand->current = cand->slabs;
                cand->slabs->used = 0u;
                cand->live_bytes = 0u;
                cand->used_bytes = 0u;
                record_live_add(cand, cand->slabs->cap);
                g_arena_stats.arenas_created += 1u;
                return cand;
            }
            pp = &cand->next_idle;
        }
    }
#endif
    flick_bump_arena_t *arena = (flick_bump_arena_t *)ba_alloc_mem(sizeof(flick_bump_arena_t));
    if (arena == NULL) return NULL;
    ba_memzero(arena, sizeof(flick_bump_arena_t));
    arena->initial_slab_bytes = initial_slab_bytes;
    arena->max_retained_bytes = max_retained_bytes;
    arena->generation = 1u;

    bump_slab_t *first = slab_alloc((size_t)initial_slab_bytes, false);
    if (first == NULL) {
        ba_free_mem(arena);
        return NULL;
    }
    arena->slabs = first;
    arena->current = first;
    record_live_add(arena, first->cap);
    g_arena_stats.arenas_created += 1u;
    return arena;
}

static bump_slab_t *find_or_grow_slab(flick_bump_arena_t *arena, size_t need) {
    bump_slab_t *cur = arena->current;
    if (cur != NULL) {
        /* Try any already-retained subsequent slab before calling OS malloc. */
        for (bump_slab_t *s = cur->next; s != NULL; s = s->next) {
            if (s->used + need <= s->cap) {
                arena->current = s;
                return s;
            }
        }
    }
    size_t max_ret = (size_t)arena->max_retained_bytes;
    bool is_spike = need > max_ret;
    size_t next_cap = need;
    if (!is_spike) {
        size_t base_cap = cur != NULL ? cur->cap : (size_t)arena->initial_slab_bytes;
        size_t doubled = base_cap <= (max_ret / 2u) ? (base_cap * 2u) : max_ret;
        if (doubled > next_cap) next_cap = doubled;
        if (next_cap > max_ret) next_cap = max_ret;
    }
    bump_slab_t *fresh = slab_alloc(next_cap, is_spike);
    if (fresh == NULL) return NULL;
    if (arena->slabs == NULL) {
        arena->slabs = fresh;
    } else {
        bump_slab_t *tail = arena->current != NULL ? arena->current : arena->slabs;
        while (tail->next != NULL) tail = tail->next;
        tail->next = fresh;
    }
    if (!is_spike) arena->current = fresh;
    record_live_add(arena, fresh->cap);
    return fresh;
}

void *flick_bump_arena_alloc_raw(flick_bump_arena_t *arena, size_t size, size_t align) {
    if (arena == NULL) return NULL;
    if (size == 0u) size = 1u;
    if (align < FLICK_BUMP_ALIGN) align = FLICK_BUMP_ALIGN;
    bump_slab_t *slab = arena->current;
    if (slab != NULL) {
        size_t start = align_up(slab->used, align);
        if (start <= slab->cap && size <= slab->cap - start) {
            void *ptr = slab_payload(slab) + start;
            slab->used = align_up(start + size, FLICK_BUMP_ALIGN);
            arena->used_bytes += (uint64_t)size;
            return ptr;
        }
    }
    bump_slab_t *next = find_or_grow_slab(arena, align_up(size, align));
    if (next == NULL) return NULL;
    size_t start = align_up(next->used, align);
    void *ptr = slab_payload(next) + start;
    next->used = align_up(start + size, FLICK_BUMP_ALIGN);
    arena->used_bytes += (uint64_t)size;
    return ptr;
}

void flick_bump_arena_register_finalizer(flick_bump_arena_t *arena, flick_header_t *obj, flick_drop_fn drop) {
    if (arena == NULL || obj == NULL || drop == NULL) return;
    fin_chunk_t *tail = arena->fin_tail;
    if (tail == NULL || tail->len >= FLICK_FIN_CHUNK_CAP) {
        fin_chunk_t *fresh = (fin_chunk_t *)ba_alloc_mem(sizeof(fin_chunk_t));
        if (fresh == NULL) return;
        fresh->prev = tail;
        fresh->len = 0u;
        arena->fin_tail = fresh;
        tail = fresh;
    }
    tail->entries[tail->len].obj = obj;
    tail->entries[tail->len].drop = drop;
    tail->len += 1u;
    g_arena_stats.finalizers_registered += 1u;
}

flick_header_t *flick_bump_arena_alloc(flick_bump_arena_t *arena, uint32_t total_size, uint16_t tag, flick_drop_fn drop) {
    if (total_size < (uint32_t)sizeof(flick_header_t)) total_size = (uint32_t)sizeof(flick_header_t);
    if (arena == NULL) return flick_rc_alloc(total_size, tag, drop);
    flick_header_t *hdr = (flick_header_t *)flick_bump_arena_alloc_raw(arena, (size_t)total_size, FLICK_BUMP_ALIGN);
    if (hdr == NULL) return NULL;
    hdr->rc = 1u;
    hdr->tag = tag;
    hdr->flags = FLICK_FLAG_ARENA;
    hdr->size = total_size;
    hdr->arena_gen = arena->generation;
    hdr->drop = drop;
    g_arena_stats.arena_allocs += 1u;
    g_arena_stats.arena_bytes += (uint64_t)total_size;
    if (drop != NULL) flick_bump_arena_register_finalizer(arena, hdr, drop);
    return hdr;
}

static void run_finalizers_lifo(flick_bump_arena_t *arena, bool keep_one_chunk) {
    fin_chunk_t *chunk = arena->fin_tail;
    arena->fin_tail = NULL;
    fin_chunk_t *reusable = NULL;
    while (chunk != NULL) {
        fin_chunk_t *prev = chunk->prev;
        for (uint32_t i = chunk->len; i > 0u; --i) {
            fin_entry_t entry = chunk->entries[i - 1u];
            if (entry.obj != NULL && entry.drop != NULL) {
                entry.drop(entry.obj);
                g_arena_stats.finalizers_run += 1u;
            }
        }
        if (keep_one_chunk && reusable == NULL) {
            chunk->prev = NULL;
            chunk->len = 0u;
            reusable = chunk;
        } else {
            ba_free_mem(chunk);
        }
        chunk = prev;
    }
    if (arena->fin_tail != NULL) run_finalizers_lifo(arena, false);
    if (keep_one_chunk && reusable != NULL) arena->fin_tail = reusable;
}

void flick_bump_arena_reset(flick_bump_arena_t *arena) {
    if (arena == NULL) return;
    run_finalizers_lifo(arena, true);
    arena->generation += 1u;
    if (arena->generation == 0u) arena->generation = 1u;
    size_t max_ret = (size_t)arena->max_retained_bytes, kept_bytes = 0u;
    bump_slab_t *kept_head = NULL, *kept_tail = NULL, *cur = arena->slabs;
    while (cur != NULL) {
        bump_slab_t *next = cur->next;
        cur->next = NULL;
        bool can_keep = !cur->is_spike && (kept_head == NULL || kept_bytes + cur->cap <= max_ret);
        if (can_keep) {
            cur->used = 0u;
            kept_bytes += cur->cap;
            if (kept_tail == NULL) { kept_head = cur; kept_tail = cur; }
            else { kept_tail->next = cur; kept_tail = cur; }
        } else {
            record_live_sub(arena, cur->cap);
            g_arena_stats.spike_slabs_freed += 1u;
            ba_free_mem(cur);
        }
        cur = next;
    }
    arena->slabs = kept_head;
    arena->current = kept_head;
    arena->used_bytes = 0u;
    g_arena_stats.arena_resets += 1u;
}

void flick_bump_arena_destroy(flick_bump_arena_t *arena) {
    if (arena == NULL) return;
    run_finalizers_lifo(arena, false);
    bump_slab_t *keep = NULL;
#if !defined(__wasm__) && (defined(__GNUC__) || defined(__clang__))
    if (g_idle_arena_count < FLICK_ARENA_IDLE_CAP
        && arena->slabs != NULL && !arena->slabs->is_spike
        && arena->slabs->cap <= FLICK_BUMP_ARENA_MAX_RETAINED_BYTES) {
        keep = arena->slabs;
    }
#endif
    bump_slab_t *cur = arena->slabs;
    while (cur != NULL) {
        bump_slab_t *next = cur->next;
        record_live_sub(arena, cur->cap);
        if (cur != keep) ba_free_mem(cur);
        cur = next;
    }
    g_arena_stats.arenas_destroyed += 1u;
#if !defined(__wasm__) && (defined(__GNUC__) || defined(__clang__))
    if (keep != NULL) {
        keep->next = NULL;
        keep->used = 0u;
        arena->slabs = keep;
        arena->current = keep;
        arena->used_bytes = 0u;
        arena->next_idle = g_idle_arenas;
        g_idle_arenas = arena;
        g_idle_arena_count += 1u;
        return;
    }
#endif
    arena->slabs = NULL;
    arena->current = NULL;
    arena->used_bytes = 0u;
    ba_free_mem(arena);
}

uint64_t flick_bump_arena_live_bytes(const flick_bump_arena_t *arena) {
    return arena != NULL ? arena->live_bytes : 0u;
}

uint64_t flick_bump_arena_used_bytes(const flick_bump_arena_t *arena) {
    return arena != NULL ? arena->used_bytes : 0u;
}

uint32_t flick_bump_arena_generation(const flick_bump_arena_t *arena) {
    return arena != NULL ? arena->generation : 0u;
}

/* --------------------------------------------------------------------------
 * Arena-backed UTF-16 strings, Bytes, contiguous Arrays, and RC promotion
 * -------------------------------------------------------------------------- */

static uint32_t ba_utf16_total_size(uint32_t len) {
    return (uint32_t)(sizeof(flick_utf16_t) + (size_t)len * sizeof(uint16_t));
}

flick_utf16_t *flick_bump_arena_utf16_from_units(flick_bump_arena_t *arena, const uint16_t *units, uint32_t len) {
    flick_utf16_t *str = (flick_utf16_t *)flick_bump_arena_alloc(arena, ba_utf16_total_size(len), FLICK_TAG_UTF16, NULL);
    if (str == NULL) return NULL;
    str->len = len;
    str->reserved = 0u;
    if (len > 0u && units != NULL) ba_memcpy(str->units, units, (size_t)len * sizeof(uint16_t));
    str->units[len] = 0u;
    return str;
}

flick_utf16_t *flick_bump_arena_utf16_from_ascii(flick_bump_arena_t *arena, const char *ascii, uint32_t len) {
    flick_utf16_t *str = (flick_utf16_t *)flick_bump_arena_alloc(arena, ba_utf16_total_size(len), FLICK_TAG_UTF16, NULL);
    if (str == NULL) return NULL;
    str->len = len;
    str->reserved = 0u;
    if (ascii != NULL) {
        for (uint32_t i = 0u; i < len; ++i) str->units[i] = (uint16_t)(uint8_t)ascii[i];
    }
    str->units[len] = 0u;
    return str;
}

flick_utf16_t *flick_bump_arena_utf16_concat(flick_bump_arena_t *arena, const flick_utf16_t *lhs, const flick_utf16_t *rhs) {
    uint32_t a_len = lhs != NULL ? lhs->len : 0u;
    uint32_t b_len = rhs != NULL ? rhs->len : 0u;
    uint32_t out_len = a_len + b_len;
    flick_utf16_t *out = (flick_utf16_t *)flick_bump_arena_alloc(arena, ba_utf16_total_size(out_len), FLICK_TAG_UTF16, NULL);
    if (out == NULL) return NULL;
    out->len = out_len;
    out->reserved = 0u;
    if (a_len > 0u) ba_memcpy(out->units, lhs->units, (size_t)a_len * sizeof(uint16_t));
    if (b_len > 0u) ba_memcpy(out->units + a_len, rhs->units, (size_t)b_len * sizeof(uint16_t));
    out->units[out_len] = 0u;
    return out;
}

flick_utf16_t *flick_bump_arena_utf16_slice_i32(flick_bump_arena_t *arena, const flick_utf16_t *str, int32_t start, int32_t end) {
    if (str == NULL) return flick_bump_arena_utf16_from_units(arena, NULL, 0u);
    int32_t len = (int32_t)str->len;
    if (start < 0) start = 0; else if (start > len) start = len;
    if (end < 0) end = 0; else if (end > len) end = len;
    if (end <= start) return flick_bump_arena_utf16_from_units(arena, NULL, 0u);
    return flick_bump_arena_utf16_from_units(arena, str->units + (uint32_t)start, (uint32_t)(end - start));
}

flick_utf16_t *flick_bump_arena_utf16_from_i64(flick_bump_arena_t *arena, int64_t value) {
    char buf[32], rev[24];
    uint32_t pos = 0u, rlen = 0u;
    bool neg = value < 0;
    uint64_t mag = neg ? ((uint64_t)(-(value + 1)) + 1u) : (uint64_t)value;
    do { rev[rlen++] = (char)('0' + (mag % 10u)); mag /= 10u; } while (mag != 0u);
    if (neg) buf[pos++] = '-';
    while (rlen > 0u) buf[pos++] = rev[--rlen];
    return flick_bump_arena_utf16_from_ascii(arena, buf, pos);
}

flick_bytes_t *flick_bump_arena_bytes_new(flick_bump_arena_t *arena, const uint8_t *src, uint32_t len) {
    uint32_t total = (uint32_t)(sizeof(flick_bytes_t) + (size_t)len);
    flick_bytes_t *b = (flick_bytes_t *)flick_bump_arena_alloc(arena, total, FLICK_TAG_BYTES, NULL);
    if (b == NULL) return NULL;
    b->len = len;
    b->reserved = 0u;
    if (len > 0u && src != NULL) ba_memcpy(b->data, src, (size_t)len);
    b->data[len] = 0u;
    return b;
}

static void drop_arena_array(flick_header_t *hdr) {
    flick_array_t *arr = (flick_array_t *)hdr;
    if (arr->owner != NULL) {
        flick_rc_release(&arr->owner->header);
        arr->owner = NULL; arr->data = NULL;
        return;
    }
    if (arr->elem_kind == (uint32_t)FLICK_ELEM_PTR && arr->data != NULL) {
        flick_header_t **slots = (flick_header_t **)arr->data;
        for (uint32_t i = 0u; i < arr->len; ++i) {
            flick_header_t *p = slots[i]; slots[i] = NULL;
            if (p != NULL) flick_rc_release(p);
        }
    }
}

flick_array_t *flick_bump_arena_array_new(
    flick_bump_arena_t *arena, uint32_t len, uint32_t cap,
    uint32_t elem_size, uint32_t elem_kind, uint16_t tag
) {
    if (cap < len) cap = len;
    if (elem_size == 0u) elem_size = 1u;
    size_t hdr_bytes = align_up(sizeof(flick_array_t), 8u);
    size_t payload_bytes = (size_t)cap * (size_t)elem_size;
    flick_drop_fn drop_fn = elem_kind == (uint32_t)FLICK_ELEM_PTR ? drop_arena_array : NULL;
    flick_array_t *arr = (flick_array_t *)flick_bump_arena_alloc(
        arena, (uint32_t)(hdr_bytes + payload_bytes), tag, drop_fn
    );
    if (arr == NULL) return NULL;
    arr->len = len; arr->elem_size = elem_size; arr->elem_kind = elem_kind;
    arr->cap = cap; arr->data = ((uint8_t *)arr) + hdr_bytes; arr->owner = NULL;
    if (elem_kind == (uint32_t)FLICK_ELEM_PTR && payload_bytes > 0u) ba_memzero(arr->data, payload_bytes);
    return arr;
}

flick_utf16_t *flick_utf16_promote_rc(const flick_utf16_t *str) {
    if (str == NULL) return NULL;
    if ((str->header.flags & FLICK_FLAG_ARENA) == 0u) return (flick_utf16_t *)flick_rc_retain((flick_header_t *)&str->header);
    uint32_t len = str->len;
    flick_utf16_t *copy = (flick_utf16_t *)flick_rc_alloc(ba_utf16_total_size(len), FLICK_TAG_UTF16, NULL);
    if (copy == NULL) return NULL;
    copy->len = len; copy->reserved = 0u;
    if (len > 0u) ba_memcpy(copy->units, str->units, (size_t)len * sizeof(uint16_t));
    copy->units[len] = 0u;
    return copy;
}

flick_bytes_t *flick_bytes_promote_rc(const flick_bytes_t *b) {
    if (b == NULL) return NULL;
    if ((b->header.flags & FLICK_FLAG_ARENA) == 0u) return (flick_bytes_t *)flick_rc_retain((flick_header_t *)&b->header);
    uint32_t len = b->len;
    flick_bytes_t *copy = (flick_bytes_t *)flick_rc_alloc((uint32_t)(sizeof(flick_bytes_t) + (size_t)len), FLICK_TAG_BYTES, NULL);
    if (copy == NULL) return NULL;
    copy->len = len; copy->reserved = 0u;
    if (len > 0u) ba_memcpy(copy->data, b->data, (size_t)len);
    copy->data[len] = 0u;
    return copy;
}
