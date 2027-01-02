/*
 * Freestanding WebAssembly Canonical ABI scratch arena, UTF-16 string & nested
 * list lift/lower with failure rollback, Perceus heap counters, opaque resource
 * handles, and opt-in async callback/cancellation tickets (#2537).
 */
#include "flick_wasm_cabi.h"
#include "flick_native_ext.h"

#ifndef __wasm__
#include <stdlib.h>
#endif

#define FLICK_CABI_SLAB_BYTES 65536u
#define FLICK_CABI_MAX_SLABS 16u
#define FLICK_CABI_MAX_HANDLES 64u
#define FLICK_CABI_MAX_LOG 64u

typedef struct cabi_slab {
    uint8_t *base;
    uint32_t cap;
} cabi_slab_t;

static cabi_slab_t g_slabs[FLICK_CABI_MAX_SLABS];
static uint32_t g_slab_count = 0u;
static uint32_t g_cabi_mark = 0u;
static uint8_t *g_last_ptr = NULL;
static uint32_t g_last_mark_before = 0u;
static uint32_t g_last_size = 0u;

static void cabi_copy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = s[i];
    }
}

static uint32_t total_cabi_capacity(void) {
    uint32_t total = 0u;
    for (uint32_t i = 0u; i < g_slab_count; ++i) {
        total += g_slabs[i].cap;
    }
    return total;
}

static uint8_t *cabi_page(uint32_t bytes) {
#ifdef __wasm__
    return (uint8_t *)flick_wasm_page_alloc((size_t)bytes);
#else
    return (uint8_t *)calloc(1u, (size_t)bytes);
#endif
}

/* A slab is as large as all before it, so that the table has room for more than
 * a memory holds. With less memory left it is a half of that, and so on. */
static bool ensure_cabi_slab(uint32_t min_bytes) {
    if (g_slab_count >= FLICK_CABI_MAX_SLABS) {
        return false;
    }
    uint32_t sz = total_cabi_capacity();
    if (sz < FLICK_CABI_SLAB_BYTES) {
        sz = FLICK_CABI_SLAB_BYTES;
    }
    if (sz < min_bytes) {
        sz = min_bytes;
    }
    uint8_t *mem = cabi_page(sz);
    while (mem == NULL && sz > min_bytes) {
        sz = sz / 2u > min_bytes ? sz / 2u : min_bytes;
        mem = cabi_page(sz);
    }
    if (mem == NULL) {
        return false;
    }
    g_slabs[g_slab_count].base = mem;
    g_slabs[g_slab_count].cap = sz;
    g_slab_count += 1u;
    return true;
}

static uint8_t *alloc_from_arena(uint32_t align, uint32_t size) {
    if (align == 0u || (align & (align - 1u)) != 0u) {
        return NULL;
    }
    if (size == 0u) {
        return (uint8_t *)(uintptr_t)align;
    }
    uint32_t prefix = 0u;
    for (uint32_t i = 0u; i < g_slab_count; ++i) {
        uint32_t slab_end = prefix + g_slabs[i].cap;
        if (g_cabi_mark <= slab_end) {
            uint32_t off = g_cabi_mark > prefix ? (g_cabi_mark - prefix) : 0u;
            uintptr_t raw = (uintptr_t)g_slabs[i].base + (uintptr_t)off;
            uintptr_t aligned = (raw + (uintptr_t)(align - 1u)) & ~(uintptr_t)(align - 1u);
            uint32_t pad = (uint32_t)(aligned - raw);
            if ((uint64_t)off + pad + size <= g_slabs[i].cap) {
                g_last_mark_before = g_cabi_mark;
                g_cabi_mark = prefix + off + pad + size;
                g_last_ptr = (uint8_t *)aligned;
                g_last_size = size;
                return g_last_ptr;
            }
            /* Does not fit in this slab: advance mark to next slab boundary. */
            g_cabi_mark = slab_end;
        }
        prefix = slab_end;
    }
    if (size > (uint32_t)INT32_MAX || !ensure_cabi_slab(size + align)) {
#ifdef __wasm__
        __builtin_trap(); /* address 0 is memory too: the caller would write there */
#endif
        return NULL;
    }
    return alloc_from_arena(align, size);
}

void *cabi_realloc(void *old_ptr, size_t old_size, size_t align, size_t new_size) {
    if (align == 0u || (align & (align - 1u)) != 0u) {
        return NULL;
    }
    if (new_size > (size_t)UINT32_MAX || old_size > (size_t)UINT32_MAX || align > (size_t)UINT32_MAX) {
        return NULL;
    }
    uint32_t a = (uint32_t)align;
    uint32_t ns = (uint32_t)new_size;
    uint32_t os = (uint32_t)old_size;

    if (old_ptr == NULL || os == 0u) {
        return alloc_from_arena(a, ns);
    }
    /* In-place tail shrink or grow (required by Wasmtime UTF-8 -> UTF-16 transcode). */
    if ((uint8_t *)old_ptr == g_last_ptr && os == g_last_size) {
        if (ns <= os) {
            g_cabi_mark -= (os - ns);
            g_last_size = ns;
            return old_ptr;
        }
        uint32_t extra = ns - os;
        uint32_t prefix = 0u;
        for (uint32_t i = 0u; i < g_slab_count; ++i) {
            uint32_t slab_end = prefix + g_slabs[i].cap;
            if (g_cabi_mark >= prefix && g_cabi_mark <= slab_end) {
                if (extra <= slab_end - g_cabi_mark) {
                    g_cabi_mark += extra;
                    g_last_size = ns;
                    return old_ptr;
                }
                break;
            }
            prefix = slab_end;
        }
    }
    if (ns <= os) {
        return old_ptr;
    }
    uint8_t *fresh = alloc_from_arena(a, ns);
    if (fresh == NULL) {
        return NULL;
    }
    cabi_copy(fresh, old_ptr, (size_t)os);
    return fresh;
}

uint32_t flick_arena_mark(void) {
    return g_cabi_mark;
}

void flick_arena_reset(uint32_t mark) {
    if (mark <= total_cabi_capacity() && mark <= g_cabi_mark) {
        g_cabi_mark = mark;
        if (g_last_mark_before >= mark) {
            g_last_ptr = NULL;
            g_last_size = 0u;
        }
    }
}

void *flick_retain(void *ptr) {
    return (void *)flick_rc_retain((flick_header_t *)ptr);
}

void flick_release(void *ptr) {
    flick_rc_release((flick_header_t *)ptr);
}

uint32_t flick_rc_unique(const void *ptr) {
    return (ptr != NULL && ((const flick_header_t *)ptr)->rc == 1u) ? 1u : 0u;
}

static uint32_t g_wasm_err_active = 0u;
static uint64_t g_wasm_err_bits = 0u;
static uint32_t g_wasm_err_is_ptr = 0u;

void flick_wasm_err_set(uint64_t err_bits, uint32_t err_is_ptr) {
    g_wasm_err_active = 1u;
    g_wasm_err_bits = err_bits;
    g_wasm_err_is_ptr = err_is_ptr;
}

uint32_t flick_wasm_err_pending(void) {
    return g_wasm_err_active;
}

uint32_t flick_wasm_err_take(uint64_t *bits_out, uint32_t *is_ptr_out) {
    if (g_wasm_err_active == 0u) {
        return 0u;
    }
    g_wasm_err_active = 0u;
    if (bits_out != NULL) {
        *bits_out = g_wasm_err_bits;
    }
    if (is_ptr_out != NULL) {
        *is_ptr_out = g_wasm_err_is_ptr;
    }
    return 1u;
}

uint32_t flick_heap_live_objects(void) {
    return (uint32_t)flick_alloc_stats().live_allocations;
}

uint32_t flick_heap_live_bytes(void) {
    return (uint32_t)flick_alloc_stats().live_bytes;
}

uint32_t flick_heap_peak_live_bytes(void) {
    return (uint32_t)flick_alloc_stats().peak_live_bytes;
}

uint32_t flick_heap_allocations(void) {
    return (uint32_t)flick_alloc_stats().allocations;
}

uint32_t flick_heap_reuses(void) {
    return (uint32_t)flick_alloc_stats().pool_reuses;
}

uint32_t flick_heap_in_place_reuses(void) {
    return (uint32_t)flick_alloc_stats().reuses;
}

bool flick_cabi_utf16_well_formed(const uint16_t *units, uint32_t len) {
    if (len > 0u && units == NULL) {
        return false;
    }
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t u = units[i];
        if (u >= 0xD800u && u <= 0xDBFFu) {
            if (i + 1u >= len) {
                return false;
            }
            uint16_t lo = units[i + 1u];
            if (lo < 0xDC00u || lo > 0xDFFFu) {
                return false;
            }
            i += 1u;
        } else if (u >= 0xDC00u && u <= 0xDFFFu) {
            return false;
        }
    }
    return true;
}

flick_utf16_t *flick_cabi_lift_utf16(const uint16_t *units, uint32_t len) {
    if (!flick_cabi_utf16_well_formed(units, len)) {
        return NULL;
    }
    return flick_utf16_from_units(units, len);
}

uint32_t flick_cabi_lower_utf16_borrowed(const flick_utf16_t *str, uint32_t *out_pair) {
    if (out_pair == NULL) {
        return 0u;
    }
    uint32_t len = str != NULL ? str->len : 0u;
    const uint16_t *src = str != NULL ? str->units : NULL;
    if (!flick_cabi_utf16_well_formed(src, len)) {
        out_pair[0] = 0u;
        out_pair[1] = 0u;
        return 0u;
    }
    uint8_t *dst = NULL;
    if (len > 0u) {
        dst = (uint8_t *)cabi_realloc(NULL, 0u, 2u, (size_t)len * 2u);
        if (dst == NULL) {
            out_pair[0] = 0u;
            out_pair[1] = 0u;
            return 0u;
        }
        cabi_copy(dst, src, (size_t)len * 2u);
    } else {
        dst = (uint8_t *)(uintptr_t)2u;
    }
    out_pair[0] = (uint32_t)(uintptr_t)dst;
    out_pair[1] = len;
    return 1u;
}

uint32_t flick_cabi_lower_utf16(flick_utf16_t *str, uint32_t *out_pair) {
    uint32_t ok = flick_cabi_lower_utf16_borrowed(str, out_pair);
    if (str != NULL) {
        flick_rc_release(&str->header);
    }
    return ok;
}

static void drop_str_list(flick_header_t *hdr) {
    flick_cabi_str_list_t *list = (flick_cabi_str_list_t *)hdr;
    for (uint32_t i = 0u; i < list->len; ++i) {
        if (list->items[i] != NULL) {
            flick_rc_release(&list->items[i]->header);
            list->items[i] = NULL;
        }
    }
}

#ifdef __wasm__
/* The `list` of a WIT caller, with `size` bytes for each item. The room for the
 * value makes memory grow, so this comes before. */
void flick_cabi_check_list(uint32_t address, uint32_t len, uint32_t size) {
    if (!flick_wasm_in_memory(address, (uint64_t)len * size)) {
        __builtin_trap();
    }
}
#endif

flick_cabi_str_list_t *flick_cabi_lift_str_list(const flick_cabi_str_pair_t *pairs, uint32_t count) {
    if (count > 0u && pairs == NULL) {
        return NULL;
    }
#ifdef __wasm__
    flick_cabi_check_list((uint32_t)(uintptr_t)pairs, count, sizeof(flick_cabi_str_pair_t));
#endif
    size_t extra = count > 1u ? (size_t)(count - 1u) * sizeof(flick_utf16_t *) : 0u;
    uint32_t total = (uint32_t)(sizeof(flick_cabi_str_list_t) + extra);
    flick_cabi_str_list_t *list =
        (flick_cabi_str_list_t *)flick_rc_alloc(total, FLICK_TAG_ADT, drop_str_list);
    if (list == NULL) {
        return NULL;
    }
    list->len = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        const uint16_t *u = (const uint16_t *)(uintptr_t)pairs[i].ptr;
        flick_utf16_t *s = flick_cabi_lift_utf16(u, pairs[i].len);
        if (s == NULL) {
            /* Rollback every already-lifted element and the list header cleanly. */
            flick_rc_release(&list->header);
            return NULL;
        }
        list->items[i] = s;
        list->len = i + 1u;
    }
    return list;
}

uint32_t flick_cabi_lower_str_list(flick_cabi_str_list_t *list, uint32_t *out_pair) {
    if (out_pair == NULL) {
        if (list != NULL) {
            flick_rc_release(&list->header);
        }
        return 0u;
    }
    uint32_t count = list != NULL ? list->len : 0u;
    flick_cabi_str_pair_t *buf = NULL;
    if (count > 0u) {
        buf = (flick_cabi_str_pair_t *)cabi_realloc(
            NULL,
            0u,
            4u,
            (size_t)count * sizeof(flick_cabi_str_pair_t)
        );
        if (buf == NULL) {
            if (list != NULL) {
                flick_rc_release(&list->header);
            }
            out_pair[0] = 0u;
            out_pair[1] = 0u;
            return 0u;
        }
        for (uint32_t i = 0u; i < count; ++i) {
            flick_utf16_t *item = list->items[i];
            if (item != NULL) {
                (void)flick_rc_retain(&item->header);
            }
            uint32_t pair[2] = {0u, 0u};
            if (flick_cabi_lower_utf16(item, pair) == 0u) {
                flick_rc_release(&list->header);
                out_pair[0] = 0u;
                out_pair[1] = 0u;
                return 0u;
            }
            buf[i].ptr = pair[0];
            buf[i].len = pair[1];
        }
    } else {
        buf = (flick_cabi_str_pair_t *)(uintptr_t)4u;
    }
    out_pair[0] = (uint32_t)(uintptr_t)buf;
    out_pair[1] = count;
    if (list != NULL) {
        flick_rc_release(&list->header);
    }
    return 1u;
}

/* Generation-checked opaque resource handles with deterministic finalizer log. */
typedef struct cabi_handle_slot {
    uint16_t gen;
    uint16_t in_use;
    uint32_t finalizer_tag;
    flick_header_t *payload;
} cabi_handle_slot_t;

static cabi_handle_slot_t g_handles[FLICK_CABI_MAX_HANDLES];
static uint32_t g_live_handles = 0u;
static uint32_t g_fin_log[FLICK_CABI_MAX_LOG];
static uint32_t g_fin_count = 0u;

static void record_finalizer(uint32_t tag) {
    if (g_fin_count < FLICK_CABI_MAX_LOG) {
        g_fin_log[g_fin_count] = tag;
        g_fin_count += 1u;
    }
}

uint32_t flick_cabi_handle_new(flick_header_t *owned_payload, uint32_t finalizer_tag) {
    for (uint32_t i = 0u; i < FLICK_CABI_MAX_HANDLES; ++i) {
        if (!g_handles[i].in_use) {
            g_handles[i].gen = (uint16_t)(g_handles[i].gen + 1u);
            if (g_handles[i].gen == 0u) {
                g_handles[i].gen = 1u;
            }
            g_handles[i].in_use = 1u;
            g_handles[i].finalizer_tag = finalizer_tag;
            g_handles[i].payload = owned_payload;
            g_live_handles += 1u;
            return ((uint32_t)g_handles[i].gen << 16u) | (i + 1u);
        }
    }
    if (owned_payload != NULL) {
        flick_rc_release(owned_payload);
    }
    return 0u;
}

static cabi_handle_slot_t *lookup_handle(uint32_t handle) {
    uint32_t idx = (handle & 0xFFFFu);
    uint16_t gen = (uint16_t)(handle >> 16u);
    if (idx == 0u || idx > FLICK_CABI_MAX_HANDLES || gen == 0u) {
        return NULL;
    }
    cabi_handle_slot_t *slot = &g_handles[idx - 1u];
    if (!slot->in_use || slot->gen != gen) {
        return NULL;
    }
    return slot;
}

flick_header_t *flick_cabi_handle_borrow(uint32_t handle) {
    cabi_handle_slot_t *slot = lookup_handle(handle);
    return slot != NULL ? slot->payload : NULL;
}

int32_t flick_cabi_handle_drop(uint32_t handle) {
    cabi_handle_slot_t *slot = lookup_handle(handle);
    if (slot == NULL) {
        return -1;
    }
    flick_header_t *payload = slot->payload;
    uint32_t tag = slot->finalizer_tag;
    slot->payload = NULL;
    slot->in_use = 0u;
    if (g_live_handles > 0u) {
        g_live_handles -= 1u;
    }
    record_finalizer(tag);
    if (payload != NULL) {
        flick_rc_release(payload);
    }
    return 0;
}

uint32_t flick_cabi_live_handles(void) {
    return g_live_handles;
}

uint32_t flick_cabi_finalizer_count(void) {
    return g_fin_count;
}

uint32_t flick_cabi_finalizer_at(uint32_t index) {
    return index < g_fin_count ? g_fin_log[index] : 0u;
}

void flick_cabi_finalizer_reset(void) {
    g_fin_count = 0u;
}

/* Opt-in async callback / cancellation state (single outstanding ticket per instance). */
static uint32_t g_cb_ticket = 0u;
static uint32_t g_cb_active = 0u;
static int32_t g_cb_seed = 0;
static flick_header_t *g_cb_scope = NULL;
static uint32_t g_cb_fin_tag = 0u;
static uint32_t g_cb_closes = 0u;

uint32_t flick_cabi_cb_start(int32_t seed, flick_header_t *owned_scope, uint32_t fin_tag) {
    if (g_cb_active != 0u) {
        if (owned_scope != NULL) {
            flick_rc_release(owned_scope);
        }
        return 0u;
    }
    g_cb_ticket += 1u;
    if (g_cb_ticket == 0u) {
        g_cb_ticket = 1u;
    }
    g_cb_active = g_cb_ticket;
    g_cb_seed = seed;
    g_cb_scope = owned_scope;
    g_cb_fin_tag = fin_tag;
    return g_cb_active;
}

int32_t flick_cabi_cb_finish(uint32_t ticket, int32_t abort_flag, int32_t delta, int32_t *out_val) {
    if (ticket == 0u || ticket != g_cb_active) {
        if (out_val != NULL) {
            *out_val = -1;
        }
        return -1;
    }
    int32_t seed = g_cb_seed;
    flick_header_t *scope = g_cb_scope;
    uint32_t tag = g_cb_fin_tag;
    g_cb_active = 0u;
    g_cb_scope = NULL;
    g_cb_closes += 1u;
    record_finalizer(tag);
    if (scope != NULL) {
        flick_rc_release(scope);
    }
    if (abort_flag != 0) {
        if (out_val != NULL) {
            *out_val = delta;
        }
        return 1;
    }
    if (out_val != NULL) {
        *out_val = seed + delta;
    }
    return 0;
}

int32_t flick_cabi_cb_cancel(uint32_t ticket) {
    int32_t ignored = 0;
    return flick_cabi_cb_finish(ticket, 1, 0, &ignored) == 1 ? 0 : -1;
}

uint32_t flick_cabi_cb_closes(void) {
    return g_cb_closes;
}
