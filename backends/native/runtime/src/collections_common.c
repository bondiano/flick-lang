/*
 * Shared freestanding collection instrumentation, edit-token generator,
 * default hash/equality, and portable scalar-ABI wrappers for LLVM IR (#2563).
 *
 * Strictly freestanding C99 (zero libc/malloc/OS calls; 0 Wasm imports).
 */
#include "flick_native.h"

static flick_coll_stats_t g_coll_stats = { 0u, 0u, 0u, 0u, 0u };
static uint64_t g_edit_token_gen = 0u;

flick_coll_stats_t flick_coll_stats(void) {
    return g_coll_stats;
}

void flick_coll_stats_reset(void) {
    g_coll_stats.sessions_entered = 0u;
    g_coll_stats.in_place_edits = 0u;
    g_coll_stats.copied_nodes = 0u;
    g_coll_stats.live_nodes = 0u;
    g_coll_stats.bytes_allocated = 0u;
}

uint64_t flick_coll_next_edit_token(void) {
    g_edit_token_gen += 1u;
    if (g_edit_token_gen == 0u) {
        g_edit_token_gen = 1u;
    }
    return g_edit_token_gen;
}

void flick_coll_stat_session(void) { g_coll_stats.sessions_entered += 1u; }
void flick_coll_stat_in_place(void) { g_coll_stats.in_place_edits += 1u; }
void flick_coll_stat_copied(void) { g_coll_stats.copied_nodes += 1u; }

void flick_coll_stat_node_alloc(uint32_t bytes) {
    g_coll_stats.live_nodes += 1u;
    g_coll_stats.bytes_allocated += (uint64_t)bytes;
}

void flick_coll_stat_node_free(void) {
    if (g_coll_stats.live_nodes > 0u) {
        g_coll_stats.live_nodes -= 1u;
    }
}

uint32_t flick_hash_optimize_u32(uint32_t h) {
    return (h & 0xBFFFFFFFu) | ((h >> 1) & 0x40000000u);
}

static uint32_t hash_utf16_u32(const flick_utf16_t *s) {
    uint32_t h = 5381u;
    if (s == NULL) {
        return flick_hash_optimize_u32(h);
    }
    const uint16_t *u = s->units;
    for (uint32_t i = s->len; i > 0u; --i) {
        h = (h * 33u) ^ (uint32_t)u[i - 1u];
    }
    return flick_hash_optimize_u32(h);
}

uint32_t flick_val_hash_default(flick_val_t key) {
    switch (key.kind) {
        case FLICK_VAL_UNIT:
            return flick_hash_optimize_u32(0u);
        case FLICK_VAL_BOOL:
            return flick_hash_optimize_u32(key.as.i32 != 0 ? 1231u : 1237u);
        case FLICK_VAL_I32:
            return flick_hash_optimize_u32((uint32_t)key.as.i32);
        case FLICK_VAL_I64: {
            uint64_t u = (uint64_t)key.as.i64;
            return flick_hash_optimize_u32((uint32_t)(u ^ (u >> 32)));
        }
        case FLICK_VAL_U64:
            return flick_hash_optimize_u32((uint32_t)(key.as.u64 ^ (key.as.u64 >> 32)));
        case FLICK_VAL_F32: {
            union { float f; uint32_t u; } conv;
            conv.f = key.as.f32 == 0.0f ? 0.0f : key.as.f32;
            return flick_hash_optimize_u32(conv.u);
        }
        case FLICK_VAL_F64: {
            union { double d; uint64_t u; } conv;
            conv.d = key.as.f64 == 0.0 ? 0.0 : key.as.f64;
            return flick_hash_optimize_u32((uint32_t)(conv.u ^ (conv.u >> 32)));
        }
        case FLICK_VAL_OBJ:
            if (key.as.obj != NULL && key.as.obj->tag == FLICK_TAG_UTF16) {
                return hash_utf16_u32((const flick_utf16_t *)key.as.obj);
            }
            return flick_hash_optimize_u32((uint32_t)(uintptr_t)key.as.obj);
    }
    return 0u;
}

bool flick_val_eq_default(flick_val_t a, flick_val_t b) {
    if (a.kind != b.kind) {
        return false;
    }
    switch (a.kind) {
        case FLICK_VAL_UNIT: return true;
        case FLICK_VAL_BOOL: return (a.as.i32 != 0) == (b.as.i32 != 0);
        case FLICK_VAL_I32: return a.as.i32 == b.as.i32;
        case FLICK_VAL_I64: return a.as.i64 == b.as.i64;
        case FLICK_VAL_U64: return a.as.u64 == b.as.u64;
        case FLICK_VAL_F32:
            return a.as.f32 == b.as.f32 || (a.as.f32 != a.as.f32 && b.as.f32 != b.as.f32);
        case FLICK_VAL_F64:
            return a.as.f64 == b.as.f64 || (a.as.f64 != a.as.f64 && b.as.f64 != b.as.f64);
        case FLICK_VAL_OBJ:
            if (a.as.obj == b.as.obj) {
                return true;
            }
            if (a.as.obj != NULL && b.as.obj != NULL
                && a.as.obj->tag == FLICK_TAG_UTF16 && b.as.obj->tag == FLICK_TAG_UTF16)
            {
                return flick_utf16_eq(
                    (const flick_utf16_t *)a.as.obj,
                    (const flick_utf16_t *)b.as.obj
                );
            }
            return false;
    }
    return false;
}

flick_val_t flick_val_from_raw(uint32_t kind, uint64_t bits) {
    flick_val_t v;
    v.kind = (flick_val_kind_t)kind;
    v.reserved = 0u;
    switch (v.kind) {
        case FLICK_VAL_UNIT: v.as.u64 = 0u; break;
        case FLICK_VAL_BOOL:
        case FLICK_VAL_I32: v.as.i32 = (int32_t)(uint32_t)bits; break;
        case FLICK_VAL_I64: v.as.i64 = (int64_t)bits; break;
        case FLICK_VAL_U64: v.as.u64 = bits; break;
        case FLICK_VAL_F32: {
            union { uint32_t u; float f; } c;
            c.u = (uint32_t)bits;
            v.as.f32 = c.f;
            break;
        }
        case FLICK_VAL_F64: {
            union { uint64_t u; double d; } c;
            c.u = bits;
            v.as.f64 = c.d;
            break;
        }
        case FLICK_VAL_OBJ: v.as.obj = (flick_header_t *)(uintptr_t)bits; break;
        default:
            v.kind = FLICK_VAL_UNIT;
            v.as.u64 = 0u;
            break;
    }
    return v;
}

uint64_t flick_val_to_raw_bits(flick_val_t val) {
    switch (val.kind) {
        case FLICK_VAL_UNIT: return 0u;
        case FLICK_VAL_BOOL:
        case FLICK_VAL_I32: return (uint64_t)(uint32_t)val.as.i32;
        case FLICK_VAL_I64: return (uint64_t)val.as.i64;
        case FLICK_VAL_U64: return val.as.u64;
        case FLICK_VAL_F32: {
            union { uint32_t u; float f; } c;
            c.f = val.as.f32;
            return (uint64_t)c.u;
        }
        case FLICK_VAL_F64: {
            union { uint64_t u; double d; } c;
            c.d = val.as.f64;
            return c.u;
        }
        case FLICK_VAL_OBJ: return (uint64_t)(uintptr_t)val.as.obj;
    }
    return 0u;
}

/* --------------------------------------------------------------------------
 * Custom raw-callback HAMT adapters for structural/dictionary key types.
 * -------------------------------------------------------------------------- */

#ifdef __wasm__
static flick_raw_hash_fn g_raw_hash_cb = NULL;
static flick_raw_eq_fn g_raw_eq_cb = NULL;
#else
static __thread flick_raw_hash_fn g_raw_hash_cb = NULL;
static __thread flick_raw_eq_fn g_raw_eq_cb = NULL;
#endif

static uint32_t raw_hash_adapter(flick_val_t key) {
    if (g_raw_hash_cb != NULL) {
        return flick_hash_optimize_u32(g_raw_hash_cb(flick_val_to_raw_bits(key)));
    }
    return flick_val_hash_default(key);
}

static bool raw_eq_adapter(flick_val_t a, flick_val_t b) {
    if (g_raw_eq_cb != NULL) {
        return g_raw_eq_cb(flick_val_to_raw_bits(a), flick_val_to_raw_bits(b));
    }
    return flick_val_eq_default(a, b);
}

flick_hamt_t *flick_hamt_insert_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    flick_hamt_t *res = flick_hamt_insert(
        map,
        flick_val_from_raw(key_kind, key_bits),
        flick_val_from_raw(val_kind, val_bits),
        raw_hash_adapter,
        raw_eq_adapter
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    return res;
}

flick_hamt_t *flick_hamt_remove_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    flick_hamt_t *res = flick_hamt_remove(
        map,
        flick_val_from_raw(key_kind, key_bits),
        raw_hash_adapter,
        raw_eq_adapter
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    return res;
}

int32_t flick_hamt_get_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint64_t *val_bits_out,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    flick_val_t out;
    out.kind = FLICK_VAL_UNIT;
    out.reserved = 0u;
    out.as.u64 = 0u;
    bool ok = flick_hamt_get(
        map,
        flick_val_from_raw(key_kind, key_bits),
        raw_hash_adapter,
        raw_eq_adapter,
        &out
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    if (ok && val_bits_out != NULL) {
        *val_bits_out = flick_val_to_raw_bits(out);
    }
    return ok ? 1 : 0;
}

int32_t flick_hamt_has_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    bool ok = flick_hamt_has(
        map,
        flick_val_from_raw(key_kind, key_bits),
        raw_hash_adapter,
        raw_eq_adapter
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    return ok ? 1 : 0;
}

int32_t flick_hamt_insert_transient_raw_fn(
    flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    bool ok = flick_hamt_insert_transient(
        handle,
        flick_val_from_raw(key_kind, key_bits),
        flick_val_from_raw(val_kind, val_bits),
        raw_hash_adapter,
        raw_eq_adapter
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    return ok ? 1 : 0;
}

int32_t flick_hamt_remove_transient_raw_fn(
    flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    bool ok = flick_hamt_remove_transient(
        handle,
        flick_val_from_raw(key_kind, key_bits),
        raw_hash_adapter,
        raw_eq_adapter
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    return ok ? 1 : 0;
}

int32_t flick_hamt_get_transient_raw_fn(
    const flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    uint64_t *val_bits_out,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
) {
    flick_raw_hash_fn prev_h = g_raw_hash_cb;
    flick_raw_eq_fn prev_e = g_raw_eq_cb;
    g_raw_hash_cb = hash_fn;
    g_raw_eq_cb = eq_fn;
    flick_val_t out = flick_val_unit();
    bool ok = flick_hamt_get_transient(
        handle,
        flick_val_from_raw(key_kind, key_bits),
        raw_hash_adapter,
        raw_eq_adapter,
        &out
    );
    g_raw_hash_cb = prev_h;
    g_raw_eq_cb = prev_e;
    if (ok && val_bits_out != NULL) {
        *val_bits_out = flick_val_to_raw_bits(out);
    } else if (ok) {
        flick_val_release(out);
    }
    return ok ? 1 : 0;
}

/* --------------------------------------------------------------------------
 * Portable scalar-ABI wrappers for LLVM IR lowering (Trie & HashRing; HAMT
 * raw wrappers live directly in `collections.c` for zero cross-TU overhead).
 * -------------------------------------------------------------------------- */

int32_t flick_trie_size_raw(const flick_trie_t *trie) { return (int32_t)flick_trie_size(trie); }

flick_trie_t *flick_trie_insert_raw(
    const flick_trie_t *trie, const flick_utf16_t *key, uint32_t val_kind, uint64_t val_bits
) {
    return flick_trie_insert(trie, key, flick_val_from_raw(val_kind, val_bits));
}

int32_t flick_trie_get_raw(
    const flick_trie_t *trie, const flick_utf16_t *key, uint64_t *val_bits_out
) {
    flick_val_t out = flick_val_unit();
    if (!flick_trie_get(trie, key, &out)) {
        return 0;
    }
    if (val_bits_out != NULL) {
        *val_bits_out = flick_val_to_raw_bits(out);
    } else {
        flick_val_release(out);
    }
    return 1;
}

int32_t flick_trie_has_raw(const flick_trie_t *trie, const flick_utf16_t *key) {
    return flick_trie_has(trie, key) ? 1 : 0;
}

int32_t flick_trie_insert_transient_raw(
    flick_trie_transient_t *handle, const flick_utf16_t *key, uint32_t val_kind, uint64_t val_bits
) {
    return flick_trie_insert_transient(
        handle, key, flick_val_from_raw(val_kind, val_bits)
    ) ? 1 : 0;
}

int32_t flick_trie_remove_transient_raw(flick_trie_transient_t *handle, const flick_utf16_t *key) {
    return flick_trie_remove_transient(handle, key) ? 1 : 0;
}

int32_t flick_trie_get_transient_raw(
    const flick_trie_transient_t *handle, const flick_utf16_t *key, uint64_t *val_bits_out
) {
    flick_val_t out = flick_val_unit();
    if (!flick_trie_get_transient(handle, key, &out)) {
        return 0;
    }
    if (val_bits_out != NULL) {
        *val_bits_out = flick_val_to_raw_bits(out);
    } else {
        flick_val_release(out);
    }
    return 1;
}

int32_t flick_hashring_size_raw(const flick_hashring_t *ring) {
    return (int32_t)flick_hashring_size(ring);
}

int32_t flick_hashring_has_raw(const flick_hashring_t *ring, const flick_utf16_t *name) {
    return flick_hashring_has(ring, name) ? 1 : 0;
}

int32_t flick_hashring_get_raw(
    const flick_hashring_t *ring, const flick_utf16_t *input, uint64_t *node_bits_out
) {
    flick_val_t out = flick_val_unit();
    if (!flick_hashring_get(ring, input, &out)) {
        return 0;
    }
    if (node_bits_out != NULL) {
        *node_bits_out = flick_val_to_raw_bits(out);
    } else {
        flick_val_release(out);
    }
    return 1;
}

flick_hashring_t *flick_hashring_add_raw(
    const flick_hashring_t *ring,
    const flick_utf16_t *name,
    uint32_t node_kind,
    uint64_t node_bits,
    double weight
) {
    return flick_hashring_add(ring, name, flick_val_from_raw(node_kind, node_bits), weight);
}

int32_t flick_hashring_add_transient_raw(
    flick_hashring_transient_t *handle,
    const flick_utf16_t *name,
    uint32_t node_kind,
    uint64_t node_bits,
    double weight
) {
    return flick_hashring_add_transient(
        handle, name, flick_val_from_raw(node_kind, node_bits), weight
    ) ? 1 : 0;
}

int32_t flick_hashring_remove_transient_raw(
    flick_hashring_transient_t *handle,
    const flick_utf16_t *name
) {
    return flick_hashring_remove_transient(handle, name) ? 1 : 0;
}
