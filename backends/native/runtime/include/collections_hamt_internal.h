/* Internal shared CHAMP HAMT types and inline helpers (#2563, #2540). */
#ifndef FLICK_COLLECTIONS_HAMT_INTERNAL_H
#define FLICK_COLLECTIONS_HAMT_INTERNAL_H

#include "flick_native.h"

static inline uint32_t popcnt32(uint32_t x) {
#if defined(__clang__) || defined(__GNUC__)
    return (uint32_t)__builtin_popcount(x);
#else
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    return (((x + (x >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24;
#endif
}

typedef struct flick_hamt_kv {
    uint64_t kbits, vbits;
    uint32_t hash;
    uint16_t kkind, vkind;
} flick_hamt_kv_t;

typedef struct flick_hamt_leaf {
    flick_header_t header;
    uint64_t edit_token;
    uint32_t hash, count, cap, pad;
    flick_hamt_kv_t entries[1];
} flick_hamt_leaf_t;

typedef struct flick_hamt_node {
    flick_header_t header;
    uint64_t edit_token;
    uint32_t data_map, node_map;
    uint16_t data_count, data_cap, node_count, node_cap;
} flick_hamt_node_t;

struct flick_hamt {
    flick_header_t header;
    flick_header_t *root;
    uint32_t size, is_set;
};

struct flick_hamt_transient {
    flick_header_t header;
    uint64_t token;
    flick_header_t *root;
    uint32_t size, is_set, frozen, pad;
};

static inline size_t node_hdr_bytes(void) { return (sizeof(flick_hamt_node_t) + 7u) & ~(size_t)7u; }
static inline flick_hamt_kv_t *node_entries(const flick_hamt_node_t *nd) {
    return (flick_hamt_kv_t *)(((unsigned char *)nd) + node_hdr_bytes());
}
static inline flick_header_t **node_children(const flick_hamt_node_t *nd) {
    return (flick_header_t **)(node_entries(nd) + nd->data_cap);
}

static inline flick_hamt_kv_t kv_make_raw(
    uint32_t hash, uint32_t kk, uint64_t kb, uint32_t vk, uint64_t vb
) {
    if (kk == (uint32_t)FLICK_VAL_OBJ) { (void)flick_rc_retain((flick_header_t *)(uintptr_t)kb); }
    if (vk == (uint32_t)FLICK_VAL_OBJ) { (void)flick_rc_retain((flick_header_t *)(uintptr_t)vb); }
    flick_hamt_kv_t kv = { kb, vb, hash, (uint16_t)kk, (uint16_t)vk };
    return kv;
}

static inline flick_hamt_kv_t kv_clone(const flick_hamt_kv_t *src) {
    flick_hamt_kv_t kv = *src;
    if (kv.kkind == (uint16_t)FLICK_VAL_OBJ) { (void)flick_rc_retain((flick_header_t *)(uintptr_t)kv.kbits); }
    if (kv.vkind == (uint16_t)FLICK_VAL_OBJ) { (void)flick_rc_retain((flick_header_t *)(uintptr_t)kv.vbits); }
    return kv;
}

static inline void kv_release(const flick_hamt_kv_t *kv) {
    if (kv->kkind == (uint16_t)FLICK_VAL_OBJ) { flick_rc_release((flick_header_t *)(uintptr_t)kv->kbits); }
    if (kv->vkind == (uint16_t)FLICK_VAL_OBJ) { flick_rc_release((flick_header_t *)(uintptr_t)kv->vbits); }
}

static inline uint32_t hamt_utf16_hash_fast(const flick_utf16_t *s) {
    uint32_t h = 5381u;
    const uint16_t *u = s->units;
    for (uint32_t i = s->len; i > 0u; --i) {
        h = (h * 33u) ^ (uint32_t)u[i - 1u];
    }
    return (h & 0xBFFFFFFFu) | ((h >> 1) & 0x40000000u);
}

static inline bool hamt_utf16_eq_fast(const flick_utf16_t *a, const flick_utf16_t *b) {
    if (a == b) { return true; }
    if (a->len != b->len) { return false; }
    uint32_t n = a->len;
    const uint16_t *ua = a->units, *ub = b->units;
    for (uint32_t i = 0u; i < n; ++i) {
        if (ua[i] != ub[i]) { return false; }
    }
    return true;
}

static inline uint32_t hamt_hash_raw(uint32_t kk, uint64_t kb, flick_hash_fn hf) {
    if (hf == NULL) {
        if (kk == (uint32_t)FLICK_VAL_I32) { return ((uint32_t)kb) * 2654435761u; }
        if (kk == (uint32_t)FLICK_VAL_OBJ) {
            const flick_header_t *obj = (const flick_header_t *)(uintptr_t)kb;
            if (obj != NULL && obj->tag == FLICK_TAG_UTF16) {
                return hamt_utf16_hash_fast((const flick_utf16_t *)obj);
            }
        }
    }
    flick_val_t k = flick_val_from_raw(kk, kb);
    return hf != NULL ? hf(k) : flick_val_hash_default(k);
}

static inline bool kv_eq_raw(const flick_hamt_kv_t *kv, uint32_t kk, uint64_t kb, flick_eq_fn ef) {
    if (ef == NULL && kv->kkind == (uint16_t)kk) {
        if (kk == (uint32_t)FLICK_VAL_I32) { return (uint32_t)kv->kbits == (uint32_t)kb; }
        if (kk == (uint32_t)FLICK_VAL_OBJ) {
            const flick_header_t *a = (const flick_header_t *)(uintptr_t)kv->kbits;
            const flick_header_t *b = (const flick_header_t *)(uintptr_t)kb;
            if (a == b) { return true; }
            if (a != NULL && b != NULL && a->tag == FLICK_TAG_UTF16 && b->tag == FLICK_TAG_UTF16) {
                return hamt_utf16_eq_fast((const flick_utf16_t *)a, (const flick_utf16_t *)b);
            }
            return false;
        }
    }
    flick_eq_fn fn = ef != NULL ? ef : flick_val_eq_default;
    return fn(flick_val_from_raw(kv->kkind, kv->kbits), flick_val_from_raw(kk, kb));
}

static inline uint16_t cap_for(uint32_t need, uint64_t tok) {
    if (tok == 0u) { return (uint16_t)need; }
    if (need == 0u) { return 0u; }
    if (need <= 4u) { return 4u; }
    if (need <= 8u) { return 8u; }
    if (need <= 16u) { return 16u; }
    return 32u;
}

static inline bool leaf_wr(const flick_hamt_leaf_t *l, uint64_t t) { return t != 0u && l->header.rc == 1u && l->edit_token == t; }
static inline bool node_wr(const flick_hamt_node_t *n, uint64_t t) { return t != 0u && n->header.rc == 1u && n->edit_token == t; }

static inline void copy_entries_skip(flick_hamt_kv_t *dst, const flick_hamt_kv_t *src, uint32_t n, uint32_t skip) {
    uint32_t w = 0u;
    for (uint32_t i = 0u; i < n; ++i) { if (i != skip) { dst[w++] = kv_clone(&src[i]); } }
}

static inline void copy_children_skip(flick_header_t **dst, flick_header_t *const *src, uint32_t n, uint32_t skip) {
    uint32_t w = 0u;
    for (uint32_t i = 0u; i < n; ++i) { if (i != skip) { dst[w++] = flick_rc_retain(src[i]); } }
}

flick_hamt_leaf_t *flick_hamt_alloc_leaf(uint32_t hash, uint32_t cap, uint64_t tok);
flick_hamt_node_t *flick_hamt_alloc_node(uint32_t dm, uint32_t nm, uint16_t dc, uint16_t nc, uint64_t tok);
flick_hamt_t *flick_hamt_alloc_root(flick_header_t *root, uint32_t size, uint32_t is_set);
flick_header_t *flick_hamt_node_replace_child(
    flick_hamt_node_t *nd, uint32_t nidx, flick_header_t *next_child, uint64_t tok, bool *inplace
);

#endif
