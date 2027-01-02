/* Internal shared UTF-16 TST `Trie` struct definitions (#2563). */
#ifndef FLICK_COLLECTIONS_TRIE_INTERNAL_H
#define FLICK_COLLECTIONS_TRIE_INTERNAL_H

#include "flick_native.h"

typedef struct flick_trie_node {
    flick_header_t header;
    uint32_t edit_token;
    uint16_t code;
    uint8_t has_entry;
    uint8_t val_kind;
    uint64_t entry_bits;
    struct flick_trie_node *left;
    struct flick_trie_node *mid;
    struct flick_trie_node *right;
} flick_trie_node_t;

static inline flick_val_t trie_node_get_val(const flick_trie_node_t *n) {
    flick_val_t v;
    v.kind = (flick_val_kind_t)n->val_kind;
    v.reserved = 0u;
    v.as.u64 = n->entry_bits;
    return v;
}

static inline void trie_node_set_val(flick_trie_node_t *n, flick_val_t v) {
    n->val_kind = (uint8_t)v.kind;
    n->entry_bits = v.as.u64;
}

static inline void trie_node_release_val(flick_trie_node_t *n) {
    if (n->val_kind == (uint8_t)FLICK_VAL_OBJ && n->entry_bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)n->entry_bits);
    }
    n->val_kind = (uint8_t)FLICK_VAL_UNIT;
    n->entry_bits = 0u;
}

static inline void trie_node_retain_val_raw(uint8_t kind, uint64_t bits) {
    if (kind == (uint8_t)FLICK_VAL_OBJ && bits != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    }
}

struct flick_trie {
    flick_header_t header;
    flick_trie_node_t *root;
    flick_val_t blank;
    uint32_t has_blank;
    uint32_t count;
};

struct flick_trie_transient {
    flick_header_t header;
    uint64_t token;
    flick_trie_node_t *root;
    flick_val_t blank;
    uint32_t has_blank;
    uint32_t count;
    uint32_t frozen;
    uint32_t pad;
};

flick_trie_node_t *flick_trie_alloc_node_internal(uint16_t code, uint64_t token);
flick_trie_t *flick_trie_alloc_internal(
    flick_trie_node_t *root,
    uint32_t has_blank,
    flick_val_t blank,
    uint32_t count
);

#endif
