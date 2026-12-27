/* Freestanding C99 Persistent + Transient 32-way HAMT (`HashMap`/`HashSet`) (#2563). */
#include "flick_native.h"

static uint32_t popcnt32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    return (((x + (x >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24;
}

typedef struct flick_hamt_entry { flick_val_t key; flick_val_t val; } flick_hamt_entry_t;

typedef struct flick_hamt_leaf {
    flick_header_t header;
    uint64_t edit_token;
    uint32_t hash, count, cap, pad;
    flick_hamt_entry_t entries[1];
} flick_hamt_leaf_t;

typedef struct flick_hamt_branch {
    flick_header_t header;
    uint64_t edit_token;
    uint32_t bitmap, count, cap, pad;
    flick_header_t *children[1];
} flick_hamt_branch_t;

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

static void drop_hamt_leaf(flick_header_t *hdr) {
    flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)hdr;
    for (uint32_t i = 0u; i < leaf->count; ++i) {
        flick_val_release(leaf->entries[i].key);
        flick_val_release(leaf->entries[i].val);
    }
    leaf->count = 0u;
    flick_coll_stat_node_free();
}

static void drop_hamt_branch(flick_header_t *hdr) {
    flick_hamt_branch_t *br = (flick_hamt_branch_t *)hdr;
    for (uint32_t i = 0u; i < br->count; ++i) { flick_rc_release(br->children[i]); }
    br->count = 0u;
    flick_coll_stat_node_free();
}

static void drop_hamt(flick_header_t *hdr) {
    flick_hamt_t *m = (flick_hamt_t *)hdr;
    flick_header_t *root = m->root;
    m->root = NULL;
    flick_rc_release(root);
}

static void drop_hamt_transient(flick_header_t *hdr) {
    flick_hamt_abort((flick_hamt_transient_t *)hdr);
}

static flick_hamt_leaf_t *alloc_leaf(uint32_t hash, uint32_t cap, uint64_t token) {
    if (cap < 1u) { cap = 1u; }
    uint32_t sz = (uint32_t)(sizeof(flick_hamt_leaf_t) + (size_t)(cap - 1u) * sizeof(flick_hamt_entry_t));
    flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)flick_rc_alloc(sz, FLICK_TAG_HAMT_LEAF, drop_hamt_leaf);
    if (leaf == NULL) { return NULL; }
    leaf->edit_token = token; leaf->hash = hash; leaf->count = 0u; leaf->cap = cap; leaf->pad = 0u;
    flick_coll_stat_node_alloc(sz);
    return leaf;
}

static flick_hamt_leaf_t *alloc_single_leaf(uint32_t hash, flick_val_t k, flick_val_t v, uint64_t tok) {
    flick_hamt_leaf_t *leaf = alloc_leaf(hash, tok != 0u ? 2u : 1u, tok);
    if (leaf == NULL) { return NULL; }
    leaf->entries[0].key = flick_val_retain(k);
    leaf->entries[0].val = flick_val_retain(v);
    leaf->count = 1u;
    return leaf;
}

static flick_hamt_branch_t *alloc_branch(uint32_t bitmap, uint32_t cap, uint64_t tok) {
    if (cap < 1u) { cap = 1u; } else if (cap > 32u) { cap = 32u; }
    uint32_t sz = (uint32_t)(sizeof(flick_hamt_branch_t) + (size_t)(cap - 1u) * sizeof(flick_header_t *));
    flick_hamt_branch_t *br = (flick_hamt_branch_t *)flick_rc_alloc(sz, FLICK_TAG_HAMT_BRANCH, drop_hamt_branch);
    if (br == NULL) { return NULL; }
    br->edit_token = tok; br->bitmap = bitmap; br->count = 0u; br->cap = cap; br->pad = 0u;
    flick_coll_stat_node_alloc(sz);
    return br;
}

static flick_hamt_t *alloc_hamt(flick_header_t *root, uint32_t size, uint32_t is_set) {
    flick_hamt_t *m = (flick_hamt_t *)flick_rc_alloc((uint32_t)sizeof(flick_hamt_t), FLICK_TAG_HAMT, drop_hamt);
    if (m == NULL) { flick_rc_release(root); return NULL; }
    m->root = root; m->size = size; m->is_set = is_set;
    return m;
}

static uint32_t branch_cap_for(uint32_t need, uint64_t token) {
    return token != 0u ? 32u : need;
}

static bool leaf_writable(const flick_hamt_leaf_t *leaf, uint64_t token) {
    return token != 0u && leaf->header.rc == 1u && leaf->edit_token == token;
}

static bool branch_writable(const flick_hamt_branch_t *br, uint64_t token) {
    return token != 0u && br->header.rc == 1u && br->edit_token == token;
}

static flick_header_t *branch_replace_child(
    flick_hamt_branch_t *br, uint32_t idx, flick_header_t *next_child,
    uint64_t token, bool *inplace_out
) {
    if (branch_writable(br, token)) {
        flick_header_t *old = br->children[idx];
        br->children[idx] = next_child;
        flick_rc_release(old);
        flick_coll_stat_in_place();
        *inplace_out = true;
        return &br->header;
    }
    if (token != 0u) { flick_coll_stat_copied(); }
    flick_hamt_branch_t *copy = alloc_branch(br->bitmap, branch_cap_for(br->count, token), token);
    if (copy == NULL) { flick_rc_release(next_child); return NULL; }
    for (uint32_t j = 0u; j < br->count; ++j) {
        copy->children[j] = (j == idx) ? next_child : flick_rc_retain(br->children[j]);
    }
    copy->count = br->count;
    return &copy->header;
}

static flick_header_t *split_leaves(
    uint32_t shift, flick_header_t *existing, uint32_t h1,
    flick_header_t *fresh, uint32_t h2, uint64_t token
) {
    uint32_t f1 = (h1 >> shift) & 31u, f2 = (h2 >> shift) & 31u;
    if (f1 == f2) {
        flick_header_t *child = split_leaves(shift + 5u, existing, h1, fresh, h2, token);
        if (child == NULL) { return NULL; }
        flick_hamt_branch_t *br = alloc_branch(1u << f1, branch_cap_for(1u, token), token);
        if (br == NULL) { flick_rc_release(child); return NULL; }
        br->count = 1u; br->children[0] = child;
        return &br->header;
    }
    flick_hamt_branch_t *br = alloc_branch((1u << f1) | (1u << f2), branch_cap_for(2u, token), token);
    if (br == NULL) { flick_rc_release(fresh); return NULL; }
    br->count = 2u;
    (void)flick_rc_retain(existing);
    br->children[f1 < f2 ? 0u : 1u] = existing;
    br->children[f1 < f2 ? 1u : 0u] = fresh;
    return &br->header;
}

static flick_header_t *hamt_insert_node(
    flick_header_t *node, uint32_t shift, uint32_t hash, flick_val_t key, flick_val_t val,
    flick_eq_fn eq, bool keep_existing, uint64_t token, bool *added_out, bool *inplace_out
) {
    *added_out = false; *inplace_out = false;
    if (node == NULL) {
        flick_hamt_leaf_t *leaf = alloc_single_leaf(hash, key, val, token);
        *added_out = leaf != NULL;
        return leaf != NULL ? &leaf->header : NULL;
    }
    if (node->tag == FLICK_TAG_HAMT_LEAF) {
        flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)node;
        if (leaf->hash != hash) {
            flick_hamt_leaf_t *fresh = alloc_single_leaf(hash, key, val, token);
            if (fresh == NULL) { return NULL; }
            *added_out = true;
            return split_leaves(shift, node, leaf->hash, &fresh->header, hash, token);
        }
        bool writable = leaf_writable(leaf, token);
        for (uint32_t i = 0u; i < leaf->count; ++i) {
            if (!eq(leaf->entries[i].key, key)) { continue; }
            if (keep_existing) { *inplace_out = true; return node; }
            if (writable) {
                flick_val_t ok = leaf->entries[i].key, ov = leaf->entries[i].val;
                leaf->entries[i].key = flick_val_retain(key);
                leaf->entries[i].val = flick_val_retain(val);
                flick_val_release(ok); flick_val_release(ov);
                flick_coll_stat_in_place(); *inplace_out = true;
                return node;
            }
            if (token != 0u) { flick_coll_stat_copied(); }
            flick_hamt_leaf_t *copy = alloc_leaf(hash, leaf->count, token);
            if (copy == NULL) { return NULL; }
            for (uint32_t j = 0u; j < leaf->count; ++j) {
                copy->entries[j].key = flick_val_retain(j == i ? key : leaf->entries[j].key);
                copy->entries[j].val = flick_val_retain(j == i ? val : leaf->entries[j].val);
            }
            copy->count = leaf->count;
            return &copy->header;
        }
        *added_out = true;
        if (writable && leaf->count < leaf->cap) {
            leaf->entries[leaf->count].key = flick_val_retain(key);
            leaf->entries[leaf->count].val = flick_val_retain(val);
            leaf->count += 1u;
            flick_coll_stat_in_place(); *inplace_out = true;
            return node;
        }
        if (writable) { flick_coll_stat_in_place(); }
        else if (token != 0u) { flick_coll_stat_copied(); }
        uint32_t ncap = token != 0u ? (leaf->cap < 4u ? 4u : leaf->cap * 2u) : (leaf->count + 1u);
        if (ncap <= leaf->count) { ncap = leaf->count + 1u; }
        flick_hamt_leaf_t *copy = alloc_leaf(hash, ncap, token);
        if (copy == NULL) { return NULL; }
        for (uint32_t j = 0u; j < leaf->count; ++j) {
            copy->entries[j].key = flick_val_retain(leaf->entries[j].key);
            copy->entries[j].val = flick_val_retain(leaf->entries[j].val);
        }
        copy->entries[leaf->count].key = flick_val_retain(key);
        copy->entries[leaf->count].val = flick_val_retain(val);
        copy->count = leaf->count + 1u;
        return &copy->header;
    }

    flick_hamt_branch_t *br = (flick_hamt_branch_t *)node;
    uint32_t bit = 1u << ((hash >> shift) & 31u);
    uint32_t idx = popcnt32(br->bitmap & (bit - 1u));
    if ((br->bitmap & bit) == 0u) {
        flick_hamt_leaf_t *fresh = alloc_single_leaf(hash, key, val, token);
        if (fresh == NULL) { return NULL; }
        *added_out = true;
        if (branch_writable(br, token) && br->count < br->cap) {
            for (uint32_t j = br->count; j > idx; --j) { br->children[j] = br->children[j - 1u]; }
            br->children[idx] = &fresh->header; br->bitmap |= bit; br->count += 1u;
            flick_coll_stat_in_place(); *inplace_out = true;
            return node;
        }
        if (token != 0u) { flick_coll_stat_copied(); }
        flick_hamt_branch_t *copy = alloc_branch(
            br->bitmap | bit, branch_cap_for(br->count + 1u, token), token
        );
        if (copy == NULL) { flick_rc_release(&fresh->header); return NULL; }
        for (uint32_t j = 0u; j < idx; ++j) { copy->children[j] = flick_rc_retain(br->children[j]); }
        copy->children[idx] = &fresh->header;
        for (uint32_t j = idx; j < br->count; ++j) {
            copy->children[j + 1u] = flick_rc_retain(br->children[j]);
        }
        copy->count = br->count + 1u;
        return &copy->header;
    }

    bool child_in = false;
    flick_header_t *next_child = hamt_insert_node(
        br->children[idx], shift + 5u, hash, key, val, eq, keep_existing, token,
        added_out, &child_in
    );
    if (next_child == NULL) { return NULL; }
    if (child_in) { *inplace_out = true; return node; }
    return branch_replace_child(br, idx, next_child, token, inplace_out);
}

static flick_header_t *hamt_remove_node(
    flick_header_t *node, uint32_t shift, uint32_t hash, flick_val_t key,
    flick_eq_fn eq, uint64_t token, bool *removed_out, bool *inplace_out
) {
    *removed_out = false; *inplace_out = false;
    if (node == NULL) { return NULL; }
    if (node->tag == FLICK_TAG_HAMT_LEAF) {
        flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)node;
        if (leaf->hash != hash) { return node; }
        for (uint32_t i = 0u; i < leaf->count; ++i) {
            if (!eq(leaf->entries[i].key, key)) { continue; }
            *removed_out = true;
            if (leaf->count == 1u) { return NULL; }
            if (leaf_writable(leaf, token)) {
                flick_val_t ok = leaf->entries[i].key, ov = leaf->entries[i].val;
                for (uint32_t j = i; j + 1u < leaf->count; ++j) {
                    leaf->entries[j] = leaf->entries[j + 1u];
                }
                leaf->count -= 1u;
                flick_val_release(ok); flick_val_release(ov);
                flick_coll_stat_in_place(); *inplace_out = true;
                return node;
            }
            if (token != 0u) { flick_coll_stat_copied(); }
            flick_hamt_leaf_t *copy = alloc_leaf(hash, leaf->count - 1u, token);
            if (copy == NULL) { return node; }
            uint32_t w = 0u;
            for (uint32_t j = 0u; j < leaf->count; ++j) {
                if (j == i) { continue; }
                copy->entries[w].key = flick_val_retain(leaf->entries[j].key);
                copy->entries[w++].val = flick_val_retain(leaf->entries[j].val);
            }
            copy->count = w;
            return &copy->header;
        }
        return node;
    }

    flick_hamt_branch_t *br = (flick_hamt_branch_t *)node;
    uint32_t bit = 1u << ((hash >> shift) & 31u);
    if ((br->bitmap & bit) == 0u) { return node; }
    uint32_t idx = popcnt32(br->bitmap & (bit - 1u));
    bool child_in = false;
    flick_header_t *next_child = hamt_remove_node(
        br->children[idx], shift + 5u, hash, key, eq, token, removed_out, &child_in
    );
    if (!*removed_out || child_in) { *inplace_out = child_in; return node; }
    if (next_child == NULL) {
        if (br->count == 1u) { return NULL; }
        if (br->count == 2u && br->children[1u - idx]->tag == FLICK_TAG_HAMT_LEAF) {
            return flick_rc_retain(br->children[1u - idx]);
        }
        if (branch_writable(br, token)) {
            flick_header_t *old = br->children[idx];
            for (uint32_t j = idx; j + 1u < br->count; ++j) {
                br->children[j] = br->children[j + 1u];
            }
            br->count -= 1u; br->bitmap &= ~bit;
            flick_rc_release(old); flick_coll_stat_in_place(); *inplace_out = true;
            return node;
        }
        if (token != 0u) { flick_coll_stat_copied(); }
        flick_hamt_branch_t *copy = alloc_branch(
            br->bitmap & ~bit, branch_cap_for(br->count - 1u, token), token
        );
        if (copy == NULL) { return node; }
        uint32_t w = 0u;
        for (uint32_t j = 0u; j < br->count; ++j) {
            if (j != idx) { copy->children[w++] = flick_rc_retain(br->children[j]); }
        }
        copy->count = w;
        return &copy->header;
    }
    if (br->count == 1u && next_child->tag == FLICK_TAG_HAMT_LEAF) { return next_child; }
    return branch_replace_child(br, idx, next_child, token, inplace_out);
}

static bool hamt_lookup_root(
    const flick_header_t *root, flick_val_t key,
    flick_hash_fn hash_fn, flick_eq_fn eq_fn, flick_val_t *out_val
) {
    flick_hash_fn hf = hash_fn != NULL ? hash_fn : flick_val_hash_default;
    flick_eq_fn ef = eq_fn != NULL ? eq_fn : flick_val_eq_default;
    uint32_t hash = hf(key), shift = 0u;
    const flick_header_t *cur = root;
    while (cur != NULL) {
        if (cur->tag == FLICK_TAG_HAMT_LEAF) {
            const flick_hamt_leaf_t *leaf = (const flick_hamt_leaf_t *)cur;
            if (leaf->hash != hash) { return false; }
            for (uint32_t i = 0u; i < leaf->count; ++i) {
                if (ef(leaf->entries[i].key, key)) {
                    if (out_val != NULL) { *out_val = flick_val_retain(leaf->entries[i].val); }
                    return true;
                }
            }
            return false;
        }
        const flick_hamt_branch_t *br = (const flick_hamt_branch_t *)cur;
        uint32_t bit = 1u << ((hash >> shift) & 31u);
        if ((br->bitmap & bit) == 0u) { return false; }
        cur = br->children[popcnt32(br->bitmap & (bit - 1u))];
        shift += 5u;
    }
    return false;
}

flick_hamt_t *flick_hamt_empty(bool is_set) { return alloc_hamt(NULL, 0u, is_set ? 1u : 0u); }
uint32_t flick_hamt_size(const flick_hamt_t *map) { return map != NULL ? map->size : 0u; }

bool flick_hamt_get(
    const flick_hamt_t *map, flick_val_t key, flick_hash_fn hash, flick_eq_fn eq, flick_val_t *out
) { return map != NULL && hamt_lookup_root(map->root, key, hash, eq, out); }

bool flick_hamt_has(const flick_hamt_t *map, flick_val_t key, flick_hash_fn hash, flick_eq_fn eq) {
    return map != NULL && hamt_lookup_root(map->root, key, hash, eq, NULL);
}

flick_hamt_t *flick_hamt_insert(
    const flick_hamt_t *m, flick_val_t k, flick_val_t v, flick_hash_fn hf, flick_eq_fn ef
) {
    if (m == NULL) { return NULL; }
    bool added = false, inplace = false;
    flick_header_t *next = hamt_insert_node(
        m->root, 0u, (hf ? hf : flick_val_hash_default)(k), k, v,
        ef ? ef : flick_val_eq_default, m->is_set != 0u, 0u, &added, &inplace
    );
    if (inplace) { return (flick_hamt_t *)flick_rc_retain((flick_header_t *)(uintptr_t)m); }
    return alloc_hamt(next, m->size + (added ? 1u : 0u), m->is_set);
}

flick_hamt_t *flick_hamt_remove(
    const flick_hamt_t *m, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef
) {
    if (m == NULL) { return NULL; }
    bool removed = false, inplace = false;
    flick_header_t *next = hamt_remove_node(
        m->root, 0u, (hf ? hf : flick_val_hash_default)(k), k,
        ef ? ef : flick_val_eq_default, 0u, &removed, &inplace
    );
    if (!removed) { return (flick_hamt_t *)flick_rc_retain((flick_header_t *)(uintptr_t)m); }
    return alloc_hamt(next, m->size - 1u, m->is_set);
}

flick_hamt_transient_t *flick_hamt_begin_transient(const flick_hamt_t *m) {
    if (m == NULL) { return NULL; }
    flick_hamt_transient_t *h = (flick_hamt_transient_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_hamt_transient_t), FLICK_TAG_HAMT_TRANSIENT, drop_hamt_transient
    );
    if (h == NULL) { return NULL; }
    h->token = flick_coll_next_edit_token(); h->root = flick_rc_retain(m->root);
    h->size = m->size; h->is_set = m->is_set; h->frozen = 0u; h->pad = 0u;
    flick_coll_stat_session();
    return h;
}

bool flick_hamt_insert_transient(
    flick_hamt_transient_t *h, flick_val_t k, flick_val_t v, flick_hash_fn hf, flick_eq_fn ef
) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return false; }
    bool added = false, inplace = false;
    flick_header_t *next = hamt_insert_node(
        h->root, 0u, (hf ? hf : flick_val_hash_default)(k), k, v,
        ef ? ef : flick_val_eq_default, h->is_set != 0u, h->token, &added, &inplace
    );
    if (next == NULL && !inplace) { return false; }
    if (!inplace) { flick_header_t *old = h->root; h->root = next; flick_rc_release(old); }
    if (added) { h->size += 1u; }
    return true;
}

bool flick_hamt_remove_transient(
    flick_hamt_transient_t *h, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef
) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return false; }
    bool removed = false, inplace = false;
    flick_header_t *next = hamt_remove_node(
        h->root, 0u, (hf ? hf : flick_val_hash_default)(k), k,
        ef ? ef : flick_val_eq_default, h->token, &removed, &inplace
    );
    if (removed) {
        if (!inplace) { flick_header_t *old = h->root; h->root = next; flick_rc_release(old); }
        h->size -= 1u;
    }
    return true;
}

bool flick_hamt_get_transient(
    const flick_hamt_transient_t *h, flick_val_t key,
    flick_hash_fn hash, flick_eq_fn eq, flick_val_t *out_val
) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return false; }
    return hamt_lookup_root(h->root, key, hash, eq, out_val);
}

uint32_t flick_hamt_transient_size(const flick_hamt_transient_t *h) {
    return (h != NULL && h->frozen == 0u) ? h->size : 0u;
}

flick_hamt_t *flick_hamt_freeze(flick_hamt_transient_t *h) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return NULL; }
    flick_header_t *root = h->root;
    uint32_t sz = h->size, is_set = h->is_set;
    h->root = NULL; h->size = 0u; h->token = 0u; h->frozen = 1u;
    return alloc_hamt(root, sz, is_set);
}

void flick_hamt_abort(flick_hamt_transient_t *h) {
    if (h == NULL) { return; }
    flick_header_t *root = h->root;
    h->root = NULL; h->size = 0u; h->token = 0u; h->frozen = 1u;
    flick_rc_release(root);
}
