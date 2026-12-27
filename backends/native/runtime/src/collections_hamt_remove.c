/* Freestanding C99 CHAMP HAMT lookup and removal operations (#2563, #2540). */
#include "collections_hamt_internal.h"

static bool hamt_lookup_raw(
    const flick_header_t *root, uint32_t kk, uint64_t kb,
    flick_hash_fn hf, flick_eq_fn ef, uint32_t *vk_out, uint64_t *vb_out
) {
    uint32_t hash = hamt_hash_raw(kk, kb, hf), shift = 0u;
    const flick_header_t *cur = root;
    while (cur != NULL) {
        if (cur->tag == FLICK_TAG_HAMT_LEAF) {
            const flick_hamt_leaf_t *l = (const flick_hamt_leaf_t *)cur;
            if (l->hash != hash) { return false; }
            for (uint32_t i = 0u; i < l->count; ++i) {
                if (kv_eq_raw(&l->entries[i], kk, kb, ef)) {
                    if (vb_out != NULL) {
                        if (l->entries[i].vkind == (uint16_t)FLICK_VAL_OBJ) {
                            (void)flick_rc_retain((flick_header_t *)(uintptr_t)l->entries[i].vbits);
                        }
                        *vb_out = l->entries[i].vbits;
                    }
                    if (vk_out != NULL) { *vk_out = l->entries[i].vkind; }
                    return true;
                }
            }
            return false;
        }
        const flick_hamt_node_t *nd = (const flick_hamt_node_t *)cur;
        uint32_t bit = 1u << ((hash >> shift) & 31u);
        if ((nd->data_map & bit) != 0u) {
            const flick_hamt_kv_t *e = &node_entries(nd)[popcnt32(nd->data_map & (bit - 1u))];
            if (e->hash == hash && kv_eq_raw(e, kk, kb, ef)) {
                if (vb_out != NULL) {
                    if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                        (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->vbits);
                    }
                    *vb_out = e->vbits;
                }
                if (vk_out != NULL) { *vk_out = e->vkind; }
                return true;
            }
            return false;
        }
        if ((nd->node_map & bit) == 0u) { return false; }
        cur = node_children(nd)[popcnt32(nd->node_map & (bit - 1u))];
        shift += 5u;
    }
    return false;
}

bool flick_hamt_get(const flick_hamt_t *m, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef, flick_val_t *out) {
    if (m == NULL) { return false; }
    uint32_t vk = 0u; uint64_t vb = 0u;
    if (!hamt_lookup_raw(m->root, (uint32_t)k.kind, flick_val_to_raw_bits(k), hf, ef, &vk, out ? &vb : NULL)) {
        return false;
    }
    if (out != NULL) { *out = flick_val_from_raw(vk, vb); }
    return true;
}

bool flick_hamt_has(const flick_hamt_t *m, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef) {
    return m != NULL && hamt_lookup_raw(m->root, (uint32_t)k.kind, flick_val_to_raw_bits(k), hf, ef, NULL, NULL);
}

int32_t flick_hamt_get_raw(const flick_hamt_t *m, uint32_t kk, uint64_t kb, uint64_t *vb_out) {
    return (m != NULL && hamt_lookup_raw(m->root, kk, kb, NULL, NULL, NULL, vb_out)) ? 1 : 0;
}

int32_t flick_hamt_has_raw(const flick_hamt_t *m, uint32_t kk, uint64_t kb) {
    return (m != NULL && hamt_lookup_raw(m->root, kk, kb, NULL, NULL, NULL, NULL)) ? 1 : 0;
}

int32_t flick_hamt_get_transient_raw(const flick_hamt_transient_t *h, uint32_t kk, uint64_t kb, uint64_t *vb_out) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return 0; }
    return hamt_lookup_raw(h->root, kk, kb, NULL, NULL, NULL, vb_out) ? 1 : 0;
}

bool flick_hamt_get_transient(
    const flick_hamt_transient_t *h, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef, flick_val_t *out
) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return false; }
    uint32_t vk = 0u; uint64_t vb = 0u;
    if (!hamt_lookup_raw(h->root, (uint32_t)k.kind, flick_val_to_raw_bits(k), hf, ef, &vk, out ? &vb : NULL)) {
        return false;
    }
    if (out != NULL) { *out = flick_val_from_raw(vk, vb); }
    return true;
}

static flick_header_t *hamt_remove_node(
    flick_header_t *node, uint32_t shift, uint32_t hash, uint32_t kk, uint64_t kb,
    flick_eq_fn ef, uint64_t tok, bool *removed, bool *inplace
) {
    *removed = false; *inplace = false;
    if (node == NULL) { return NULL; }
    if (node->tag == FLICK_TAG_HAMT_LEAF) {
        flick_hamt_leaf_t *l = (flick_hamt_leaf_t *)node;
        if (l->hash != hash) { return node; }
        for (uint32_t i = 0u; i < l->count; ++i) {
            if (!kv_eq_raw(&l->entries[i], kk, kb, ef)) { continue; }
            *removed = true;
            if (l->count == 1u) { return NULL; }
            if (leaf_wr(l, tok)) {
                kv_release(&l->entries[i]);
                for (uint32_t j = i; j + 1u < l->count; ++j) { l->entries[j] = l->entries[j + 1u]; }
                l->count -= 1u; flick_coll_stat_in_place(); *inplace = true;
                return node;
            }
            if (tok != 0u) { flick_coll_stat_copied(); }
            flick_hamt_leaf_t *c = flick_hamt_alloc_leaf(hash, l->count - 1u, tok);
            if (c == NULL) { return node; }
            copy_entries_skip(c->entries, l->entries, l->count, i);
            c->count = l->count - 1u;
            return &c->header;
        }
        return node;
    }

    flick_hamt_node_t *nd = (flick_hamt_node_t *)node;
    uint32_t bit = 1u << ((hash >> shift) & 31u);
    if ((nd->data_map & bit) != 0u) {
        uint32_t didx = popcnt32(nd->data_map & (bit - 1u));
        flick_hamt_kv_t *ents = node_entries(nd);
        if (ents[didx].hash != hash || !kv_eq_raw(&ents[didx], kk, kb, ef)) { return node; }
        *removed = true;
        if (nd->data_count == 1u && nd->node_count == 0u) { return NULL; }
        if (node_wr(nd, tok)) {
            kv_release(&ents[didx]);
            for (uint32_t j = didx; j + 1u < nd->data_count; ++j) { ents[j] = ents[j + 1u]; }
            nd->data_count -= 1u; nd->data_map &= ~bit;
            flick_coll_stat_in_place(); *inplace = true;
            return node;
        }
        if (tok != 0u) { flick_coll_stat_copied(); }
        flick_hamt_node_t *c = flick_hamt_alloc_node(
            nd->data_map & ~bit, nd->node_map, cap_for(nd->data_count - 1u, tok), cap_for(nd->node_count, tok), tok
        );
        if (c == NULL) { return node; }
        copy_entries_skip(node_entries(c), ents, nd->data_count, didx);
        c->data_count = (uint16_t)(nd->data_count - 1u);
        copy_children_skip(node_children(c), node_children(nd), nd->node_count, UINT32_MAX);
        c->node_count = nd->node_count;
        return &c->header;
    }

    if ((nd->node_map & bit) == 0u) { return node; }
    uint32_t nidx = popcnt32(nd->node_map & (bit - 1u));
    bool child_in = false;
    flick_header_t *next_child = hamt_remove_node(
        node_children(nd)[nidx], shift + 5u, hash, kk, kb, ef, tok, removed, &child_in
    );
    if (!*removed || child_in) { *inplace = child_in; return node; }
    if (next_child == NULL) {
        if (nd->data_count == 0u && nd->node_count == 1u) { return NULL; }
        if (node_wr(nd, tok)) {
            flick_header_t **ch = node_children(nd);
            flick_header_t *old = ch[nidx];
            for (uint32_t j = nidx; j + 1u < nd->node_count; ++j) { ch[j] = ch[j + 1u]; }
            nd->node_count -= 1u; nd->node_map &= ~bit;
            flick_rc_release(old); flick_coll_stat_in_place(); *inplace = true;
            return node;
        }
        if (tok != 0u) { flick_coll_stat_copied(); }
        flick_hamt_node_t *c = flick_hamt_alloc_node(
            nd->data_map, nd->node_map & ~bit, cap_for(nd->data_count, tok), cap_for(nd->node_count - 1u, tok), tok
        );
        if (c == NULL) { return node; }
        copy_entries_skip(node_entries(c), node_entries(nd), nd->data_count, UINT32_MAX);
        c->data_count = nd->data_count;
        copy_children_skip(node_children(c), node_children(nd), nd->node_count, nidx);
        c->node_count = (uint16_t)(nd->node_count - 1u);
        return &c->header;
    }
    return flick_hamt_node_replace_child(nd, nidx, next_child, tok, inplace);
}

flick_hamt_t *flick_hamt_remove_raw(const flick_hamt_t *m, uint32_t kk, uint64_t kb) {
    if (m == NULL) { return NULL; }
    bool removed = false, inplace = false;
    flick_header_t *next = hamt_remove_node(
        m->root, 0u, hamt_hash_raw(kk, kb, NULL), kk, kb, NULL, 0u, &removed, &inplace
    );
    if (!removed) { return (flick_hamt_t *)flick_rc_retain((flick_header_t *)(uintptr_t)m); }
    return flick_hamt_alloc_root(next, m->size - 1u, m->is_set);
}

flick_hamt_t *flick_hamt_remove(const flick_hamt_t *m, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef) {
    if (m == NULL) { return NULL; }
    uint32_t kk = (uint32_t)k.kind; uint64_t kb = flick_val_to_raw_bits(k);
    bool removed = false, inplace = false;
    flick_header_t *next = hamt_remove_node(
        m->root, 0u, hamt_hash_raw(kk, kb, hf), kk, kb, ef, 0u, &removed, &inplace
    );
    if (!removed) { return (flick_hamt_t *)flick_rc_retain((flick_header_t *)(uintptr_t)m); }
    return flick_hamt_alloc_root(next, m->size - 1u, m->is_set);
}

int32_t flick_hamt_remove_transient_raw(flick_hamt_transient_t *h, uint32_t kk, uint64_t kb) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return 0; }
    bool removed = false, inplace = false;
    flick_header_t *next = hamt_remove_node(
        h->root, 0u, hamt_hash_raw(kk, kb, NULL), kk, kb, NULL, h->token, &removed, &inplace
    );
    if (removed) {
        if (!inplace) { flick_header_t *old = h->root; h->root = next; flick_rc_release(old); }
        h->size -= 1u;
    }
    return 1;
}

bool flick_hamt_remove_transient(flick_hamt_transient_t *h, flick_val_t k, flick_hash_fn hf, flick_eq_fn ef) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return false; }
    uint32_t kk = (uint32_t)k.kind; uint64_t kb = flick_val_to_raw_bits(k);
    bool removed = false, inplace = false;
    flick_header_t *next = hamt_remove_node(
        h->root, 0u, hamt_hash_raw(kk, kb, hf), kk, kb, ef, h->token, &removed, &inplace
    );
    if (removed) {
        if (!inplace) { flick_header_t *old = h->root; h->root = next; flick_rc_release(old); }
        h->size -= 1u;
    }
    return true;
}
