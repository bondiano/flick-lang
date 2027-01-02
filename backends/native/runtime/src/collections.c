/* Freestanding C99 Persistent + Transient 32-way CHAMP HAMT (`HashMap`/`HashSet`) (#2563, #2540). */
#include "collections_hamt_internal.h"

static void drop_hamt_leaf(flick_header_t *hdr) {
    flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)hdr;
    for (uint32_t i = 0u; i < leaf->count; ++i) { kv_release(&leaf->entries[i]); }
    leaf->count = 0u;
    flick_coll_stat_node_free();
}

static void drop_hamt_node(flick_header_t *hdr) {
    flick_hamt_node_t *nd = (flick_hamt_node_t *)hdr;
    flick_hamt_kv_t *ents = node_entries(nd);
    flick_header_t **ch = node_children(nd);
    for (uint32_t i = 0u; i < nd->data_count; ++i) { kv_release(&ents[i]); }
    for (uint32_t i = 0u; i < nd->node_count; ++i) { flick_rc_release(ch[i]); }
    nd->data_count = 0u; nd->node_count = 0u;
    flick_coll_stat_node_free();
}

static void drop_hamt(flick_header_t *hdr) {
    flick_hamt_t *m = (flick_hamt_t *)hdr;
    flick_header_t *root = m->root; m->root = NULL;
    flick_rc_release(root);
}

static void drop_hamt_transient(flick_header_t *hdr) { flick_hamt_abort((flick_hamt_transient_t *)hdr); }

flick_hamt_leaf_t *flick_hamt_alloc_leaf(uint32_t hash, uint32_t cap, uint64_t tok) {
    if (cap < 1u) { cap = 1u; }
    uint32_t sz = (uint32_t)(sizeof(flick_hamt_leaf_t) + (size_t)(cap - 1u) * sizeof(flick_hamt_kv_t));
    flick_hamt_leaf_t *l = (flick_hamt_leaf_t *)flick_rc_alloc(sz, FLICK_TAG_HAMT_LEAF, drop_hamt_leaf);
    if (l == NULL) { return NULL; }
    l->edit_token = tok; l->hash = hash; l->count = 0u; l->cap = cap; l->pad = 0u;
    flick_coll_stat_node_alloc(sz);
    return l;
}

flick_hamt_node_t *flick_hamt_alloc_node(uint32_t dm, uint32_t nm, uint16_t dc, uint16_t nc, uint64_t tok) {
    size_t sz = node_hdr_bytes() + (size_t)dc * sizeof(flick_hamt_kv_t) + (size_t)nc * sizeof(flick_header_t *);
    flick_hamt_node_t *nd = (flick_hamt_node_t *)flick_rc_alloc((uint32_t)sz, FLICK_TAG_HAMT_BRANCH, drop_hamt_node);
    if (nd == NULL) { return NULL; }
    nd->edit_token = tok; nd->data_map = dm; nd->node_map = nm;
    nd->data_count = 0u; nd->data_cap = dc; nd->node_count = 0u; nd->node_cap = nc;
    flick_coll_stat_node_alloc((uint32_t)sz);
    return nd;
}

flick_hamt_t *flick_hamt_alloc_root(flick_header_t *root, uint32_t size, uint32_t is_set) {
    flick_hamt_t *m = (flick_hamt_t *)flick_rc_alloc((uint32_t)sizeof(flick_hamt_t), FLICK_TAG_HAMT, drop_hamt);
    if (m == NULL) { flick_rc_release(root); return NULL; }
    m->root = root; m->size = size; m->is_set = is_set;
    return m;
}

flick_header_t *flick_hamt_node_replace_child(
    flick_hamt_node_t *nd, uint32_t nidx, flick_header_t *next_child, uint64_t tok, bool *inplace
) {
    if (node_wr(nd, tok)) {
        flick_header_t **ch = node_children(nd);
        flick_header_t *old = ch[nidx];
        ch[nidx] = next_child;
        flick_rc_release(old);
        flick_coll_stat_in_place(); *inplace = true;
        return &nd->header;
    }
    if (tok != 0u) { flick_coll_stat_copied(); }
    flick_hamt_node_t *c = flick_hamt_alloc_node(
        nd->data_map, nd->node_map, cap_for(nd->data_count, tok), cap_for(nd->node_count, tok), tok
    );
    if (c == NULL) { flick_rc_release(next_child); return NULL; }
    copy_entries_skip(node_entries(c), node_entries(nd), nd->data_count, UINT32_MAX);
    c->data_count = nd->data_count;
    flick_header_t **sc = node_children(nd), **dc = node_children(c);
    for (uint32_t i = 0u; i < nd->node_count; ++i) {
        dc[i] = (i == nidx) ? next_child : flick_rc_retain(sc[i]);
    }
    c->node_count = nd->node_count;
    return &c->header;
}

static flick_header_t *split_two_kvs(
    uint32_t shift, const flick_hamt_kv_t *ex, uint32_t h2,
    uint32_t kk, uint64_t kb, uint32_t vk, uint64_t vb, uint64_t tok
) {
    if (ex->hash == h2 || shift >= 32u) {
        flick_hamt_leaf_t *l = flick_hamt_alloc_leaf(h2, tok != 0u ? 4u : 2u, tok);
        if (l == NULL) { return NULL; }
        l->entries[0] = kv_clone(ex);
        l->entries[1] = kv_make_raw(h2, kk, kb, vk, vb);
        l->count = 2u;
        return &l->header;
    }
    uint32_t f1 = (ex->hash >> shift) & 31u, f2 = (h2 >> shift) & 31u;
    if (f1 == f2) {
        flick_header_t *sub = split_two_kvs(shift + 5u, ex, h2, kk, kb, vk, vb, tok);
        if (sub == NULL) { return NULL; }
        flick_hamt_node_t *nd = flick_hamt_alloc_node(0u, 1u << f1, 0u, cap_for(1u, tok), tok);
        if (nd == NULL) { flick_rc_release(sub); return NULL; }
        node_children(nd)[0] = sub; nd->node_count = 1u;
        return &nd->header;
    }
    flick_hamt_node_t *nd = flick_hamt_alloc_node((1u << f1) | (1u << f2), 0u, cap_for(2u, tok), 0u, tok);
    if (nd == NULL) { return NULL; }
    flick_hamt_kv_t *ents = node_entries(nd);
    ents[f1 < f2 ? 0u : 1u] = kv_clone(ex);
    ents[f1 < f2 ? 1u : 0u] = kv_make_raw(h2, kk, kb, vk, vb);
    nd->data_count = 2u;
    return &nd->header;
}

static flick_header_t *split_leaf_and_kv(
    uint32_t shift, flick_header_t *leaf_hdr, uint32_t h1,
    uint32_t h2, uint32_t kk, uint64_t kb, uint32_t vk, uint64_t vb, uint64_t tok
) {
    uint32_t f1 = (h1 >> shift) & 31u, f2 = (h2 >> shift) & 31u;
    if (f1 == f2) {
        flick_header_t *sub = split_leaf_and_kv(shift + 5u, leaf_hdr, h1, h2, kk, kb, vk, vb, tok);
        if (sub == NULL) { return NULL; }
        flick_hamt_node_t *nd = flick_hamt_alloc_node(0u, 1u << f1, 0u, cap_for(1u, tok), tok);
        if (nd == NULL) { flick_rc_release(sub); return NULL; }
        node_children(nd)[0] = sub; nd->node_count = 1u;
        return &nd->header;
    }
    flick_hamt_node_t *nd = flick_hamt_alloc_node(1u << f2, 1u << f1, cap_for(1u, tok), cap_for(1u, tok), tok);
    if (nd == NULL) { return NULL; }
    node_entries(nd)[0] = kv_make_raw(h2, kk, kb, vk, vb); nd->data_count = 1u;
    node_children(nd)[0] = flick_rc_retain(leaf_hdr); nd->node_count = 1u;
    return &nd->header;
}

static flick_header_t *hamt_insert_node(
    flick_header_t *node, uint32_t shift, uint32_t hash,
    uint32_t kk, uint64_t kb, uint32_t vk, uint64_t vb,
    flick_eq_fn ef, bool keep_ex, uint64_t tok, bool *added, bool *inplace
) {
    *added = false; *inplace = false;
    if (node == NULL) {
        uint32_t bit = 1u << ((hash >> shift) & 31u);
        flick_hamt_node_t *nd = flick_hamt_alloc_node(bit, 0u, cap_for(1u, tok), 0u, tok);
        if (nd == NULL) { return NULL; }
        node_entries(nd)[0] = kv_make_raw(hash, kk, kb, vk, vb);
        nd->data_count = 1u; *added = true;
        return &nd->header;
    }
    if (node->tag == FLICK_TAG_HAMT_LEAF) {
        flick_hamt_leaf_t *l = (flick_hamt_leaf_t *)node;
        if (l->hash != hash) {
            *added = true;
            return split_leaf_and_kv(shift, node, l->hash, hash, kk, kb, vk, vb, tok);
        }
        bool wr = leaf_wr(l, tok);
        for (uint32_t i = 0u; i < l->count; ++i) {
            if (!kv_eq_raw(&l->entries[i], kk, kb, ef)) { continue; }
            if (keep_ex) { *inplace = true; return node; }
            if (wr) {
                flick_hamt_kv_t old = l->entries[i];
                l->entries[i] = kv_make_raw(hash, kk, kb, vk, vb);
                kv_release(&old); flick_coll_stat_in_place(); *inplace = true;
                return node;
            }
            if (tok != 0u) { flick_coll_stat_copied(); }
            flick_hamt_leaf_t *c = flick_hamt_alloc_leaf(hash, l->count, tok);
            if (c == NULL) { return NULL; }
            for (uint32_t j = 0u; j < l->count; ++j) {
                c->entries[j] = (j == i) ? kv_make_raw(hash, kk, kb, vk, vb) : kv_clone(&l->entries[j]);
            }
            c->count = l->count;
            return &c->header;
        }
        *added = true;
        if (wr && l->count < l->cap) {
            l->entries[l->count++] = kv_make_raw(hash, kk, kb, vk, vb);
            flick_coll_stat_in_place(); *inplace = true;
            return node;
        }
        if (wr) { flick_coll_stat_in_place(); } else if (tok != 0u) { flick_coll_stat_copied(); }
        uint32_t ncap = tok != 0u ? (l->cap < 4u ? 4u : l->cap * 2u) : (l->count + 1u);
        if (ncap <= l->count) { ncap = l->count + 1u; }
        flick_hamt_leaf_t *c = flick_hamt_alloc_leaf(hash, ncap, tok);
        if (c == NULL) { return NULL; }
        copy_entries_skip(c->entries, l->entries, l->count, UINT32_MAX);
        c->entries[l->count] = kv_make_raw(hash, kk, kb, vk, vb);
        c->count = l->count + 1u;
        return &c->header;
    }

    flick_hamt_node_t *nd = (flick_hamt_node_t *)node;
    uint32_t bit = 1u << ((hash >> shift) & 31u);
    bool wr = node_wr(nd, tok);

    if ((nd->data_map & bit) != 0u) {
        uint32_t didx = popcnt32(nd->data_map & (bit - 1u));
        flick_hamt_kv_t *ents = node_entries(nd);
        if (ents[didx].hash == hash && kv_eq_raw(&ents[didx], kk, kb, ef)) {
            if (keep_ex) { *inplace = true; return node; }
            if (wr) {
                flick_hamt_kv_t old = ents[didx];
                ents[didx] = kv_make_raw(hash, kk, kb, vk, vb);
                kv_release(&old); flick_coll_stat_in_place(); *inplace = true;
                return node;
            }
            if (tok != 0u) { flick_coll_stat_copied(); }
            flick_hamt_node_t *c = flick_hamt_alloc_node(
                nd->data_map, nd->node_map, cap_for(nd->data_count, tok), cap_for(nd->node_count, tok), tok
            );
            if (c == NULL) { return NULL; }
            flick_hamt_kv_t *de = node_entries(c);
            for (uint32_t i = 0u; i < nd->data_count; ++i) {
                de[i] = (i == didx) ? kv_make_raw(hash, kk, kb, vk, vb) : kv_clone(&ents[i]);
            }
            c->data_count = nd->data_count;
            copy_children_skip(node_children(c), node_children(nd), nd->node_count, UINT32_MAX);
            c->node_count = nd->node_count;
            return &c->header;
        }
        flick_header_t *sub = split_two_kvs(shift + 5u, &ents[didx], hash, kk, kb, vk, vb, tok);
        if (sub == NULL) { return NULL; }
        *added = true;
        uint32_t nidx = popcnt32(nd->node_map & (bit - 1u));
        if (wr && nd->node_count < nd->node_cap) {
            kv_release(&ents[didx]);
            for (uint32_t j = didx; j + 1u < nd->data_count; ++j) { ents[j] = ents[j + 1u]; }
            nd->data_count -= 1u; nd->data_map &= ~bit;
            flick_header_t **ch = node_children(nd);
            for (uint32_t j = nd->node_count; j > nidx; --j) { ch[j] = ch[j - 1u]; }
            ch[nidx] = sub; nd->node_count += 1u; nd->node_map |= bit;
            flick_coll_stat_in_place(); *inplace = true;
            return node;
        }
        if (wr) { flick_coll_stat_in_place(); } else if (tok != 0u) { flick_coll_stat_copied(); }
        flick_hamt_node_t *c = flick_hamt_alloc_node(
            nd->data_map & ~bit, nd->node_map | bit,
            cap_for(nd->data_count - 1u, tok), cap_for(nd->node_count + 1u, tok), tok
        );
        if (c == NULL) { flick_rc_release(sub); return NULL; }
        copy_entries_skip(node_entries(c), ents, nd->data_count, didx);
        c->data_count = (uint16_t)(nd->data_count - 1u);
        flick_header_t **sc = node_children(nd), **dc = node_children(c);
        for (uint32_t i = 0u; i < nidx; ++i) { dc[i] = flick_rc_retain(sc[i]); }
        dc[nidx] = sub;
        for (uint32_t i = nidx; i < nd->node_count; ++i) { dc[i + 1u] = flick_rc_retain(sc[i]); }
        c->node_count = (uint16_t)(nd->node_count + 1u);
        return &c->header;
    }

    if ((nd->node_map & bit) != 0u) {
        uint32_t nidx = popcnt32(nd->node_map & (bit - 1u));
        bool child_in = false;
        flick_header_t *next_child = hamt_insert_node(
            node_children(nd)[nidx], shift + 5u, hash, kk, kb, vk, vb, ef, keep_ex, tok, added, &child_in
        );
        if (next_child == NULL) { return NULL; }
        if (child_in) { *inplace = true; return node; }
        return flick_hamt_node_replace_child(nd, nidx, next_child, tok, inplace);
    }

    *added = true;
    uint32_t didx = popcnt32(nd->data_map & (bit - 1u));
    flick_hamt_kv_t *ents = node_entries(nd);
    if (wr && nd->data_count < nd->data_cap) {
        for (uint32_t j = nd->data_count; j > didx; --j) { ents[j] = ents[j - 1u]; }
        ents[didx] = kv_make_raw(hash, kk, kb, vk, vb);
        nd->data_count += 1u; nd->data_map |= bit;
        flick_coll_stat_in_place(); *inplace = true;
        return node;
    }
    if (wr) { flick_coll_stat_in_place(); } else if (tok != 0u) { flick_coll_stat_copied(); }
    flick_hamt_node_t *c = flick_hamt_alloc_node(
        nd->data_map | bit, nd->node_map, cap_for(nd->data_count + 1u, tok), cap_for(nd->node_count, tok), tok
    );
    if (c == NULL) { return NULL; }
    flick_hamt_kv_t *de = node_entries(c);
    for (uint32_t i = 0u; i < didx; ++i) { de[i] = kv_clone(&ents[i]); }
    de[didx] = kv_make_raw(hash, kk, kb, vk, vb);
    for (uint32_t i = didx; i < nd->data_count; ++i) { de[i + 1u] = kv_clone(&ents[i]); }
    c->data_count = (uint16_t)(nd->data_count + 1u);
    copy_children_skip(node_children(c), node_children(nd), nd->node_count, UINT32_MAX);
    c->node_count = nd->node_count;
    return &c->header;
}

flick_hamt_t *flick_hamt_empty(bool is_set) { return flick_hamt_alloc_root(NULL, 0u, is_set ? 1u : 0u); }
uint32_t flick_hamt_size(const flick_hamt_t *map) { return map != NULL ? map->size : 0u; }
flick_hamt_t *flick_hamt_empty_raw(int32_t is_set) { return flick_hamt_alloc_root(NULL, 0u, is_set != 0 ? 1u : 0u); }
int32_t flick_hamt_size_raw(const flick_hamt_t *map) { return map != NULL ? (int32_t)map->size : 0; }

flick_hamt_t *flick_hamt_insert_raw(const flick_hamt_t *m, uint32_t kk, uint64_t kb, uint32_t vk, uint64_t vb) {
    if (m == NULL) { return NULL; }
    bool added = false, inplace = false;
    flick_header_t *next = hamt_insert_node(
        m->root, 0u, hamt_hash_raw(kk, kb, NULL), kk, kb, vk, vb, NULL, m->is_set != 0u, 0u, &added, &inplace
    );
    if (inplace) { return (flick_hamt_t *)flick_rc_retain((flick_header_t *)(uintptr_t)m); }
    return flick_hamt_alloc_root(next, m->size + (added ? 1u : 0u), m->is_set);
}

flick_hamt_t *flick_hamt_insert(const flick_hamt_t *m, flick_val_t k, flick_val_t v, flick_hash_fn hf, flick_eq_fn ef) {
    if (m == NULL) { return NULL; }
    uint32_t kk = (uint32_t)k.kind, vk = (uint32_t)v.kind;
    uint64_t kb = flick_val_to_raw_bits(k), vb = flick_val_to_raw_bits(v);
    bool added = false, inplace = false;
    flick_header_t *next = hamt_insert_node(
        m->root, 0u, hamt_hash_raw(kk, kb, hf), kk, kb, vk, vb, ef, m->is_set != 0u, 0u, &added, &inplace
    );
    if (inplace) { return (flick_hamt_t *)flick_rc_retain((flick_header_t *)(uintptr_t)m); }
    return flick_hamt_alloc_root(next, m->size + (added ? 1u : 0u), m->is_set);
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

int32_t flick_hamt_insert_transient_raw(flick_hamt_transient_t *h, uint32_t kk, uint64_t kb, uint32_t vk, uint64_t vb) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return 0; }
    bool added = false, inplace = false;
    flick_header_t *next = hamt_insert_node(
        h->root, 0u, hamt_hash_raw(kk, kb, NULL), kk, kb, vk, vb, NULL, h->is_set != 0u, h->token, &added, &inplace
    );
    if (next == NULL && !inplace) { return 0; }
    if (!inplace) { flick_header_t *old = h->root; h->root = next; flick_rc_release(old); }
    if (added) { h->size += 1u; }
    return 1;
}

bool flick_hamt_insert_transient(flick_hamt_transient_t *h, flick_val_t k, flick_val_t v, flick_hash_fn hf, flick_eq_fn ef) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return false; }
    uint32_t kk = (uint32_t)k.kind, vk = (uint32_t)v.kind;
    uint64_t kb = flick_val_to_raw_bits(k), vb = flick_val_to_raw_bits(v);
    bool added = false, inplace = false;
    flick_header_t *next = hamt_insert_node(
        h->root, 0u, hamt_hash_raw(kk, kb, hf), kk, kb, vk, vb, ef, h->is_set != 0u, h->token, &added, &inplace
    );
    if (next == NULL && !inplace) { return false; }
    if (!inplace) { flick_header_t *old = h->root; h->root = next; flick_rc_release(old); }
    if (added) { h->size += 1u; }
    return true;
}

uint32_t flick_hamt_transient_size(const flick_hamt_transient_t *h) {
    return (h != NULL && h->frozen == 0u) ? h->size : 0u;
}

flick_hamt_t *flick_hamt_freeze(flick_hamt_transient_t *h) {
    if (h == NULL || h->frozen != 0u || h->token == 0u) { return NULL; }
    flick_header_t *root = h->root; uint32_t sz = h->size, is_set = h->is_set;
    h->root = NULL; h->size = 0u; h->token = 0u; h->frozen = 1u;
    return flick_hamt_alloc_root(root, sz, is_set);
}

void flick_hamt_abort(flick_hamt_transient_t *h) {
    if (h == NULL) { return; }
    flick_header_t *root = h->root;
    h->root = NULL; h->size = 0u; h->token = 0u; h->frozen = 1u;
    flick_rc_release(root);
}
