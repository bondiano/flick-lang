/*
 * Freestanding C99 Persistent + Bounded Edit-Token Transient `Trie` (UTF-16 TST) (#2563).
 *
 * Strictly freestanding C99 (zero libc/malloc/OS calls; 0 Wasm imports).
 */
#include "collections_trie_internal.h"

static void drop_trie_node(flick_header_t *hdr) {
    flick_trie_node_t *n = (flick_trie_node_t *)hdr;
    if (n->has_entry != 0u) {
        trie_node_release_val(n);
        n->has_entry = 0u;
    }
    flick_rc_release(n->left != NULL ? &n->left->header : NULL);
    flick_rc_release(n->mid != NULL ? &n->mid->header : NULL);
    flick_rc_release(n->right != NULL ? &n->right->header : NULL);
    n->left = NULL;
    n->mid = NULL;
    n->right = NULL;
    flick_coll_stat_node_free();
}

static void drop_trie(flick_header_t *hdr) {
    flick_trie_t *t = (flick_trie_t *)hdr;
    if (t->has_blank != 0u) {
        flick_val_release(t->blank);
        t->has_blank = 0u;
    }
    flick_trie_node_t *root = t->root;
    t->root = NULL;
    flick_rc_release(root != NULL ? &root->header : NULL);
}

static void drop_trie_transient(flick_header_t *hdr) {
    flick_trie_abort((flick_trie_transient_t *)hdr);
}

flick_trie_node_t *flick_trie_alloc_node_internal(uint16_t code, uint64_t token) {
    uint32_t bytes = (uint32_t)sizeof(flick_trie_node_t);
    flick_trie_node_t *n = (flick_trie_node_t *)flick_rc_alloc(
        bytes, FLICK_TAG_TRIE_NODE, drop_trie_node
    );
    if (n == NULL) { return NULL; }
    n->edit_token = (uint32_t)token;
    n->code = code;
    n->has_entry = 0u;
    n->val_kind = (uint8_t)FLICK_VAL_UNIT;
    n->entry_bits = 0u;
    n->left = NULL;
    n->mid = NULL;
    n->right = NULL;
    flick_coll_stat_node_alloc(bytes);
    return n;
}

static flick_trie_node_t *alloc_trie_node(uint16_t code, uint64_t token) {
    return flick_trie_alloc_node_internal(code, token);
}

static flick_trie_node_t *clone_trie_node(const flick_trie_node_t *src, uint64_t token) {
    flick_trie_node_t *n = alloc_trie_node(src->code, token);
    if (n == NULL) { return NULL; }
    if (token != 0u) { flick_coll_stat_copied(); }
    n->has_entry = src->has_entry;
    if (src->has_entry != 0u) {
        n->val_kind = src->val_kind;
        n->entry_bits = src->entry_bits;
        trie_node_retain_val_raw(src->val_kind, src->entry_bits);
    }
    if (src->left != NULL) { n->left = (flick_trie_node_t *)flick_rc_retain(&src->left->header); }
    if (src->mid != NULL) { n->mid = (flick_trie_node_t *)flick_rc_retain(&src->mid->header); }
    if (src->right != NULL) { n->right = (flick_trie_node_t *)flick_rc_retain(&src->right->header); }
    return n;
}

static bool trie_node_writable(const flick_trie_node_t *n, uint64_t token) {
    return n != NULL && token != 0u && n->header.rc == 1u && n->edit_token == (uint32_t)token;
}

static bool trie_node_empty(const flick_trie_node_t *n) {
    return n->has_entry == 0u && n->left == NULL && n->mid == NULL && n->right == NULL;
}

static flick_trie_node_t *trie_put_new(
    const flick_utf16_t *key, uint32_t at, uint32_t len, flick_val_t val, uint64_t token
) {
    flick_trie_node_t *head = NULL;
    flick_trie_node_t *tail = NULL;
    const uint16_t *units = key->units;
    for (uint32_t i = at; i < len; ++i) {
        flick_trie_node_t *n = alloc_trie_node(units[i], token);
        if (n == NULL) {
            flick_rc_release(head != NULL ? &head->header : NULL);
            return NULL;
        }
        if (head == NULL) { head = n; } else { tail->mid = n; }
        tail = n;
    }
    if (tail != NULL) {
        tail->has_entry = 1u;
        trie_node_set_val(tail, flick_val_retain(val));
    }
    return head;
}

static flick_trie_node_t *replace_child(
    flick_trie_node_t *node, uint32_t side, flick_trie_node_t *next_child,
    uint64_t token, bool prune, bool *inplace_out
) {
    if (trie_node_writable(node, token)) {
        flick_trie_node_t **slot = side == 0u ? &node->left : (side == 1u ? &node->mid : &node->right);
        flick_trie_node_t *old = *slot;
        *slot = next_child;
        flick_rc_release(old != NULL ? &old->header : NULL);
        flick_coll_stat_in_place();
        if (prune && trie_node_empty(node)) { return NULL; }
        *inplace_out = true;
        return node;
    }
    flick_trie_node_t *copy = clone_trie_node(node, token);
    if (copy == NULL) {
        flick_rc_release(next_child != NULL ? &next_child->header : NULL);
        return NULL;
    }
    flick_trie_node_t **slot = side == 0u ? &copy->left : (side == 1u ? &copy->mid : &copy->right);
    flick_rc_release(*slot != NULL ? &(*slot)->header : NULL);
    *slot = next_child;
    if (prune && trie_node_empty(copy)) {
        flick_rc_release(&copy->header);
        return NULL;
    }
    return copy;
}

static flick_trie_node_t *trie_insert_node(
    flick_trie_node_t *node, const flick_utf16_t *key, uint32_t at, uint32_t len,
    flick_val_t val, uint64_t token, bool *added_out, bool *inplace_out
) {
    *added_out = false;
    *inplace_out = false;
    if (node == NULL) {
        *added_out = true;
        return trie_put_new(key, at, len, val, token);
    }
    uint16_t code = key->units[at];
    if (code != node->code) {
        uint32_t side = code < node->code ? 0u : 2u;
        flick_trie_node_t *child = side == 0u ? node->left : node->right;
        bool child_in = false;
        flick_trie_node_t *nc = trie_insert_node(
            child, key, at, len, val, token, added_out, &child_in
        );
        if (child_in) { *inplace_out = true; return node; }
        return replace_child(node, side, nc, token, false, inplace_out);
    }
    if (at + 1u == len) {
        *added_out = (node->has_entry == 0u);
        if (trie_node_writable(node, token)) {
            flick_val_t old = trie_node_get_val(node);
            uint8_t had = node->has_entry;
            node->has_entry = 1u;
            trie_node_set_val(node, flick_val_retain(val));
            if (had != 0u) { flick_val_release(old); }
            flick_coll_stat_in_place();
            *inplace_out = true;
            return node;
        }
        flick_trie_node_t *copy = clone_trie_node(node, token);
        if (copy == NULL) { return NULL; }
        if (copy->has_entry != 0u) { trie_node_release_val(copy); }
        copy->has_entry = 1u;
        trie_node_set_val(copy, flick_val_retain(val));
        return copy;
    }
    bool child_in = false;
    flick_trie_node_t *nm = trie_insert_node(
        node->mid, key, at + 1u, len, val, token, added_out, &child_in
    );
    if (child_in) { *inplace_out = true; return node; }
    return replace_child(node, 1u, nm, token, false, inplace_out);
}

static flick_trie_node_t *trie_remove_node(
    flick_trie_node_t *node, const flick_utf16_t *key, uint32_t at, uint32_t len,
    uint64_t token, bool *removed_out, bool *inplace_out
) {
    *removed_out = false;
    *inplace_out = false;
    if (node == NULL) { return NULL; }
    uint16_t code = key->units[at];
    if (code != node->code) {
        uint32_t side = code < node->code ? 0u : 2u;
        flick_trie_node_t *child = side == 0u ? node->left : node->right;
        bool child_in = false;
        flick_trie_node_t *nc = trie_remove_node(
            child, key, at, len, token, removed_out, &child_in
        );
        if (!*removed_out || child_in) { *inplace_out = child_in; return node; }
        return replace_child(node, side, nc, token, true, inplace_out);
    }
    if (at + 1u == len) {
        if (node->has_entry == 0u) { return node; }
        *removed_out = true;
        if (trie_node_writable(node, token)) {
            trie_node_release_val(node);
            node->has_entry = 0u;
            flick_coll_stat_in_place();
            if (trie_node_empty(node)) { return NULL; }
            *inplace_out = true;
            return node;
        }
        flick_trie_node_t *copy = clone_trie_node(node, token);
        if (copy == NULL) { return node; }
        if (copy->has_entry != 0u) {
            trie_node_release_val(copy);
            copy->has_entry = 0u;
        }
        if (trie_node_empty(copy)) {
            flick_rc_release(&copy->header);
            return NULL;
        }
        return copy;
    }
    bool child_in = false;
    flick_trie_node_t *nm = trie_remove_node(
        node->mid, key, at + 1u, len, token, removed_out, &child_in
    );
    if (!*removed_out || child_in) { *inplace_out = child_in; return node; }
    return replace_child(node, 1u, nm, token, true, inplace_out);
}

static bool trie_lookup(
    const flick_trie_node_t *root, uint32_t has_blank, flick_val_t blank,
    const flick_utf16_t *key, flick_val_t *out_val
) {
    uint32_t len = key != NULL ? key->len : 0u;
    if (len == 0u) {
        if (has_blank == 0u) { return false; }
        if (out_val != NULL) { *out_val = flick_val_retain(blank); }
        return true;
    }
    const uint16_t *units = key->units;
    const flick_trie_node_t *cur = root;
    uint32_t at = 0u;
    while (cur != NULL) {
        uint16_t c = units[at];
        if (c < cur->code) { cur = cur->left; }
        else if (c > cur->code) { cur = cur->right; }
        else if (at + 1u == len) {
            if (cur->has_entry == 0u) { return false; }
            if (out_val != NULL) { *out_val = flick_val_retain(trie_node_get_val(cur)); }
            return true;
        } else { at += 1u; cur = cur->mid; }
    }
    return false;
}

flick_trie_t *flick_trie_alloc_internal(
    flick_trie_node_t *root, uint32_t has_blank, flick_val_t blank, uint32_t count
) {
    flick_trie_t *t = (flick_trie_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_trie_t), FLICK_TAG_TRIE, drop_trie
    );
    if (t == NULL) {
        flick_rc_release(root != NULL ? &root->header : NULL);
        if (has_blank != 0u) { flick_val_release(blank); }
        return NULL;
    }
    t->root = root;
    t->has_blank = has_blank;
    t->blank = has_blank != 0u ? blank : flick_val_unit();
    t->count = count;
    return t;
}

static flick_trie_t *alloc_trie(
    flick_trie_node_t *root, uint32_t has_blank, flick_val_t blank, uint32_t count
) {
    return flick_trie_alloc_internal(root, has_blank, blank, count);
}

flick_trie_t *flick_trie_empty(void) { return alloc_trie(NULL, 0u, flick_val_unit(), 0u); }
uint32_t flick_trie_size(const flick_trie_t *trie) { return trie != NULL ? trie->count : 0u; }

bool flick_trie_get(const flick_trie_t *trie, const flick_utf16_t *key, flick_val_t *out) {
    return trie != NULL && trie_lookup(trie->root, trie->has_blank, trie->blank, key, out);
}

bool flick_trie_has(const flick_trie_t *trie, const flick_utf16_t *key) {
    return trie != NULL && trie_lookup(trie->root, trie->has_blank, trie->blank, key, NULL);
}

flick_trie_t *flick_trie_insert(
    const flick_trie_t *trie, const flick_utf16_t *key, flick_val_t val
) {
    if (trie == NULL) { return NULL; }
    uint32_t len = flick_utf16_len(key);
    if (len == 0u) {
        flick_trie_node_t *r = trie->root != NULL
            ? (flick_trie_node_t *)flick_rc_retain(&trie->root->header) : NULL;
        return alloc_trie(
            r, 1u, flick_val_retain(val), trie->count + (trie->has_blank == 0u ? 1u : 0u)
        );
    }
    bool added = false, inplace = false;
    flick_trie_node_t *next = trie_insert_node(
        trie->root, key, 0u, len, val, 0u, &added, &inplace
    );
    flick_val_t b = trie->has_blank != 0u ? flick_val_retain(trie->blank) : flick_val_unit();
    return alloc_trie(next, trie->has_blank, b, trie->count + (added ? 1u : 0u));
}

flick_trie_t *flick_trie_remove(const flick_trie_t *trie, const flick_utf16_t *key) {
    if (trie == NULL) { return NULL; }
    uint32_t len = flick_utf16_len(key);
    if (len == 0u) {
        if (trie->has_blank == 0u) {
            return (flick_trie_t *)flick_rc_retain((flick_header_t *)(uintptr_t)trie);
        }
        flick_trie_node_t *r = trie->root != NULL
            ? (flick_trie_node_t *)flick_rc_retain(&trie->root->header) : NULL;
        return alloc_trie(r, 0u, flick_val_unit(), trie->count - 1u);
    }
    bool removed = false, inplace = false;
    flick_trie_node_t *next = trie_remove_node(
        trie->root, key, 0u, len, 0u, &removed, &inplace
    );
    if (!removed) { return (flick_trie_t *)flick_rc_retain((flick_header_t *)(uintptr_t)trie); }
    flick_val_t b = trie->has_blank != 0u ? flick_val_retain(trie->blank) : flick_val_unit();
    return alloc_trie(next, trie->has_blank, b, trie->count - 1u);
}

flick_trie_transient_t *flick_trie_begin_transient(const flick_trie_t *trie) {
    if (trie == NULL) { return NULL; }
    flick_trie_transient_t *h = (flick_trie_transient_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_trie_transient_t), FLICK_TAG_TRIE_TRANSIENT, drop_trie_transient
    );
    if (h == NULL) { return NULL; }
    h->token = flick_coll_next_edit_token();
    h->root = trie->root != NULL
        ? (flick_trie_node_t *)flick_rc_retain(&trie->root->header) : NULL;
    h->has_blank = trie->has_blank;
    h->blank = trie->has_blank != 0u ? flick_val_retain(trie->blank) : flick_val_unit();
    h->count = trie->count;
    h->frozen = 0u;
    h->pad = 0u;
    flick_coll_stat_session();
    return h;
}

bool flick_trie_insert_transient(
    flick_trie_transient_t *handle, const flick_utf16_t *key, flick_val_t val
) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return false; }
    uint32_t len = flick_utf16_len(key);
    if (len == 0u) {
        if (handle->has_blank != 0u) { flick_val_release(handle->blank); }
        else { handle->count += 1u; }
        handle->has_blank = 1u;
        handle->blank = flick_val_retain(val);
        flick_coll_stat_in_place();
        return true;
    }
    flick_trie_node_t **slot = &handle->root;
    const uint16_t *units = key->units;
    uint32_t at = 0u;
    uint64_t tok = handle->token;
    for (;;) {
        flick_trie_node_t *n = *slot;
        if (n == NULL) {
            flick_trie_node_t *chain = trie_put_new(key, at, len, val, tok);
            if (chain == NULL) { return false; }
            *slot = chain;
            handle->count += 1u;
            return true;
        }
        if (!trie_node_writable(n, tok)) {
            flick_trie_node_t *copy = clone_trie_node(n, tok);
            if (copy == NULL) { return false; }
            *slot = copy;
            flick_rc_release(&n->header);
            n = copy;
        }
        uint16_t code = units[at];
        if (code < n->code) {
            slot = &n->left;
        } else if (code > n->code) {
            slot = &n->right;
        } else if (at + 1u == len) {
            if (n->has_entry == 0u) {
                handle->count += 1u;
                n->has_entry = 1u;
                trie_node_set_val(n, flick_val_retain(val));
            } else {
                flick_val_t old = trie_node_get_val(n);
                trie_node_set_val(n, flick_val_retain(val));
                flick_val_release(old);
            }
            flick_coll_stat_in_place();
            return true;
        } else {
            at += 1u;
            slot = &n->mid;
        }
    }
}

bool flick_trie_remove_transient(flick_trie_transient_t *handle, const flick_utf16_t *key) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return false; }
    uint32_t len = flick_utf16_len(key);
    if (len == 0u) {
        if (handle->has_blank != 0u) {
            flick_val_release(handle->blank);
            handle->blank = flick_val_unit();
            handle->has_blank = 0u;
            handle->count -= 1u;
            flick_coll_stat_in_place();
        }
        return true;
    }
    bool removed = false, inplace = false;
    flick_trie_node_t *next = trie_remove_node(
        handle->root, key, 0u, len, handle->token, &removed, &inplace
    );
    if (removed) {
        if (!inplace) {
            flick_trie_node_t *old = handle->root;
            handle->root = next;
            flick_rc_release(old != NULL ? &old->header : NULL);
        }
        handle->count -= 1u;
    }
    return true;
}

bool flick_trie_get_transient(
    const flick_trie_transient_t *handle, const flick_utf16_t *key, flick_val_t *out_val
) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return false; }
    return trie_lookup(handle->root, handle->has_blank, handle->blank, key, out_val);
}

flick_trie_t *flick_trie_freeze(flick_trie_transient_t *handle) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return NULL; }
    flick_trie_node_t *root = handle->root;
    uint32_t hb = handle->has_blank;
    flick_val_t blank = handle->blank;
    uint32_t count = handle->count;
    handle->root = NULL;
    handle->has_blank = 0u;
    handle->blank = flick_val_unit();
    handle->count = 0u;
    handle->token = 0u;
    handle->frozen = 1u;
    return alloc_trie(root, hb, blank, count);
}

void flick_trie_abort(flick_trie_transient_t *handle) {
    if (handle == NULL) { return; }
    flick_trie_node_t *root = handle->root;
    uint32_t hb = handle->has_blank;
    flick_val_t blank = handle->blank;
    handle->root = NULL;
    handle->has_blank = 0u;
    handle->blank = flick_val_unit();
    handle->count = 0u;
    handle->token = 0u;
    handle->frozen = 1u;
    if (hb != 0u) { flick_val_release(blank); }
    flick_rc_release(root != NULL ? &root->header : NULL);
}
