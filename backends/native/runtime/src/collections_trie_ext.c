/* Freestanding C99 extended `Trie` operations (`keys_with_prefix`,
 * `longest_prefix_of`, `remove_many`, `reduce`, `map`, `filter`) (#2563).
 *
 * Strictly freestanding C99 (zero libc/malloc/OS calls; 0 Wasm imports).
 */
#include "collections_trie_internal.h"
#include "flick_native_ext.h"

typedef struct trie_u16_buf {
    uint16_t stack[256];
    uint16_t *data;
    flick_header_t *heap_hdr;
    uint32_t cap;
} trie_u16_buf_t;

static void u16_buf_init(trie_u16_buf_t *b) {
    b->data = b->stack;
    b->heap_hdr = NULL;
    b->cap = 256u;
}

static void u16_buf_free(trie_u16_buf_t *b) {
    if (b->heap_hdr != NULL) {
        flick_rc_release(b->heap_hdr);
        b->heap_hdr = NULL;
        b->data = b->stack;
        b->cap = 256u;
    }
}

static bool u16_buf_ensure(trie_u16_buf_t *b, uint32_t need) {
    if (need <= b->cap) {
        return true;
    }
    uint32_t ncap = b->cap * 2u;
    while (ncap < need) {
        ncap *= 2u;
    }
    uint32_t bytes = (uint32_t)(sizeof(flick_header_t) + (size_t)ncap * sizeof(uint16_t));
    flick_header_t *hdr = flick_rc_alloc(bytes, FLICK_TAG_BOX, NULL);
    if (hdr == NULL) {
        return false;
    }
    uint16_t *dst = (uint16_t *)(hdr + 1);
    for (uint32_t i = 0u; i < b->cap; ++i) {
        dst[i] = b->data[i];
    }
    if (b->heap_hdr != NULL) {
        flick_rc_release(b->heap_hdr);
    }
    b->heap_hdr = hdr;
    b->data = dst;
    b->cap = ncap;
    return true;
}

typedef struct trie_ptr_vec {
    flick_array_t *arr;
    uint32_t len;
    uint32_t cap;
} trie_ptr_vec_t;

static bool ptr_vec_push(trie_ptr_vec_t *v, flick_utf16_t *s) {
    if (v->len >= v->cap) {
        uint32_t ncap = v->cap == 0u ? 16u : v->cap * 2u;
        flick_array_t *na = flick_array_new(
            ncap, ncap, (uint32_t)sizeof(void *), 1u, FLICK_TAG_LIST
        );
        if (na == NULL) {
            flick_rc_release(&s->header);
            return false;
        }
        void **dst = (void **)flick_array_data(na);
        if (v->arr != NULL) {
            void *const *src = (void *const *)flick_array_data(v->arr);
            for (uint32_t i = 0u; i < v->len; ++i) {
                dst[i] = src[i];
            }
            flick_array_set_len(v->arr, 0u);
            flick_rc_release((flick_header_t *)v->arr);
        }
        v->arr = na;
        v->cap = ncap;
    }
    void **dst = (void **)flick_array_data(v->arr);
    dst[v->len++] = s;
    return true;
}

static void collect_keys_dfs(
    const flick_trie_node_t *n, trie_u16_buf_t *buf, uint32_t depth, trie_ptr_vec_t *out
) {
    if (n == NULL) {
        return;
    }
    collect_keys_dfs(n->left, buf, depth, out);
    if (!u16_buf_ensure(buf, depth + 1u)) {
        return;
    }
    buf->data[depth] = n->code;
    if (n->has_entry != 0u) {
        flick_utf16_t *s = flick_utf16_from_units(buf->data, depth + 1u);
        if (s != NULL) {
            (void)ptr_vec_push(out, s);
        }
    }
    collect_keys_dfs(n->mid, buf, depth + 1u, out);
    collect_keys_dfs(n->right, buf, depth, out);
}

static int32_t count_entries_dfs(const flick_trie_node_t *n) {
    if (n == NULL) {
        return 0;
    }
    return count_entries_dfs(n->left)
        + (n->has_entry != 0u ? 1 : 0)
        + count_entries_dfs(n->mid)
        + count_entries_dfs(n->right);
}

int32_t flick_trie_count_with_prefix(const flick_trie_t *trie, const flick_utf16_t *prefix) {
    if (trie == NULL) {
        return 0;
    }
    uint32_t plen = prefix != NULL ? prefix->len : 0u;
    if (plen == 0u) {
        return (int32_t)trie->count;
    }
    const flick_trie_node_t *cur = trie->root;
    uint32_t at = 0u;
    const uint16_t *punits = prefix->units;
    while (cur != NULL) {
        uint16_t c = punits[at];
        if (c < cur->code) {
            cur = cur->left;
        } else if (c > cur->code) {
            cur = cur->right;
        } else if (at + 1u == plen) {
            return (cur->has_entry != 0u ? 1 : 0) + count_entries_dfs(cur->mid);
        } else {
            at += 1u;
            cur = cur->mid;
        }
    }
    return 0;
}

flick_array_t *flick_trie_keys_with_prefix(const flick_trie_t *trie, const flick_utf16_t *prefix) {
    trie_ptr_vec_t vec = { NULL, 0u, 0u };
    if (trie == NULL) {
        return flick_array_new(0u, 0u, (uint32_t)sizeof(void *), 1u, FLICK_TAG_LIST);
    }
    trie_u16_buf_t buf;
    u16_buf_init(&buf);
    uint32_t plen = prefix != NULL ? prefix->len : 0u;
    if (plen == 0u) {
        if (trie->has_blank != 0u) {
            flick_utf16_t *emp = flick_utf16_from_units(NULL, 0u);
            if (emp != NULL) {
                (void)ptr_vec_push(&vec, emp);
            }
        }
        collect_keys_dfs(trie->root, &buf, 0u, &vec);
    } else {
        const flick_trie_node_t *cur = trie->root;
        uint32_t at = 0u;
        const flick_trie_node_t *matched = NULL;
        const uint16_t *punits = prefix->units;
        while (cur != NULL) {
            uint16_t c = punits[at];
            if (c < cur->code) {
                cur = cur->left;
            } else if (c > cur->code) {
                cur = cur->right;
            } else if (at + 1u == plen) {
                matched = cur;
                break;
            } else {
                at += 1u;
                cur = cur->mid;
            }
        }
        if (matched != NULL && u16_buf_ensure(&buf, plen)) {
            for (uint32_t i = 0u; i < plen; ++i) {
                buf.data[i] = prefix->units[i];
            }
            if (matched->has_entry != 0u) {
                flick_utf16_t *s = flick_utf16_from_units(buf.data, plen);
                if (s != NULL) {
                    (void)ptr_vec_push(&vec, s);
                }
            }
            collect_keys_dfs(matched->mid, &buf, plen, &vec);
        }
    }
    u16_buf_free(&buf);
    if (vec.arr == NULL) {
        return flick_array_new(0u, 0u, (uint32_t)sizeof(void *), 1u, FLICK_TAG_LIST);
    }
    flick_array_set_len(vec.arr, vec.len);
    return vec.arr;
}

int32_t flick_trie_longest_prefix_of_raw(
    const flick_trie_t *trie,
    const flick_utf16_t *key,
    flick_utf16_t **out_key,
    uint64_t *out_val
) {
    if (trie == NULL) {
        return 0;
    }
    int32_t best_len = -1;
    flick_val_t best_val = flick_val_unit();
    if (trie->has_blank != 0u) {
        best_len = 0;
        best_val = trie->blank;
    }
    uint32_t klen = key != NULL ? key->len : 0u;
    const flick_trie_node_t *cur = trie->root;
    uint32_t at = 0u;
    while (cur != NULL && at < klen) {
        uint16_t c = key->units[at];
        if (c < cur->code) {
            cur = cur->left;
        } else if (c > cur->code) {
            cur = cur->right;
        } else {
            at += 1u;
            if (cur->has_entry != 0u) {
                best_len = (int32_t)at;
                best_val = trie_node_get_val(cur);
            }
            cur = cur->mid;
        }
    }
    if (best_len < 0) {
        return 0;
    }
    if (out_key != NULL) {
        *out_key = flick_utf16_slice(key, 0u, (uint32_t)best_len);
    }
    if (out_val != NULL) {
        flick_val_t retained = flick_val_retain(best_val);
        *out_val = flick_val_to_raw_bits(retained);
    }
    return 1;
}

flick_trie_t *flick_trie_remove_many(const flick_trie_t *trie, const flick_array_t *keys) {
    if (trie == NULL) {
        return NULL;
    }
    uint32_t n = keys != NULL ? flick_array_len(keys) : 0u;
    if (n == 0u) {
        return (flick_trie_t *)flick_rc_retain((flick_header_t *)(uintptr_t)trie);
    }
    flick_trie_transient_t *h = flick_trie_begin_transient(trie);
    if (h == NULL) {
        return NULL;
    }
    flick_utf16_t *const *items = (flick_utf16_t *const *)flick_array_data(keys);
    for (uint32_t i = 0u; i < n; ++i) {
        (void)flick_trie_remove_transient(h, items[i]);
    }
    flick_trie_t *res = flick_trie_freeze(h);
    flick_rc_release(&h->header);
    return res;
}

static uint64_t trie_reduce_dfs(
    const flick_trie_node_t *n,
    trie_u16_buf_t *buf,
    uint32_t depth,
    uint64_t acc,
    flick_trie_reduce_fn cb,
    void *env
) {
    if (n == NULL) {
        return acc;
    }
    acc = trie_reduce_dfs(n->left, buf, depth, acc, cb, env);
    if (!u16_buf_ensure(buf, depth + 1u)) {
        return acc;
    }
    buf->data[depth] = n->code;
    if (n->has_entry != 0u) {
        flick_utf16_t *ks = flick_utf16_from_units(buf->data, depth + 1u);
        flick_val_t v = flick_val_retain(trie_node_get_val(n));
        acc = cb(env, acc, flick_val_to_raw_bits(v), ks);
    }
    acc = trie_reduce_dfs(n->mid, buf, depth + 1u, acc, cb, env);
    acc = trie_reduce_dfs(n->right, buf, depth, acc, cb, env);
    return acc;
}

uint64_t flick_trie_reduce_raw(
    const flick_trie_t *trie,
    uint64_t init_bits,
    flick_trie_reduce_fn cb,
    void *env
) {
    if (trie == NULL || cb == NULL) {
        return init_bits;
    }
    uint64_t acc = init_bits;
    if (trie->has_blank != 0u) {
        flick_utf16_t *emp = flick_utf16_from_units(NULL, 0u);
        flick_val_t v = flick_val_retain(trie->blank);
        acc = cb(env, acc, flick_val_to_raw_bits(v), emp);
    }
    trie_u16_buf_t buf;
    u16_buf_init(&buf);
    acc = trie_reduce_dfs(trie->root, &buf, 0u, acc, cb, env);
    u16_buf_free(&buf);
    return acc;
}

static flick_trie_node_t *trie_map_dfs(
    const flick_trie_node_t *n,
    trie_u16_buf_t *buf,
    uint32_t depth,
    uint32_t out_kind,
    uint32_t pass_key,
    flick_trie_map_fn cb,
    void *env
) {
    if (n == NULL) {
        return NULL;
    }
    flick_trie_node_t *left = trie_map_dfs(n->left, buf, depth, out_kind, pass_key, cb, env);
    if (pass_key != 0u) {
        if (!u16_buf_ensure(buf, depth + 1u)) {
            flick_rc_release(left != NULL ? &left->header : NULL);
            return NULL;
        }
        buf->data[depth] = n->code;
    }
    flick_trie_node_t *dst = flick_trie_alloc_node_internal(n->code, 0u);
    if (dst == NULL) {
        flick_rc_release(left != NULL ? &left->header : NULL);
        return NULL;
    }
    dst->left = left;
    if (n->has_entry != 0u) {
        flick_utf16_t *ks = pass_key != 0u ? flick_utf16_from_units(buf->data, depth + 1u) : NULL;
        trie_node_retain_val_raw(n->val_kind, n->entry_bits);
        uint64_t nb = cb(env, n->entry_bits, ks);
        dst->has_entry = 1u;
        dst->val_kind = (uint8_t)out_kind;
        dst->entry_bits = nb;
    }
    dst->mid = trie_map_dfs(n->mid, buf, depth + 1u, out_kind, pass_key, cb, env);
    dst->right = trie_map_dfs(n->right, buf, depth, out_kind, pass_key, cb, env);
    return dst;
}

flick_trie_t *flick_trie_map_raw_ex(
    const flick_trie_t *trie,
    uint32_t out_kind,
    uint32_t pass_key,
    flick_trie_map_fn cb,
    void *env
) {
    if (trie == NULL || cb == NULL) {
        return flick_trie_empty();
    }
    uint32_t hb = trie->has_blank;
    flick_val_t blank = flick_val_unit();
    if (hb != 0u) {
        flick_utf16_t *emp = pass_key != 0u ? flick_utf16_from_units(NULL, 0u) : NULL;
        flick_val_t v = flick_val_retain(trie->blank);
        uint64_t nb = cb(env, flick_val_to_raw_bits(v), emp);
        blank = flick_val_from_raw(out_kind, nb);
    }
    trie_u16_buf_t buf;
    u16_buf_init(&buf);
    flick_trie_node_t *root = trie_map_dfs(trie->root, &buf, 0u, out_kind, pass_key, cb, env);
    u16_buf_free(&buf);
    return flick_trie_alloc_internal(root, hb, blank, trie->count);
}

flick_trie_t *flick_trie_map_raw(
    const flick_trie_t *trie,
    uint32_t out_kind,
    flick_trie_map_fn cb,
    void *env
) {
    return flick_trie_map_raw_ex(trie, out_kind, 1u, cb, env);
}

static flick_trie_node_t *trie_filter_dfs(
    const flick_trie_node_t *n,
    trie_u16_buf_t *buf,
    uint32_t depth,
    uint32_t pass_key,
    uint32_t *kept_out,
    flick_trie_filter_fn cb,
    void *env
) {
    if (n == NULL) {
        return NULL;
    }
    flick_trie_node_t *left = trie_filter_dfs(n->left, buf, depth, pass_key, kept_out, cb, env);
    if (pass_key != 0u) {
        if (!u16_buf_ensure(buf, depth + 1u)) {
            flick_rc_release(left != NULL ? &left->header : NULL);
            return NULL;
        }
        buf->data[depth] = n->code;
    }
    uint8_t keep_entry = 0u;
    if (n->has_entry != 0u) {
        flick_utf16_t *ks = pass_key != 0u ? flick_utf16_from_units(buf->data, depth + 1u) : NULL;
        trie_node_retain_val_raw(n->val_kind, n->entry_bits);
        if (cb(env, n->entry_bits, ks) != 0) {
            keep_entry = 1u;
            *kept_out += 1u;
        }
    }
    flick_trie_node_t *mid = trie_filter_dfs(n->mid, buf, depth + 1u, pass_key, kept_out, cb, env);
    flick_trie_node_t *right = trie_filter_dfs(n->right, buf, depth, pass_key, kept_out, cb, env);
    if (keep_entry == 0u && left == NULL && mid == NULL && right == NULL) {
        return NULL;
    }
    flick_trie_node_t *dst = flick_trie_alloc_node_internal(n->code, 0u);
    if (dst == NULL) {
        flick_rc_release(left != NULL ? &left->header : NULL);
        flick_rc_release(mid != NULL ? &mid->header : NULL);
        flick_rc_release(right != NULL ? &right->header : NULL);
        return NULL;
    }
    dst->left = left;
    dst->mid = mid;
    dst->right = right;
    if (keep_entry != 0u) {
        dst->has_entry = 1u;
        dst->val_kind = n->val_kind;
        dst->entry_bits = n->entry_bits;
        trie_node_retain_val_raw(n->val_kind, n->entry_bits);
    }
    return dst;
}

static flick_trie_node_t *trie_filter_inplace_dfs(
    flick_trie_node_t *n,
    trie_u16_buf_t *buf,
    uint32_t depth,
    uint32_t pass_key,
    uint32_t *kept_out,
    flick_trie_filter_fn cb,
    void *env
) {
    if (n == NULL) {
        return NULL;
    }
    if (n->header.rc != 1u) {
        flick_trie_node_t *copy = trie_filter_dfs(n, buf, depth, pass_key, kept_out, cb, env);
        flick_rc_release(&n->header);
        return copy;
    }
    n->left = trie_filter_inplace_dfs(n->left, buf, depth, pass_key, kept_out, cb, env);
    if (pass_key != 0u) {
        if (!u16_buf_ensure(buf, depth + 1u)) {
            return n;
        }
        buf->data[depth] = n->code;
    }
    if (n->has_entry != 0u) {
        flick_utf16_t *ks = pass_key != 0u ? flick_utf16_from_units(buf->data, depth + 1u) : NULL;
        trie_node_retain_val_raw(n->val_kind, n->entry_bits);
        if (cb(env, n->entry_bits, ks) != 0) {
            *kept_out += 1u;
        } else {
            trie_node_release_val(n);
            n->has_entry = 0u;
        }
    }
    n->mid = trie_filter_inplace_dfs(n->mid, buf, depth + 1u, pass_key, kept_out, cb, env);
    n->right = trie_filter_inplace_dfs(n->right, buf, depth, pass_key, kept_out, cb, env);
    if (n->has_entry == 0u && n->left == NULL && n->mid == NULL && n->right == NULL) {
        flick_rc_release(&n->header);
        return NULL;
    }
    return n;
}

flick_trie_t *flick_trie_filter_owned_raw(
    flick_trie_t *trie,
    uint32_t pass_key,
    flick_trie_filter_fn cb,
    void *env
) {
    if (trie == NULL || cb == NULL) {
        if (trie != NULL) { flick_rc_release(&trie->header); }
        return flick_trie_empty();
    }
    uint32_t kept = 0u;
    trie_u16_buf_t buf;
    u16_buf_init(&buf);
    if (trie->header.rc == 1u) {
        if (trie->has_blank != 0u) {
            flick_utf16_t *emp = pass_key != 0u ? flick_utf16_from_units(NULL, 0u) : NULL;
            flick_val_t v = flick_val_retain(trie->blank);
            if (cb(env, flick_val_to_raw_bits(v), emp) != 0) {
                kept += 1u;
            } else {
                flick_val_release(trie->blank);
                trie->blank = flick_val_unit();
                trie->has_blank = 0u;
            }
        }
        trie->root = trie_filter_inplace_dfs(trie->root, &buf, 0u, pass_key, &kept, cb, env);
        trie->count = kept;
        u16_buf_free(&buf);
        return trie;
    }
    uint32_t hb = 0u;
    flick_val_t blank = flick_val_unit();
    if (trie->has_blank != 0u) {
        flick_utf16_t *emp = pass_key != 0u ? flick_utf16_from_units(NULL, 0u) : NULL;
        flick_val_t v = flick_val_retain(trie->blank);
        if (cb(env, flick_val_to_raw_bits(v), emp) != 0) {
            hb = 1u;
            blank = flick_val_retain(trie->blank);
            kept += 1u;
        }
    }
    flick_trie_node_t *root = trie_filter_dfs(trie->root, &buf, 0u, pass_key, &kept, cb, env);
    u16_buf_free(&buf);
    flick_rc_release(&trie->header);
    return flick_trie_alloc_internal(root, hb, blank, kept);
}

flick_trie_t *flick_trie_filter_raw(
    const flick_trie_t *trie,
    flick_trie_filter_fn cb,
    void *env
) {
    if (trie == NULL || cb == NULL) {
        return flick_trie_empty();
    }
    (void)flick_rc_retain((flick_header_t *)(uintptr_t)trie);
    return flick_trie_filter_owned_raw((flick_trie_t *)(uintptr_t)trie, 1u, cb, env);
}

static uint32_t trie_count_filter_dfs(
    const flick_trie_node_t *n,
    trie_u16_buf_t *buf,
    uint32_t depth,
    uint32_t map_pass_key,
    flick_trie_map_fn map_cb,
    void *map_env,
    uint32_t flt_pass_key,
    flick_trie_filter_fn flt_cb,
    void *flt_env
) {
    if (n == NULL) {
        return 0u;
    }
    uint32_t acc = trie_count_filter_dfs(
        n->left, buf, depth, map_pass_key, map_cb, map_env, flt_pass_key, flt_cb, flt_env
    );
    bool need_key = (map_pass_key != 0u || flt_pass_key != 0u);
    if (need_key) {
        if (!u16_buf_ensure(buf, depth + 1u)) {
            return acc;
        }
        buf->data[depth] = n->code;
    }
    if (n->has_entry != 0u) {
        uint64_t val_bits = n->entry_bits;
        trie_node_retain_val_raw(n->val_kind, val_bits);
        if (map_cb != NULL) {
            flick_utf16_t *mks = map_pass_key != 0u
                ? flick_utf16_from_units(buf->data, depth + 1u) : NULL;
            val_bits = map_cb(map_env, val_bits, mks);
        }
        flick_utf16_t *fks = flt_pass_key != 0u
            ? flick_utf16_from_units(buf->data, depth + 1u) : NULL;
        if (flt_cb(flt_env, val_bits, fks) != 0) {
            acc += 1u;
        }
    }
    acc += trie_count_filter_dfs(
        n->mid, buf, depth + 1u, map_pass_key, map_cb, map_env, flt_pass_key, flt_cb, flt_env
    );
    acc += trie_count_filter_dfs(
        n->right, buf, depth, map_pass_key, map_cb, map_env, flt_pass_key, flt_cb, flt_env
    );
    return acc;
}

int32_t flick_trie_count_filter_raw(
    const flick_trie_t *trie,
    uint32_t map_pass_key,
    flick_trie_map_fn map_cb,
    void *map_env,
    uint32_t flt_pass_key,
    flick_trie_filter_fn flt_cb,
    void *flt_env
) {
    if (trie == NULL || flt_cb == NULL) {
        return 0;
    }
    uint32_t acc = 0u;
    if (trie->has_blank != 0u) {
        flick_val_t v = flick_val_retain(trie->blank);
        uint64_t val_bits = flick_val_to_raw_bits(v);
        if (map_cb != NULL) {
            flick_utf16_t *mks = map_pass_key != 0u ? flick_utf16_from_units(NULL, 0u) : NULL;
            val_bits = map_cb(map_env, val_bits, mks);
        }
        flick_utf16_t *fks = flt_pass_key != 0u ? flick_utf16_from_units(NULL, 0u) : NULL;
        if (flt_cb(flt_env, val_bits, fks) != 0) {
            acc += 1u;
        }
    }
    trie_u16_buf_t buf;
    u16_buf_init(&buf);
    acc += trie_count_filter_dfs(
        trie->root, &buf, 0u, map_pass_key, map_cb, map_env, flt_pass_key, flt_cb, flt_env
    );
    u16_buf_free(&buf);
    return (int32_t)acc;
}
