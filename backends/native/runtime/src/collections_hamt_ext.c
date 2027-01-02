/* Freestanding C99 CHAMP HAMT traversal/reduce operations (#2563). */
#include "collections_hamt_internal.h"

static uint64_t hamt_reduce_node(
    const flick_header_t *node,
    uint64_t acc,
    flick_hamt_reduce_fn cb,
    void *env
) {
    if (node == NULL) {
        return acc;
    }
    if (node->tag == FLICK_TAG_HAMT_LEAF) {
        const flick_hamt_leaf_t *leaf = (const flick_hamt_leaf_t *)node;
        for (uint32_t i = 0u; i < leaf->count; ++i) {
            const flick_hamt_kv_t *e = &leaf->entries[i];
            if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->vbits);
            }
            if (e->kkind == (uint16_t)FLICK_VAL_OBJ) {
                (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->kbits);
            }
            acc = cb(env, acc, e->vbits, e->kbits);
        }
        return acc;
    }
    const flick_hamt_node_t *nd = (const flick_hamt_node_t *)node;
    const flick_hamt_kv_t *ents = node_entries(nd);
    for (uint32_t i = 0u; i < nd->data_count; ++i) {
        const flick_hamt_kv_t *e = &ents[i];
        if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
            (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->vbits);
        }
        if (e->kkind == (uint16_t)FLICK_VAL_OBJ) {
            (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->kbits);
        }
        acc = cb(env, acc, e->vbits, e->kbits);
    }
    flick_header_t *const *ch = node_children(nd);
    for (uint32_t i = 0u; i < nd->node_count; ++i) {
        acc = hamt_reduce_node(ch[i], acc, cb, env);
    }
    return acc;
}

uint64_t flick_hamt_reduce_raw(
    const flick_hamt_t *map,
    uint64_t init_bits,
    flick_hamt_reduce_fn cb,
    void *env
) {
    if (map == NULL || map->root == NULL || cb == NULL) {
        return init_bits;
    }
    return hamt_reduce_node(map->root, init_bits, cb, env);
}

/* Perceus uniqueness-based in-place replacement of an existing key's value:
 * consumes ownership of `map` and mutates in place ONLY when `map` AND every
 * node along the search path have `rc == 1`. Falls back to persistent insert
 * otherwise, preserving full persistent immutability. */
flick_hamt_t *flick_hamt_replace_owned_raw(
    flick_hamt_t *map,
    uint32_t kk,
    uint64_t kb,
    uint32_t vk,
    uint64_t vb
) {
    if (map == NULL) {
        return NULL;
    }
    if (map->header.rc == 1u && map->root != NULL) {
        uint32_t hash = hamt_hash_raw(kk, kb, NULL);
        uint32_t shift = 0u;
        flick_header_t *cur = map->root;
        while (cur != NULL && cur->rc == 1u) {
            if (cur->tag == FLICK_TAG_HAMT_LEAF) {
                flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)cur;
                if (leaf->hash != hash) {
                    break;
                }
                for (uint32_t i = 0u; i < leaf->count; ++i) {
                    if (kv_eq_raw(&leaf->entries[i], kk, kb, NULL)) {
                        if (leaf->entries[i].vkind == (uint16_t)FLICK_VAL_OBJ) {
                            flick_rc_release((flick_header_t *)(uintptr_t)leaf->entries[i].vbits);
                        }
                        if (vk == (uint32_t)FLICK_VAL_OBJ) {
                            (void)flick_rc_retain((flick_header_t *)(uintptr_t)vb);
                        }
                        leaf->entries[i].vkind = (uint16_t)vk;
                        leaf->entries[i].vbits = vb;
                        flick_coll_stat_in_place();
                        return map;
                    }
                }
                break;
            }
            flick_hamt_node_t *nd = (flick_hamt_node_t *)cur;
            uint32_t bit = 1u << ((hash >> shift) & 31u);
            if ((nd->data_map & bit) != 0u) {
                flick_hamt_kv_t *e = &node_entries(nd)[popcnt32(nd->data_map & (bit - 1u))];
                if (e->hash == hash && kv_eq_raw(e, kk, kb, NULL)) {
                    if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                        flick_rc_release((flick_header_t *)(uintptr_t)e->vbits);
                    }
                    if (vk == (uint32_t)FLICK_VAL_OBJ) {
                        (void)flick_rc_retain((flick_header_t *)(uintptr_t)vb);
                    }
                    e->vkind = (uint16_t)vk;
                    e->vbits = vb;
                    flick_coll_stat_in_place();
                    return map;
                }
                break;
            }
            if ((nd->node_map & bit) == 0u) {
                break;
            }
            cur = node_children(nd)[popcnt32(nd->node_map & (bit - 1u))];
            shift += 5u;
        }
    }
    flick_hamt_t *next = flick_hamt_insert_raw(map, kk, kb, vk, vb);
    flick_rc_release(&map->header);
    return next;
}

/* Single-lookup Perceus-unique modify: consumes `map`, mutates in place when
 * `map` and every node along the path have `rc == 1`, otherwise falls back to
 * persistent insert. */
flick_hamt_t *flick_hamt_modify_owned_raw(
    flick_hamt_t *map,
    uint32_t kk,
    uint64_t kb,
    uint32_t vk,
    flick_hamt_modify_fn cb,
    void *env
) {
    if (map == NULL || map->root == NULL || cb == NULL) {
        return map;
    }
    uint32_t hash = hamt_hash_raw(kk, kb, NULL);
    uint32_t shift = 0u;
    flick_header_t *cur = map->root;
    bool path_unique = (map->header.rc == 1u);
    while (cur != NULL) {
        if (cur->rc != 1u) {
            path_unique = false;
        }
        if (cur->tag == FLICK_TAG_HAMT_LEAF) {
            flick_hamt_leaf_t *leaf = (flick_hamt_leaf_t *)cur;
            if (leaf->hash != hash) {
                return map;
            }
            for (uint32_t i = 0u; i < leaf->count; ++i) {
                flick_hamt_kv_t *e = &leaf->entries[i];
                if (kv_eq_raw(e, kk, kb, NULL)) {
                    if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                        (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->vbits);
                    }
                    uint64_t nb = cb(env, e->vbits);
                    if (path_unique) {
                        if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                            flick_rc_release((flick_header_t *)(uintptr_t)e->vbits);
                        }
                        e->vkind = (uint16_t)vk;
                        e->vbits = nb;
                        flick_coll_stat_in_place();
                        return map;
                    }
                    flick_hamt_t *next = flick_hamt_insert_raw(map, kk, kb, vk, nb);
                    if (vk == (uint32_t)FLICK_VAL_OBJ) {
                        flick_rc_release((flick_header_t *)(uintptr_t)nb);
                    }
                    flick_rc_release(&map->header);
                    return next;
                }
            }
            return map;
        }
        flick_hamt_node_t *nd = (flick_hamt_node_t *)cur;
        uint32_t bit = 1u << ((hash >> shift) & 31u);
        if ((nd->data_map & bit) != 0u) {
            flick_hamt_kv_t *e = &node_entries(nd)[popcnt32(nd->data_map & (bit - 1u))];
            if (e->hash == hash && kv_eq_raw(e, kk, kb, NULL)) {
                if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                    (void)flick_rc_retain((flick_header_t *)(uintptr_t)e->vbits);
                }
                uint64_t nb = cb(env, e->vbits);
                if (path_unique) {
                    if (e->vkind == (uint16_t)FLICK_VAL_OBJ) {
                        flick_rc_release((flick_header_t *)(uintptr_t)e->vbits);
                    }
                    e->vkind = (uint16_t)vk;
                    e->vbits = nb;
                    flick_coll_stat_in_place();
                    return map;
                }
                flick_hamt_t *next = flick_hamt_insert_raw(map, kk, kb, vk, nb);
                if (vk == (uint32_t)FLICK_VAL_OBJ) {
                    flick_rc_release((flick_header_t *)(uintptr_t)nb);
                }
                flick_rc_release(&map->header);
                return next;
            }
            return map;
        }
        if ((nd->node_map & bit) == 0u) {
            return map;
        }
        cur = node_children(nd)[popcnt32(nd->node_map & (bit - 1u))];
        shift += 5u;
    }
    return map;
}
