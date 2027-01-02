/*
 * Freestanding C99 Persistent + Bounded Edit-Token Transient Collections (#2563).
 *
 * Covers 32-way HAMT (`HashMap` / `HashSet`), UTF-16 ternary search tree (`Trie`),
 * and consistent-hashing ring (`HashRing`). Every node and session handle is
 * allocated via `flick_rc_alloc` (zero libc/OS dependencies; 0 Wasm imports).
 *
 * In-place node mutation inside a transient session is permitted ONLY when
 * `node->header.rc == 1 && node->edit_token == handle->token && handle->token != 0`.
 * Any shared node (`rc > 1` or mismatched `edit_token`) is path-copied with
 * `handle->token` before editing. `freeze` zeroes `handle->token` in O(1);
 * `abort` (and the RC drop callback on error/CPS cancellation) cleanly releases
 * transient state with zero leaks and zero double-releases.
 */
#ifndef FLICK_NATIVE_COLLECTIONS_H
#define FLICK_NATIVE_COLLECTIONS_H

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct flick_coll_stats {
    uint64_t sessions_entered;
    uint64_t in_place_edits;
    uint64_t copied_nodes;
    uint64_t live_nodes;
    uint64_t bytes_allocated;
} flick_coll_stats_t;

flick_coll_stats_t flick_coll_stats(void);
void flick_coll_stats_reset(void);
uint64_t flick_coll_next_edit_token(void);
void flick_coll_stat_session(void);
void flick_coll_stat_in_place(void);
void flick_coll_stat_copied(void);
void flick_coll_stat_node_alloc(uint32_t bytes);
void flick_coll_stat_node_free(void);

typedef uint32_t (*flick_hash_fn)(flick_val_t key);
typedef bool (*flick_eq_fn)(flick_val_t a, flick_val_t b);

uint32_t flick_hash_optimize_u32(uint32_t h);
uint32_t flick_val_hash_default(flick_val_t key);
bool flick_val_eq_default(flick_val_t a, flick_val_t b);

/* --------------------------------------------------------------------------
 * 32-way HAMT (`HashMap` / `HashSet`)
 * -------------------------------------------------------------------------- */

typedef struct flick_hamt flick_hamt_t;
typedef struct flick_hamt_transient flick_hamt_transient_t;

flick_hamt_t *flick_hamt_empty(bool is_set);
uint32_t flick_hamt_size(const flick_hamt_t *map);
bool flick_hamt_get(
    const flick_hamt_t *map,
    flick_val_t key,
    flick_hash_fn hash,
    flick_eq_fn eq,
    flick_val_t *out_val
);
bool flick_hamt_has(
    const flick_hamt_t *map,
    flick_val_t key,
    flick_hash_fn hash,
    flick_eq_fn eq
);
flick_hamt_t *flick_hamt_insert(
    const flick_hamt_t *map,
    flick_val_t key,
    flick_val_t val,
    flick_hash_fn hash,
    flick_eq_fn eq
);
flick_hamt_t *flick_hamt_remove(
    const flick_hamt_t *map,
    flick_val_t key,
    flick_hash_fn hash,
    flick_eq_fn eq
);

flick_hamt_transient_t *flick_hamt_begin_transient(const flick_hamt_t *map);
bool flick_hamt_insert_transient(
    flick_hamt_transient_t *handle,
    flick_val_t key,
    flick_val_t val,
    flick_hash_fn hash,
    flick_eq_fn eq
);
bool flick_hamt_remove_transient(
    flick_hamt_transient_t *handle,
    flick_val_t key,
    flick_hash_fn hash,
    flick_eq_fn eq
);
bool flick_hamt_get_transient(
    const flick_hamt_transient_t *handle,
    flick_val_t key,
    flick_hash_fn hash,
    flick_eq_fn eq,
    flick_val_t *out_val
);
uint32_t flick_hamt_transient_size(const flick_hamt_transient_t *handle);
flick_hamt_t *flick_hamt_freeze(flick_hamt_transient_t *handle);
void flick_hamt_abort(flick_hamt_transient_t *handle);

/* Portable scalar-ABI HAMT wrappers for LLVM IR lowering (zero struct-by-value ABI). */
flick_hamt_t *flick_hamt_empty_raw(int32_t is_set);
int32_t flick_hamt_size_raw(const flick_hamt_t *map);
flick_hamt_t *flick_hamt_insert_raw(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits
);
flick_hamt_t *flick_hamt_remove_raw(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits
);
int32_t flick_hamt_get_raw(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint64_t *val_bits_out
);
int32_t flick_hamt_has_raw(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits
);
typedef uint32_t (*flick_raw_hash_fn)(uint64_t key_bits);
typedef bool (*flick_raw_eq_fn)(uint64_t a_bits, uint64_t b_bits);

flick_hamt_t *flick_hamt_insert_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);
flick_hamt_t *flick_hamt_remove_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);
int32_t flick_hamt_get_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint64_t *val_bits_out,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);
int32_t flick_hamt_has_raw_fn(
    const flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);

int32_t flick_hamt_insert_transient_raw(
    flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits
);
int32_t flick_hamt_remove_transient_raw(
    flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits
);
int32_t flick_hamt_get_transient_raw(
    const flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    uint64_t *val_bits_out
);
int32_t flick_hamt_insert_transient_raw_fn(
    flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);
int32_t flick_hamt_remove_transient_raw_fn(
    flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);
int32_t flick_hamt_get_transient_raw_fn(
    const flick_hamt_transient_t *handle,
    uint32_t key_kind,
    uint64_t key_bits,
    uint64_t *val_bits_out,
    flick_raw_hash_fn hash_fn,
    flick_raw_eq_fn eq_fn
);
typedef uint64_t (*flick_hamt_reduce_fn)(
    void *env,
    uint64_t acc_bits,
    uint64_t val_bits,
    uint64_t key_bits
);
uint64_t flick_hamt_reduce_raw(
    const flick_hamt_t *map,
    uint64_t init_bits,
    flick_hamt_reduce_fn cb,
    void *env
);
typedef uint64_t (*flick_hamt_modify_fn)(void *env, uint64_t old_val_bits);
flick_hamt_t *flick_hamt_replace_owned_raw(
    flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    uint64_t val_bits
);
flick_hamt_t *flick_hamt_modify_owned_raw(
    flick_hamt_t *map,
    uint32_t key_kind,
    uint64_t key_bits,
    uint32_t val_kind,
    flick_hamt_modify_fn cb,
    void *env
);

/* --------------------------------------------------------------------------
 * UTF-16 Ternary Search Tree (`Trie`)
 * -------------------------------------------------------------------------- */

typedef struct flick_trie flick_trie_t;
typedef struct flick_trie_transient flick_trie_transient_t;

flick_trie_t *flick_trie_empty(void);
uint32_t flick_trie_size(const flick_trie_t *trie);
bool flick_trie_get(const flick_trie_t *trie, const flick_utf16_t *key, flick_val_t *out_val);
bool flick_trie_has(const flick_trie_t *trie, const flick_utf16_t *key);
flick_trie_t *flick_trie_insert(
    const flick_trie_t *trie,
    const flick_utf16_t *key,
    flick_val_t val
);
flick_trie_t *flick_trie_remove(const flick_trie_t *trie, const flick_utf16_t *key);
flick_trie_transient_t *flick_trie_begin_transient(const flick_trie_t *trie);
bool flick_trie_insert_transient(
    flick_trie_transient_t *handle,
    const flick_utf16_t *key,
    flick_val_t val
);
bool flick_trie_remove_transient(
    flick_trie_transient_t *handle,
    const flick_utf16_t *key
);
bool flick_trie_get_transient(
    const flick_trie_transient_t *handle,
    const flick_utf16_t *key,
    flick_val_t *out_val
);
flick_trie_t *flick_trie_freeze(flick_trie_transient_t *handle);
void flick_trie_abort(flick_trie_transient_t *handle);

/* Portable scalar-ABI Trie wrappers for LLVM IR lowering. */
int32_t flick_trie_size_raw(const flick_trie_t *trie);
flick_trie_t *flick_trie_insert_raw(
    const flick_trie_t *trie,
    const flick_utf16_t *key,
    uint32_t val_kind,
    uint64_t val_bits
);
int32_t flick_trie_get_raw(
    const flick_trie_t *trie,
    const flick_utf16_t *key,
    uint64_t *val_bits_out
);
int32_t flick_trie_has_raw(const flick_trie_t *trie, const flick_utf16_t *key);
int32_t flick_trie_insert_transient_raw(
    flick_trie_transient_t *handle,
    const flick_utf16_t *key,
    uint32_t val_kind,
    uint64_t val_bits
);
int32_t flick_trie_remove_transient_raw(
    flick_trie_transient_t *handle,
    const flick_utf16_t *key
);
int32_t flick_trie_get_transient_raw(
    const flick_trie_transient_t *handle,
    const flick_utf16_t *key,
    uint64_t *val_bits_out
);
int32_t flick_trie_count_with_prefix(const flick_trie_t *trie, const flick_utf16_t *prefix);
flick_array_t *flick_trie_keys_with_prefix(const flick_trie_t *trie, const flick_utf16_t *prefix);
int32_t flick_trie_longest_prefix_of_raw(
    const flick_trie_t *trie,
    const flick_utf16_t *key,
    flick_utf16_t **out_key,
    uint64_t *out_val
);
flick_trie_t *flick_trie_remove_many(const flick_trie_t *trie, const flick_array_t *keys);
typedef uint64_t (*flick_trie_reduce_fn)(
    void *env,
    uint64_t acc_bits,
    uint64_t val_bits,
    flick_utf16_t *key
);
typedef uint64_t (*flick_trie_map_fn)(void *env, uint64_t val_bits, flick_utf16_t *key);
typedef int32_t (*flick_trie_filter_fn)(void *env, uint64_t val_bits, flick_utf16_t *key);
uint64_t flick_trie_reduce_raw(
    const flick_trie_t *trie,
    uint64_t init_bits,
    flick_trie_reduce_fn cb,
    void *env
);
flick_trie_t *flick_trie_map_raw(
    const flick_trie_t *trie,
    uint32_t out_kind,
    flick_trie_map_fn cb,
    void *env
);
flick_trie_t *flick_trie_map_raw_ex(
    const flick_trie_t *trie,
    uint32_t out_kind,
    uint32_t pass_key,
    flick_trie_map_fn cb,
    void *env
);
flick_trie_t *flick_trie_filter_raw(
    const flick_trie_t *trie,
    flick_trie_filter_fn cb,
    void *env
);
flick_trie_t *flick_trie_filter_owned_raw(
    flick_trie_t *trie,
    uint32_t pass_key,
    flick_trie_filter_fn cb,
    void *env
);
int32_t flick_trie_count_filter_raw(
    const flick_trie_t *trie,
    uint32_t map_pass_key,
    flick_trie_map_fn map_cb,
    void *map_env,
    uint32_t flt_pass_key,
    flick_trie_filter_fn flt_cb,
    void *flt_env
);

/* --------------------------------------------------------------------------
 * Consistent-Hashing Ring (`HashRing`)
 * -------------------------------------------------------------------------- */

typedef struct flick_hashring flick_hashring_t;
typedef struct flick_hashring_transient flick_hashring_transient_t;

flick_hashring_t *flick_hashring_make(int32_t base_weight);
uint32_t flick_hashring_size(const flick_hashring_t *ring);
bool flick_hashring_has(const flick_hashring_t *ring, const flick_utf16_t *name);
bool flick_hashring_get(
    const flick_hashring_t *ring,
    const flick_utf16_t *input,
    flick_val_t *out_node
);
flick_hashring_t *flick_hashring_add(
    const flick_hashring_t *ring,
    const flick_utf16_t *name,
    flick_val_t node,
    double weight
);
flick_hashring_t *flick_hashring_remove(
    const flick_hashring_t *ring,
    const flick_utf16_t *name
);
flick_hashring_transient_t *flick_hashring_begin_transient(const flick_hashring_t *ring);
bool flick_hashring_add_transient(
    flick_hashring_transient_t *handle,
    const flick_utf16_t *name,
    flick_val_t node,
    double weight
);
bool flick_hashring_remove_transient(
    flick_hashring_transient_t *handle,
    const flick_utf16_t *name
);
flick_hashring_t *flick_hashring_freeze(flick_hashring_transient_t *handle);
void flick_hashring_abort(flick_hashring_transient_t *handle);

/* Portable scalar-ABI HashRing wrappers for LLVM IR lowering. */
int32_t flick_hashring_size_raw(const flick_hashring_t *ring);
int32_t flick_hashring_has_raw(const flick_hashring_t *ring, const flick_utf16_t *name);
int32_t flick_hashring_get_raw(
    const flick_hashring_t *ring,
    const flick_utf16_t *input,
    uint64_t *node_bits_out
);
flick_hashring_t *flick_hashring_add_raw(
    const flick_hashring_t *ring,
    const flick_utf16_t *name,
    uint32_t node_kind,
    uint64_t node_bits,
    double weight
);
int32_t flick_hashring_add_transient_raw(
    flick_hashring_transient_t *handle,
    const flick_utf16_t *name,
    uint32_t node_kind,
    uint64_t node_bits,
    double weight
);
int32_t flick_hashring_remove_transient_raw(
    flick_hashring_transient_t *handle,
    const flick_utf16_t *name
);
flick_hashring_t *flick_hashring_make_with_key(int32_t base_weight, flick_header_t *key_fn);
flick_header_t *flick_hashring_key_fn(const flick_hashring_t *ring);
flick_header_t *flick_hashring_transient_key_fn(const flick_hashring_transient_t *handle);
flick_array_t *flick_hashring_get_shards(
    const flick_hashring_t *ring,
    int32_t requested,
    int32_t elem_size,
    int32_t elem_kind
);

/* Shared helper converting scalar-ABI `(kind, bits)` pairs to/from `flick_val_t`. */
flick_val_t flick_val_from_raw(uint32_t kind, uint64_t bits);
uint64_t flick_val_to_raw_bits(flick_val_t val);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_COLLECTIONS_H */
