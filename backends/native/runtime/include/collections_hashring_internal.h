/* Internal shared `HashRing` struct definitions (#2563). */
#ifndef FLICK_COLLECTIONS_HASHRING_INTERNAL_H
#define FLICK_COLLECTIONS_HASHRING_INTERNAL_H

#include "flick_native.h"

typedef struct flick_ring_node_entry {
    flick_utf16_t *name;
    flick_val_t node;
    double weight;
} flick_ring_node_entry_t;

typedef struct flick_ring_point {
    int32_t hash;
    uint32_t node_idx;
} flick_ring_point_t;

typedef struct flick_ring_nodes_buf {
    flick_header_t header;
    uint32_t len;
    uint32_t cap;
    flick_ring_node_entry_t items[1];
} flick_ring_nodes_buf_t;

typedef struct flick_ring_points_buf {
    flick_header_t header;
    uint32_t len;
    uint32_t pad;
    flick_ring_point_t items[1];
} flick_ring_points_buf_t;

struct flick_hashring {
    flick_header_t header;
    double base;
    flick_ring_nodes_buf_t *nodes;
    flick_ring_points_buf_t *points;
    flick_header_t *key_fn;
};

struct flick_hashring_transient {
    flick_header_t header;
    uint64_t token;
    double base;
    flick_ring_nodes_buf_t *nodes;
    flick_ring_points_buf_t *orig_points;
    flick_header_t *key_fn;
    uint32_t dirty;
    uint32_t frozen;
};

flick_hashring_t *flick_hashring_alloc_internal(
    double base,
    flick_ring_nodes_buf_t *nodes,
    flick_ring_points_buf_t *points,
    flick_header_t *key_fn
);

#endif
