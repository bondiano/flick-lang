/*
 * Freestanding C99 Persistent + Bounded Edit-Token Transient `HashRing` (#2563).
 *
 * Batches `add`/`remove` edits in place during transient sessions and hashes +
 * sorts virtual ring points once on `freeze` using in-place heapsort (zero
 * libc/malloc/qsort/OS calls; 0 Wasm imports).
 */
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
};

struct flick_hashring_transient {
    flick_header_t header;
    uint64_t token;
    double base;
    flick_ring_nodes_buf_t *nodes;
    flick_ring_points_buf_t *orig_points;
    uint32_t dirty;
    uint32_t frozen;
};

static void drop_ring_nodes_buf(flick_header_t *hdr) {
    flick_ring_nodes_buf_t *buf = (flick_ring_nodes_buf_t *)hdr;
    for (uint32_t i = 0u; i < buf->len; ++i) {
        flick_rc_release(buf->items[i].name != NULL ? &buf->items[i].name->header : NULL);
        flick_val_release(buf->items[i].node);
    }
    buf->len = 0u;
    flick_coll_stat_node_free();
}

static void drop_ring_points_buf(flick_header_t *hdr) {
    (void)hdr;
    flick_coll_stat_node_free();
}

static void drop_hashring(flick_header_t *hdr) {
    flick_hashring_t *r = (flick_hashring_t *)hdr;
    flick_rc_release(r->nodes != NULL ? &r->nodes->header : NULL);
    flick_rc_release(r->points != NULL ? &r->points->header : NULL);
    r->nodes = NULL;
    r->points = NULL;
}

static void drop_hashring_transient(flick_header_t *hdr) {
    flick_hashring_abort((flick_hashring_transient_t *)hdr);
}

static flick_ring_nodes_buf_t *alloc_ring_nodes(uint32_t cap) {
    if (cap < 1u) { cap = 1u; }
    uint32_t bytes = (uint32_t)(sizeof(flick_ring_nodes_buf_t)
        + (size_t)(cap - 1u) * sizeof(flick_ring_node_entry_t));
    flick_ring_nodes_buf_t *b = (flick_ring_nodes_buf_t *)flick_rc_alloc(
        bytes, FLICK_TAG_HASHRING, drop_ring_nodes_buf
    );
    if (b == NULL) { return NULL; }
    b->len = 0u;
    b->cap = cap;
    flick_coll_stat_node_alloc(bytes);
    return b;
}

static flick_ring_nodes_buf_t *clone_ring_nodes(const flick_ring_nodes_buf_t *src, uint32_t cap) {
    uint32_t len = src != NULL ? src->len : 0u;
    if (cap < len) { cap = len; }
    flick_ring_nodes_buf_t *b = alloc_ring_nodes(cap);
    if (b == NULL) { return NULL; }
    for (uint32_t i = 0u; i < len; ++i) {
        b->items[i].name = (flick_utf16_t *)flick_rc_retain(&src->items[i].name->header);
        b->items[i].node = flick_val_retain(src->items[i].node);
        b->items[i].weight = src->items[i].weight;
    }
    b->len = len;
    return b;
}

static uint32_t ring_point_count(double weight, double base) {
    double prod = weight * base;
    if (prod <= 0.0) { return 0u; }
    return (uint32_t)(prod + 0.5);
}

static int32_t hash_ring_point_key(const flick_utf16_t *name, uint32_t one_based_idx) {
    uint16_t digits[16];
    uint32_t dlen = 0u;
    uint32_t v = one_based_idx;
    do {
        digits[dlen++] = (uint16_t)('0' + (v % 10u));
        v /= 10u;
    } while (v > 0u);
    uint32_t h = 5381u;
    for (uint32_t i = 0u; i < dlen; ++i) { h = (h * 33u) ^ (uint32_t)digits[i]; }
    h = (h * 33u) ^ (uint32_t)':';
    uint32_t nlen = flick_utf16_len(name);
    for (uint32_t i = nlen; i > 0u; --i) {
        h = (h * 33u) ^ (uint32_t)flick_utf16_unit_at(name, i - 1u);
    }
    return (int32_t)flick_hash_optimize_u32(h);
}

static int32_t cmp_ring_point(
    const flick_ring_nodes_buf_t *nodes, flick_ring_point_t a, flick_ring_point_t b
) {
    if (a.hash < b.hash) { return -1; }
    if (a.hash > b.hash) { return 1; }
    return flick_utf16_cmp(nodes->items[a.node_idx].name, nodes->items[b.node_idx].name);
}

static void sift_down(
    const flick_ring_nodes_buf_t *nodes, flick_ring_point_t *items, uint32_t root, uint32_t end
) {
    while (root * 2u + 1u < end) {
        uint32_t child = root * 2u + 1u;
        if (child + 1u < end && cmp_ring_point(nodes, items[child], items[child + 1u]) < 0) {
            child += 1u;
        }
        if (cmp_ring_point(nodes, items[root], items[child]) < 0) {
            flick_ring_point_t tmp = items[root];
            items[root] = items[child];
            items[child] = tmp;
            root = child;
        } else {
            break;
        }
    }
}

static flick_ring_points_buf_t *build_sorted_points(const flick_ring_nodes_buf_t *nodes, double base) {
    uint32_t total = 0u;
    uint32_t nlen = nodes != NULL ? nodes->len : 0u;
    for (uint32_t i = 0u; i < nlen; ++i) {
        total += ring_point_count(nodes->items[i].weight, base);
    }
    uint32_t cap = total > 0u ? total : 1u;
    uint32_t bytes = (uint32_t)(sizeof(flick_ring_points_buf_t)
        + (size_t)(cap - 1u) * sizeof(flick_ring_point_t));
    flick_ring_points_buf_t *pts = (flick_ring_points_buf_t *)flick_rc_alloc(
        bytes, FLICK_TAG_HASHRING, drop_ring_points_buf
    );
    if (pts == NULL) { return NULL; }
    pts->len = total;
    pts->pad = 0u;
    flick_coll_stat_node_alloc(bytes);
    uint32_t pos = 0u;
    for (uint32_t i = 0u; i < nlen; ++i) {
        uint32_t cnt = ring_point_count(nodes->items[i].weight, base);
        for (uint32_t k = 0u; k < cnt; ++k) {
            pts->items[pos].hash = hash_ring_point_key(nodes->items[i].name, k + 1u);
            pts->items[pos].node_idx = i;
            pos += 1u;
        }
    }
    if (total > 1u) {
        for (uint32_t start = total / 2u; start > 0u; --start) {
            sift_down(nodes, pts->items, start - 1u, total);
        }
        for (uint32_t end = total - 1u; end > 0u; --end) {
            flick_ring_point_t tmp = pts->items[0];
            pts->items[0] = pts->items[end];
            pts->items[end] = tmp;
            sift_down(nodes, pts->items, 0u, end);
        }
    }
    return pts;
}

static flick_hashring_t *alloc_hashring(
    double base, flick_ring_nodes_buf_t *nodes, flick_ring_points_buf_t *points
) {
    flick_hashring_t *r = (flick_hashring_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_hashring_t), FLICK_TAG_HASHRING, drop_hashring
    );
    if (r == NULL) {
        flick_rc_release(nodes != NULL ? &nodes->header : NULL);
        flick_rc_release(points != NULL ? &points->header : NULL);
        return NULL;
    }
    r->base = base;
    r->nodes = nodes;
    r->points = points;
    return r;
}

flick_hashring_t *flick_hashring_make(int32_t base_weight) {
    double base = (double)base_weight;
    if (base < 1.0) { base = 1.0; }
    return alloc_hashring(base, NULL, NULL);
}

uint32_t flick_hashring_size(const flick_hashring_t *ring) {
    return (ring != NULL && ring->nodes != NULL) ? ring->nodes->len : 0u;
}

bool flick_hashring_has(const flick_hashring_t *ring, const flick_utf16_t *name) {
    if (ring == NULL || ring->nodes == NULL) { return false; }
    for (uint32_t i = 0u; i < ring->nodes->len; ++i) {
        if (flick_utf16_eq(ring->nodes->items[i].name, name)) { return true; }
    }
    return false;
}

bool flick_hashring_get(
    const flick_hashring_t *ring, const flick_utf16_t *input, flick_val_t *out_node
) {
    if (ring == NULL || ring->nodes == NULL || ring->points == NULL || ring->points->len == 0u) {
        return false;
    }
    int32_t target = (int32_t)flick_val_hash_default(
        flick_val_obj((flick_header_t *)(uintptr_t)input)
    );
    uint32_t len = ring->points->len;
    uint32_t lo = 0u, hi = len;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (ring->points->items[mid].hash >= target) { hi = mid; } else { lo = mid + 1u; }
    }
    uint32_t best = (lo == len) ? (len - 1u) : lo;
    if (lo > 0u) {
        double d_first = (double)ring->points->items[best].hash - (double)target;
        double d_prev = (double)ring->points->items[lo - 1u].hash - (double)target;
        if (d_first < 0.0) { d_first = -d_first; }
        if (d_prev < 0.0) { d_prev = -d_prev; }
        if (d_prev < d_first) { best = lo - 1u; }
    }
    uint32_t nidx = ring->points->items[best].node_idx;
    if (out_node != NULL) { *out_node = flick_val_retain(ring->nodes->items[nidx].node); }
    return true;
}

flick_hashring_t *flick_hashring_add(
    const flick_hashring_t *ring, const flick_utf16_t *name, flick_val_t node, double weight
) {
    if (ring == NULL) { return NULL; }
    if (weight < 0.1) { weight = 0.1; }
    uint32_t old_len = ring->nodes != NULL ? ring->nodes->len : 0u;
    flick_ring_nodes_buf_t *nb = clone_ring_nodes(ring->nodes, old_len + 1u);
    if (nb == NULL) { return NULL; }
    bool found = false;
    for (uint32_t i = 0u; i < nb->len; ++i) {
        if (flick_utf16_eq(nb->items[i].name, name)) {
            flick_val_t old = nb->items[i].node;
            nb->items[i].node = flick_val_retain(node);
            nb->items[i].weight = weight;
            flick_val_release(old);
            found = true;
            break;
        }
    }
    if (!found) {
        nb->items[nb->len].name = (flick_utf16_t *)flick_rc_retain((flick_header_t *)(uintptr_t)name);
        nb->items[nb->len].node = flick_val_retain(node);
        nb->items[nb->len].weight = weight;
        nb->len += 1u;
    }
    flick_ring_points_buf_t *pts = build_sorted_points(nb, ring->base);
    return alloc_hashring(ring->base, nb, pts);
}

flick_hashring_t *flick_hashring_remove(const flick_hashring_t *ring, const flick_utf16_t *name) {
    if (ring == NULL) { return NULL; }
    uint32_t old_len = ring->nodes != NULL ? ring->nodes->len : 0u;
    flick_ring_nodes_buf_t *nb = alloc_ring_nodes(old_len > 0u ? old_len : 1u);
    if (nb == NULL) { return NULL; }
    for (uint32_t i = 0u; i < old_len; ++i) {
        if (flick_utf16_eq(ring->nodes->items[i].name, name)) { continue; }
        nb->items[nb->len].name = (flick_utf16_t *)flick_rc_retain(&ring->nodes->items[i].name->header);
        nb->items[nb->len].node = flick_val_retain(ring->nodes->items[i].node);
        nb->items[nb->len].weight = ring->nodes->items[i].weight;
        nb->len += 1u;
    }
    flick_ring_points_buf_t *pts = build_sorted_points(nb, ring->base);
    return alloc_hashring(ring->base, nb, pts);
}

flick_hashring_transient_t *flick_hashring_begin_transient(const flick_hashring_t *ring) {
    if (ring == NULL) { return NULL; }
    flick_hashring_transient_t *h = (flick_hashring_transient_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_hashring_transient_t),
        FLICK_TAG_HASHRING_TRANSIENT,
        drop_hashring_transient
    );
    if (h == NULL) { return NULL; }
    h->token = flick_coll_next_edit_token();
    h->base = ring->base;
    h->nodes = ring->nodes != NULL
        ? (flick_ring_nodes_buf_t *)flick_rc_retain(&ring->nodes->header) : NULL;
    h->orig_points = ring->points != NULL
        ? (flick_ring_points_buf_t *)flick_rc_retain(&ring->points->header) : NULL;
    h->dirty = 0u;
    h->frozen = 0u;
    flick_coll_stat_session();
    return h;
}

bool flick_hashring_add_transient(
    flick_hashring_transient_t *handle, const flick_utf16_t *name, flick_val_t node, double weight
) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return false; }
    if (weight < 0.1) { weight = 0.1; }
    uint32_t cur_len = handle->nodes != NULL ? handle->nodes->len : 0u;
    if (handle->nodes == NULL || handle->nodes->header.rc != 1u
        || cur_len >= handle->nodes->cap)
    {
        uint32_t cap = cur_len < 4u ? 4u : cur_len * 2u;
        flick_ring_nodes_buf_t *nb = clone_ring_nodes(handle->nodes, cap);
        if (nb == NULL) { return false; }
        if (handle->nodes != NULL) { flick_coll_stat_copied(); }
        flick_rc_release(handle->nodes != NULL ? &handle->nodes->header : NULL);
        handle->nodes = nb;
    }
    for (uint32_t i = 0u; i < handle->nodes->len; ++i) {
        if (flick_utf16_eq(handle->nodes->items[i].name, name)) {
            flick_val_t old = handle->nodes->items[i].node;
            handle->nodes->items[i].node = flick_val_retain(node);
            handle->nodes->items[i].weight = weight;
            flick_val_release(old);
            handle->dirty = 1u;
            flick_coll_stat_in_place();
            return true;
        }
    }
    uint32_t pos = handle->nodes->len;
    handle->nodes->items[pos].name =
        (flick_utf16_t *)flick_rc_retain((flick_header_t *)(uintptr_t)name);
    handle->nodes->items[pos].node = flick_val_retain(node);
    handle->nodes->items[pos].weight = weight;
    handle->nodes->len += 1u;
    handle->dirty = 1u;
    flick_coll_stat_in_place();
    return true;
}

bool flick_hashring_remove_transient(
    flick_hashring_transient_t *handle, const flick_utf16_t *name
) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return false; }
    if (handle->nodes == NULL || handle->nodes->len == 0u) { return true; }
    if (handle->nodes->header.rc != 1u) {
        flick_ring_nodes_buf_t *nb = clone_ring_nodes(handle->nodes, handle->nodes->cap);
        if (nb == NULL) { return false; }
        flick_coll_stat_copied();
        flick_rc_release(&handle->nodes->header);
        handle->nodes = nb;
    }
    for (uint32_t i = 0u; i < handle->nodes->len; ++i) {
        if (flick_utf16_eq(handle->nodes->items[i].name, name)) {
            flick_rc_release(&handle->nodes->items[i].name->header);
            flick_val_release(handle->nodes->items[i].node);
            for (uint32_t j = i; j + 1u < handle->nodes->len; ++j) {
                handle->nodes->items[j] = handle->nodes->items[j + 1u];
            }
            handle->nodes->len -= 1u;
            handle->dirty = 1u;
            flick_coll_stat_in_place();
            break;
        }
    }
    return true;
}

flick_hashring_t *flick_hashring_freeze(flick_hashring_transient_t *handle) {
    if (handle == NULL || handle->frozen != 0u || handle->token == 0u) { return NULL; }
    flick_ring_nodes_buf_t *nodes = handle->nodes;
    flick_ring_points_buf_t *pts = handle->dirty != 0u
        ? build_sorted_points(nodes, handle->base) : handle->orig_points;
    if (handle->dirty != 0u) {
        flick_rc_release(handle->orig_points != NULL ? &handle->orig_points->header : NULL);
    }
    double base = handle->base;
    handle->nodes = NULL;
    handle->orig_points = NULL;
    handle->dirty = 0u;
    handle->token = 0u;
    handle->frozen = 1u;
    return alloc_hashring(base, nodes, pts);
}

void flick_hashring_abort(flick_hashring_transient_t *handle) {
    if (handle == NULL) { return; }
    flick_ring_nodes_buf_t *nodes = handle->nodes;
    flick_ring_points_buf_t *pts = handle->orig_points;
    handle->nodes = NULL;
    handle->orig_points = NULL;
    handle->dirty = 0u;
    handle->token = 0u;
    handle->frozen = 1u;
    flick_rc_release(nodes != NULL ? &nodes->header : NULL);
    flick_rc_release(pts != NULL ? &pts->header : NULL);
}
