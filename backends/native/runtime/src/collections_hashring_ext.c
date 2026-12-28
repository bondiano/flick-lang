/* Freestanding C99 extended `HashRing` operations (`make_with_key`, `key_fn`,
 * `get_shards`) (#2563).
 *
 * Strictly freestanding C99 (zero libc/malloc/OS calls; 0 Wasm imports).
 */
#include "collections_hashring_internal.h"
#include "flick_native_ext.h"

flick_hashring_t *flick_hashring_make_with_key(int32_t base_weight, flick_header_t *key_fn) {
    double base = (double)base_weight;
    if (base < 1.0) {
        base = 1.0;
    }
    flick_header_t *kf = key_fn != NULL ? flick_rc_retain(key_fn) : NULL;
    return flick_hashring_alloc_internal(base, NULL, NULL, kf);
}

flick_header_t *flick_hashring_key_fn(const flick_hashring_t *ring) {
    return ring != NULL ? ring->key_fn : NULL;
}

flick_header_t *flick_hashring_transient_key_fn(const flick_hashring_transient_t *handle) {
    return handle != NULL ? handle->key_fn : NULL;
}

static int32_t hash_shard_key(uint32_t shard) {
    uint16_t digits[16];
    uint32_t dlen = 0u;
    uint32_t v = shard;
    do {
        digits[dlen++] = (uint16_t)('0' + (v % 10u));
        v /= 10u;
    } while (v > 0u);
    uint32_t h = 5381u;
    for (uint32_t i = 0u; i < dlen; ++i) {
        h = (h * 33u) ^ (uint32_t)digits[i];
    }
    /* Reverse of "shard-": '-', 'd', 'r', 'a', 'h', 's' */
    static const uint16_t rev_prefix[6] = { '-', 'd', 'r', 'a', 'h', 's' };
    for (uint32_t i = 0u; i < 6u; ++i) {
        h = (h * 33u) ^ (uint32_t)rev_prefix[i];
    }
    return (int32_t)flick_hash_optimize_u32(h);
}

static uint32_t ring_lower_pts(const flick_ring_points_buf_t *pts, int32_t target) {
    uint32_t lo = 0u;
    uint32_t hi = pts->len;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (pts->items[mid].hash >= target) {
            hi = mid;
        } else {
            lo = mid + 1u;
        }
    }
    return lo;
}

static uint32_t ring_nearest_any_pts(const flick_ring_points_buf_t *pts, int32_t target) {
    uint32_t len = pts->len;
    uint32_t lo = ring_lower_pts(pts, target);
    uint32_t first = (lo == len) ? (len - 1u) : lo;
    if (lo > 0u) {
        double d_first = (double)pts->items[first].hash - (double)target;
        double d_prev = (double)pts->items[lo - 1u].hash - (double)target;
        if (d_first < 0.0) {
            d_first = -d_first;
        }
        if (d_prev < 0.0) {
            d_prev = -d_prev;
        }
        if (d_prev < d_first) {
            return lo - 1u;
        }
    }
    return first;
}

static uint32_t ring_nearest_excl_pts(
    const flick_ring_points_buf_t *pts,
    int32_t target,
    const int32_t *counts
) {
    uint32_t len = pts->len;
    uint32_t lo = ring_lower_pts(pts, target);
    uint32_t first = (lo == len) ? (len - 1u) : lo;
    if (counts[pts->items[first].node_idx] >= 0) {
        return first;
    }
    uint32_t limit = lo > (len - lo) ? lo : (len - lo);
    for (uint32_t step = 1u; step <= limit; ++step) {
        if (step <= lo) {
            uint32_t left = lo - step;
            if (left < len && counts[pts->items[left].node_idx] >= 0) {
                return left;
            }
        }
        uint32_t right = lo + step;
        if (right < len && counts[pts->items[right].node_idx] >= 0) {
            return right;
        }
    }
    return first;
}

typedef struct shard_cand {
    double dist;
    uint32_t shard;
    uint32_t at;
} shard_cand_t;

static bool cand_less(shard_cand_t a, shard_cand_t b) {
    if (a.dist < b.dist) {
        return true;
    }
    if (a.dist > b.dist) {
        return false;
    }
    return a.shard < b.shard;
}

static void cand_sift_down(shard_cand_t *arr, uint32_t root, uint32_t end) {
    while (root * 2u + 1u < end) {
        uint32_t ch = root * 2u + 1u;
        if (ch + 1u < end && cand_less(arr[ch], arr[ch + 1u])) {
            ch += 1u;
        }
        if (cand_less(arr[root], arr[ch])) {
            shard_cand_t tmp = arr[root];
            arr[root] = arr[ch];
            arr[ch] = tmp;
            root = ch;
        } else {
            break;
        }
    }
}

static void u32_sift_down(uint32_t *arr, uint32_t root, uint32_t end) {
    while (root * 2u + 1u < end) {
        uint32_t ch = root * 2u + 1u;
        if (ch + 1u < end && arr[ch] < arr[ch + 1u]) {
            ch += 1u;
        }
        if (arr[root] < arr[ch]) {
            uint32_t tmp = arr[root];
            arr[root] = arr[ch];
            arr[ch] = tmp;
            root = ch;
        } else {
            break;
        }
    }
}

static double floor_nonneg(double x) {
    int64_t i = (int64_t)x;
    return (double)i;
}

static double ring_sorted_total_weight(const flick_ring_nodes_buf_t *nodes) {
    uint32_t n = nodes->len;
    if (n == 0u) {
        return 0.0;
    }
    uint32_t bytes = (uint32_t)(sizeof(flick_header_t) + (size_t)n * sizeof(uint32_t));
    flick_header_t *hdr = flick_rc_alloc(bytes, FLICK_TAG_BOX, NULL);
    if (hdr == NULL) {
        double sum = 0.0;
        for (uint32_t i = 0u; i < n; ++i) {
            sum += nodes->items[i].weight;
        }
        return sum;
    }
    uint32_t *ord = (uint32_t *)(hdr + 1);
    for (uint32_t i = 0u; i < n; ++i) {
        ord[i] = i;
    }
    for (uint32_t i = 1u; i < n; ++i) {
        uint32_t key = ord[i];
        uint32_t j = i;
        while (j > 0u && flick_utf16_cmp(nodes->items[ord[j - 1u]].name, nodes->items[key].name) > 0) {
            ord[j] = ord[j - 1u];
            j -= 1u;
        }
        ord[j] = key;
    }
    double sum = 0.0;
    for (uint32_t i = 0u; i < n; ++i) {
        sum += nodes->items[ord[i]].weight;
    }
    flick_rc_release(hdr);
    return sum;
}

flick_array_t *flick_hashring_get_shards(
    const flick_hashring_t *ring,
    int32_t requested,
    int32_t elem_size,
    int32_t elem_kind
) {
    if (ring == NULL || ring->nodes == NULL || ring->points == NULL || ring->points->len == 0u) {
        return NULL;
    }
    uint32_t count = requested > 0 ? (uint32_t)requested : 0u;
    flick_array_t *out = flick_array_new(
        count, count, (uint32_t)elem_size, (uint32_t)elem_kind, FLICK_TAG_LIST
    );
    if (out == NULL || count == 0u) {
        return out;
    }
    uint32_t n_nodes = ring->nodes->len;
    double total = ring_sorted_total_weight(ring->nodes);
    double count_f = (double)count;

    size_t off_cands = sizeof(flick_header_t);
    size_t off_left = off_cands + (size_t)count * sizeof(shard_cand_t);
    size_t off_assign = off_left + (size_t)count * sizeof(uint32_t);
    size_t off_counts = off_assign + (size_t)count * sizeof(uint32_t);
    size_t total_sz = off_counts + (size_t)n_nodes * sizeof(int32_t);
    flick_header_t *scratch = flick_rc_alloc((uint32_t)total_sz, FLICK_TAG_BOX, NULL);
    if (scratch == NULL) {
        flick_array_set_len(out, 0u);
        flick_rc_release((flick_header_t *)out);
        return NULL;
    }
    unsigned char *base_p = (unsigned char *)scratch;
    shard_cand_t *cands = (shard_cand_t *)(base_p + off_cands);
    uint32_t *left = (uint32_t *)(base_p + off_left);
    uint32_t *assigned = (uint32_t *)(base_p + off_assign);
    int32_t *counts = (int32_t *)(base_p + off_counts);
    for (uint32_t i = 0u; i < n_nodes; ++i) {
        counts[i] = 0;
    }

    for (uint32_t s = 0u; s < count; ++s) {
        int32_t spot = hash_shard_key(s);
        uint32_t at = ring_nearest_any_pts(ring->points, spot);
        double d = (double)ring->points->items[at].hash - (double)spot;
        if (d < 0.0) {
            d = -d;
        }
        cands[s].dist = d;
        cands[s].shard = s;
        cands[s].at = at;
    }
    if (count > 1u) {
        for (uint32_t st = count / 2u; st > 0u; --st) {
            cand_sift_down(cands, st - 1u, count);
        }
        for (uint32_t en = count - 1u; en > 0u; --en) {
            shard_cand_t tmp = cands[0];
            cands[0] = cands[en];
            cands[en] = tmp;
            cand_sift_down(cands, 0u, en);
        }
    }

    uint32_t full_count = 0u;
    uint32_t left_len = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        uint32_t nidx = ring->points->items[cands[i].at].node_idx;
        int32_t prev = counts[nidx];
        if (prev < 0) {
            left[left_len++] = cands[i].shard;
            continue;
        }
        int32_t has = prev + 1;
        double share = floor_nonneg(count_f * (ring->nodes->items[nidx].weight / total));
        if (share < 1.0) {
            share = 1.0;
        }
        if ((double)has >= share) {
            counts[nidx] = -1;
            full_count += 1u;
        } else {
            counts[nidx] = has;
        }
        assigned[cands[i].shard] = nidx;
    }

    if (left_len > 1u) {
        for (uint32_t st = left_len / 2u; st > 0u; --st) {
            u32_sift_down(left, st - 1u, left_len);
        }
        for (uint32_t en = left_len - 1u; en > 0u; --en) {
            uint32_t tmp = left[0];
            left[0] = left[en];
            left[en] = tmp;
            u32_sift_down(left, 0u, en);
        }
    }

    for (uint32_t i = 0u; i < left_len; ++i) {
        uint32_t s = left[i];
        int32_t spot = hash_shard_key(s);
        uint32_t at = (full_count == n_nodes)
            ? ring_nearest_any_pts(ring->points, spot)
            : ring_nearest_excl_pts(ring->points, spot, counts);
        uint32_t nidx = ring->points->items[at].node_idx;
        int32_t prev = counts[nidx];
        if (prev >= 0) {
            int32_t has = prev + 1;
            double share = floor_nonneg(count_f * (ring->nodes->items[nidx].weight / total));
            if (share < 1.0) {
                share = 1.0;
            }
            if ((double)has >= share) {
                counts[nidx] = -1;
                full_count += 1u;
            } else {
                counts[nidx] = has;
            }
        }
        assigned[s] = nidx;
    }

    void *data = flick_array_data(out);
    for (uint32_t s = 0u; s < count; ++s) {
        flick_val_t nv = ring->nodes->items[assigned[s]].node;
        if (elem_kind == 1) {
            flick_val_t r = flick_val_retain(nv);
            ((void **)data)[s] = (void *)(uintptr_t)flick_val_to_raw_bits(r);
        } else if (elem_size == 8) {
            ((uint64_t *)data)[s] = flick_val_to_raw_bits(nv);
        } else if (elem_size == 4) {
            ((uint32_t *)data)[s] = (uint32_t)flick_val_to_raw_bits(nv);
        } else if (elem_size == 2) {
            ((uint16_t *)data)[s] = (uint16_t)flick_val_to_raw_bits(nv);
        } else {
            ((uint8_t *)data)[s] = (uint8_t)flick_val_to_raw_bits(nv);
        }
    }
    flick_rc_release(scratch);
    return out;
}
