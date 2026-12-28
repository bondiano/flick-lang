/*
 * Contiguous dense typed arrays, immutable Lists (with zero-copy tail views),
 * and OwnedArray/Slice handles. Strictly freestanding C99 (zero libc under __wasm__).
 */
#include "flick_native.h"

#ifdef __wasm__
static void *arr_calloc(size_t count, size_t size) { return flick_wasm_calloc(count, size); }
static void arr_free(void *ptr) { flick_wasm_free(ptr); }
static void arr_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = s[i];
    }
}

static void arr_memzero(void *dst, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = 0u;
    }
}
#else
#include <stdlib.h>
#include <string.h>
static void *arr_calloc(size_t count, size_t size) { return calloc(count, size); }
static void arr_free(void *ptr) { free(ptr); }
static void arr_memcpy(void *dst, const void *src, size_t n) {
    if (n > 0u) {
        memcpy(dst, src, n);
    }
}

static void arr_memzero(void *dst, size_t n) {
    if (n > 0u) {
        memset(dst, 0, n);
    }
}
#endif

#define FLICK_LOCAL_INLINE_CAP 128u
static uint32_t g_local_region_depth = 0u;
static flick_array_t *g_local_inline[FLICK_LOCAL_INLINE_CAP];
static flick_array_t **g_local_extra = NULL;
static uint32_t g_local_len = 0u;
static uint32_t g_local_extra_cap = 0u;

static void local_region_track(flick_array_t *arr) {
    if (g_local_region_depth == 0u || arr == NULL || arr->elem_kind != (uint32_t)FLICK_ELEM_PTR) {
        return;
    }
    if ((arr->header.flags & (uint16_t)FLICK_FLAG_LOCAL_TRACKED) != 0u) {
        return;
    }
    arr->header.flags |= (uint16_t)FLICK_FLAG_LOCAL_TRACKED;
    (void)flick_rc_retain(&arr->header);
    if (g_local_len < FLICK_LOCAL_INLINE_CAP) {
        g_local_inline[g_local_len++] = arr;
        return;
    }
    uint32_t extra_idx = g_local_len - FLICK_LOCAL_INLINE_CAP;
    if (extra_idx >= g_local_extra_cap) {
        uint32_t next_cap = g_local_extra_cap == 0u ? 128u : g_local_extra_cap * 2u;
        flick_array_t **next = (flick_array_t **)arr_calloc((size_t)next_cap, sizeof(flick_array_t *));
        if (next == NULL) {
            return;
        }
        if (g_local_extra != NULL && extra_idx > 0u) {
            arr_memcpy(next, g_local_extra, (size_t)extra_idx * sizeof(flick_array_t *));
            arr_free(g_local_extra);
        }
        g_local_extra = next;
        g_local_extra_cap = next_cap;
    }
    g_local_extra[extra_idx] = arr;
    g_local_len += 1u;
}

void flick_local_region_enter(void) {
    g_local_region_depth += 1u;
}

void flick_local_region_exit(void) {
    if (g_local_region_depth == 0u) {
        return;
    }
    g_local_region_depth -= 1u;
    if (g_local_region_depth > 0u) {
        return;
    }
    /* Detach all managed slots in tracked mutable storage to break local handle cycles. */
    uint32_t count = g_local_len;
    g_local_len = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        flick_array_t *arr = i < FLICK_LOCAL_INLINE_CAP
            ? g_local_inline[i]
            : g_local_extra[i - FLICK_LOCAL_INLINE_CAP];
        if (i < FLICK_LOCAL_INLINE_CAP) {
            g_local_inline[i] = NULL;
        } else {
            g_local_extra[i - FLICK_LOCAL_INLINE_CAP] = NULL;
        }
        if (arr == NULL) {
            continue;
        }
        arr->header.flags &= (uint16_t)~(uint16_t)FLICK_FLAG_LOCAL_TRACKED;
        if (arr->owner == NULL && arr->elem_kind == (uint32_t)FLICK_ELEM_PTR && arr->data != NULL) {
            flick_header_t **slots = (flick_header_t **)arr->data;
            for (uint32_t j = 0u; j < arr->len; ++j) {
                flick_header_t *old = slots[j];
                slots[j] = NULL;
                if (old != NULL) {
                    flick_rc_release(old);
                }
            }
        }
        flick_rc_release(&arr->header);
    }
    if (g_local_extra != NULL) {
        arr_free(g_local_extra);
        g_local_extra = NULL;
        g_local_extra_cap = 0u;
    }
}

static size_t aligned_array_header_bytes(void) {
    return (sizeof(flick_array_t) + 7u) & ~(size_t)7u;
}

static void drop_array(flick_header_t *hdr) {
    flick_array_t *arr = (flick_array_t *)hdr;
    if (arr->owner != NULL) {
        flick_rc_release(&arr->owner->header);
        arr->owner = NULL;
        arr->data = NULL;
        return;
    }
    if (arr->elem_kind == (uint32_t)FLICK_ELEM_PTR && arr->data != NULL) {
        flick_header_t **slots = (flick_header_t **)arr->data;
        for (uint32_t i = 0u; i < arr->len; ++i) {
            flick_header_t *p = slots[i];
            slots[i] = NULL;
            if (p != NULL) {
                flick_rc_release(p);
            }
        }
    } else if (arr->elem_kind == (uint32_t)FLICK_ELEM_AGG_MANAGED
        && arr->elem_drop != NULL && arr->data != NULL)
    {
        for (uint32_t i = 0u; i < arr->len; ++i) {
            arr->elem_drop(arr->data + (size_t)i * (size_t)arr->elem_size);
        }
    }
}

static void retain_range(
    uint8_t *data,
    uint32_t count,
    uint32_t elem_size,
    uint32_t elem_kind,
    flick_elem_fn elem_retain
) {
    if (count == 0u || data == NULL) {
        return;
    }
    if (elem_kind == (uint32_t)FLICK_ELEM_PTR) {
        flick_header_t **slots = (flick_header_t **)data;
        for (uint32_t i = 0u; i < count; ++i) {
            if (slots[i] != NULL) {
                (void)flick_rc_retain(slots[i]);
            }
        }
    } else if (elem_kind == (uint32_t)FLICK_ELEM_AGG_MANAGED && elem_retain != NULL) {
        for (uint32_t i = 0u; i < count; ++i) {
            elem_retain(data + (size_t)i * (size_t)elem_size);
        }
    }
}

flick_array_t *flick_array_new_agg(
    uint32_t len,
    uint32_t cap,
    uint32_t elem_size,
    flick_elem_fn elem_drop,
    flick_elem_fn elem_retain,
    uint16_t tag
) {
    flick_array_t *arr = flick_array_new(
        len, cap, elem_size, (uint32_t)FLICK_ELEM_AGG_MANAGED, tag
    );
    if (arr != NULL) {
        arr->elem_drop = elem_drop;
        arr->elem_retain = elem_retain;
    }
    return arr;
}

flick_array_t *flick_array_new(
    uint32_t len,
    uint32_t cap,
    uint32_t elem_size,
    uint32_t elem_kind,
    uint16_t tag
) {
    if (cap < len) {
        cap = len;
    }
    if (elem_size == 0u) {
        elem_size = 1u;
    }
    size_t hdr_bytes = aligned_array_header_bytes();
    size_t payload_bytes = (size_t)cap * (size_t)elem_size;
    size_t total = hdr_bytes + payload_bytes;
    flick_array_t *arr = (flick_array_t *)flick_rc_alloc((uint32_t)total, tag, drop_array);
    if (arr == NULL) {
        return NULL;
    }
    arr->len = len;
    arr->elem_size = elem_size;
    arr->elem_kind = elem_kind;
    arr->cap = cap;
    arr->data = ((uint8_t *)arr) + hdr_bytes;
    arr->owner = NULL;
    arr->elem_drop = NULL;
    arr->elem_retain = NULL;
    if (elem_kind != (uint32_t)FLICK_ELEM_SCALAR && payload_bytes > 0u) {
        arr_memzero(arr->data, payload_bytes);
    }
    return arr;
}

flick_array_t *flick_array_clone(const flick_array_t *src, uint16_t tag) {
    if (src == NULL) {
        return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, tag);
    }
    flick_array_t *dst = flick_array_new(
        src->len,
        src->len,
        src->elem_size,
        src->elem_kind,
        tag
    );
    if (dst == NULL) {
        return NULL;
    }
    dst->elem_drop = src->elem_drop;
    dst->elem_retain = src->elem_retain;
    if (src->len > 0u && src->data != NULL) {
        arr_memcpy(dst->data, src->data, (size_t)src->len * (size_t)src->elem_size);
        retain_range(dst->data, dst->len, dst->elem_size, dst->elem_kind, dst->elem_retain);
    }
    return dst;
}

flick_array_t *flick_array_concat(const flick_array_t *lhs, const flick_array_t *rhs) {
    uint32_t l_len = lhs != NULL ? lhs->len : 0u;
    uint32_t r_len = rhs != NULL ? rhs->len : 0u;
    uint32_t elem_size = lhs != NULL ? lhs->elem_size : (rhs != NULL ? rhs->elem_size : 4u);
    uint32_t elem_kind = lhs != NULL ? lhs->elem_kind : (rhs != NULL ? rhs->elem_kind : 0u);
    flick_elem_fn edrop = (lhs != NULL && lhs->elem_drop != NULL)
        ? lhs->elem_drop : (rhs != NULL ? rhs->elem_drop : NULL);
    flick_elem_fn eret = (lhs != NULL && lhs->elem_retain != NULL)
        ? lhs->elem_retain : (rhs != NULL ? rhs->elem_retain : NULL);
    uint32_t total_len = l_len + r_len;
    flick_array_t *out = flick_array_new(
        total_len,
        total_len,
        elem_size,
        elem_kind,
        FLICK_TAG_LIST
    );
    if (out == NULL) {
        return NULL;
    }
    out->elem_drop = edrop;
    out->elem_retain = eret;
    if (l_len > 0u && lhs->data != NULL) {
        arr_memcpy(out->data, lhs->data, (size_t)l_len * (size_t)elem_size);
    }
    if (r_len > 0u && rhs->data != NULL) {
        arr_memcpy(
            out->data + (size_t)l_len * (size_t)elem_size,
            rhs->data,
            (size_t)r_len * (size_t)elem_size
        );
    }
    retain_range(out->data, total_len, elem_size, elem_kind, eret);
    return out;
}

flick_array_t *flick_array_concat_owned(flick_array_t *lhs, const flick_array_t *rhs) {
    uint32_t l_len = lhs != NULL ? lhs->len : 0u;
    uint32_t r_len = rhs != NULL ? rhs->len : 0u;
    if (r_len == 0u && lhs != NULL) {
        return lhs;
    }
    uint32_t elem_size = (l_len > 0u && lhs != NULL)
        ? lhs->elem_size
        : (rhs != NULL ? rhs->elem_size : (lhs != NULL ? lhs->elem_size : 4u));
    uint32_t elem_kind = (l_len > 0u && lhs != NULL)
        ? lhs->elem_kind
        : (rhs != NULL ? rhs->elem_kind : (lhs != NULL ? lhs->elem_kind : 0u));
    flick_elem_fn edrop = (lhs != NULL && lhs->elem_drop != NULL)
        ? lhs->elem_drop : (rhs != NULL ? rhs->elem_drop : NULL);
    flick_elem_fn eret = (lhs != NULL && lhs->elem_retain != NULL)
        ? lhs->elem_retain : (rhs != NULL ? rhs->elem_retain : NULL);
    uint32_t total_len = l_len + r_len;
    if (lhs != NULL
        && lhs->owner == NULL
        && flick_rc_is_unique(&lhs->header)
        && lhs->elem_size == elem_size
        && lhs->elem_kind == elem_kind)
    {
        if (lhs->elem_drop == NULL) { lhs->elem_drop = edrop; }
        if (lhs->elem_retain == NULL) { lhs->elem_retain = eret; }
        if (total_len <= lhs->cap && lhs->data != NULL) {
            uint8_t *dst = lhs->data + (size_t)l_len * (size_t)elem_size;
            arr_memcpy(dst, rhs->data, (size_t)r_len * (size_t)elem_size);
            retain_range(dst, r_len, elem_size, elem_kind, lhs->elem_retain);
            lhs->len = total_len;
            return lhs;
        }
        uint32_t next_cap = lhs->cap < 8u ? 16u : lhs->cap * 2u;
        while (next_cap < total_len) {
            next_cap = next_cap < (UINT32_MAX / 2u) ? next_cap * 2u : total_len;
        }
        flick_array_t *grown = flick_array_new(
            total_len, next_cap, elem_size, elem_kind, FLICK_TAG_LIST
        );
        if (grown == NULL) {
            flick_rc_release(&lhs->header);
            return NULL;
        }
        grown->elem_drop = edrop;
        grown->elem_retain = eret;
        if (l_len > 0u && lhs->data != NULL) {
            arr_memcpy(grown->data, lhs->data, (size_t)l_len * (size_t)elem_size);
        }
        uint8_t *rdst = grown->data + (size_t)l_len * (size_t)elem_size;
        arr_memcpy(rdst, rhs->data, (size_t)r_len * (size_t)elem_size);
        retain_range(rdst, r_len, elem_size, elem_kind, eret);
        if (elem_kind != (uint32_t)FLICK_ELEM_SCALAR) {
            /* Ownership of lhs slots transferred directly to grown. */
            lhs->len = 0u;
        }
        flick_rc_release(&lhs->header);
        return grown;
    }
    uint32_t cap = total_len;
    if (r_len <= 8u && total_len < (1u << 24)) {
        cap = total_len * 2u;
        if (cap < 16u) {
            cap = 16u;
        }
    }
    flick_array_t *out = flick_array_new(total_len, cap, elem_size, elem_kind, FLICK_TAG_LIST);
    if (out == NULL) {
        if (lhs != NULL) {
            flick_rc_release(&lhs->header);
        }
        return NULL;
    }
    out->elem_drop = edrop;
    out->elem_retain = eret;
    if (l_len > 0u && lhs->data != NULL) {
        arr_memcpy(out->data, lhs->data, (size_t)l_len * (size_t)elem_size);
    }
    if (r_len > 0u && rhs->data != NULL) {
        arr_memcpy(
            out->data + (size_t)l_len * (size_t)elem_size,
            rhs->data,
            (size_t)r_len * (size_t)elem_size
        );
    }
    retain_range(out->data, total_len, elem_size, elem_kind, eret);
    if (lhs != NULL) {
        flick_rc_release(&lhs->header);
    }
    return out;
}

flick_array_t *flick_array_tail_slice(flick_array_t *src, uint32_t skip) {
    if (src == NULL || skip >= src->len) {
        uint32_t elem_size = src != NULL ? src->elem_size : 4u;
        uint32_t elem_kind = src != NULL ? src->elem_kind : 0u;
        return flick_array_new(0u, 0u, elem_size, elem_kind, FLICK_TAG_LIST);
    }
    flick_array_t *root = src->owner != NULL ? src->owner : src;
    size_t hdr_bytes = aligned_array_header_bytes();
    flick_array_t *view = (flick_array_t *)flick_rc_alloc(
        (uint32_t)hdr_bytes,
        FLICK_TAG_LIST,
        drop_array
    );
    if (view == NULL) {
        return NULL;
    }
    (void)flick_rc_retain(&root->header);
    view->len = src->len - skip;
    view->elem_size = src->elem_size;
    view->elem_kind = src->elem_kind;
    view->cap = view->len;
    view->data = src->data + (size_t)skip * (size_t)src->elem_size;
    view->owner = root;
    view->elem_drop = src->elem_drop;
    view->elem_retain = src->elem_retain;
    return view;
}

flick_array_t *flick_array_push_bytes(flick_array_t *arr, const void *elem_ptr) {
    if (arr == NULL) {
        return NULL;
    }
    if (arr->owner == NULL && flick_rc_is_unique(&arr->header) && arr->len < arr->cap) {
        arr_memcpy(
            arr->data + (size_t)arr->len * (size_t)arr->elem_size,
            elem_ptr,
            (size_t)arr->elem_size
        );
        arr->len += 1u;
        return arr;
    }
    uint32_t next_cap = arr->cap == 0u ? 8u : arr->cap * 2u;
    if (next_cap <= arr->len) {
        next_cap = arr->len + 1u;
    }
    flick_array_t *grown = flick_array_new(
        arr->len,
        next_cap,
        arr->elem_size,
        arr->elem_kind,
        arr->header.tag
    );
    if (grown == NULL) {
        return NULL;
    }
    grown->elem_drop = arr->elem_drop;
    grown->elem_retain = arr->elem_retain;
    if (arr->len > 0u && arr->data != NULL) {
        arr_memcpy(grown->data, arr->data, (size_t)arr->len * (size_t)arr->elem_size);
        if (arr->owner == NULL && flick_rc_is_unique(&arr->header)
            && arr->elem_kind != (uint32_t)FLICK_ELEM_SCALAR)
        {
            arr->len = 0u;
        } else {
            retain_range(
                grown->data, arr->len, grown->elem_size, grown->elem_kind, grown->elem_retain
            );
        }
    }
    arr_memcpy(
        grown->data + (size_t)grown->len * (size_t)grown->elem_size,
        elem_ptr,
        (size_t)grown->elem_size
    );
    grown->len += 1u;
    flick_rc_release(&arr->header);
    return grown;
}

uint32_t flick_array_len(const flick_array_t *arr) {
    return arr != NULL ? arr->len : 0u;
}

void flick_array_set_len(flick_array_t *arr, uint32_t new_len) {
    if (arr != NULL && arr->owner == NULL && new_len <= arr->cap) {
        arr->len = new_len;
    }
}

uint8_t *flick_array_data(const flick_array_t *arr) {
    return arr != NULL ? arr->data : NULL;
}

void flick_array_store_ptr(flick_array_t *arr, uint32_t index, flick_header_t *val) {
    if (arr == NULL || index >= arr->len || arr->data == NULL) {
        if (val != NULL) {
            flick_rc_release(val);
        }
        return;
    }
    local_region_track(arr);
    flick_header_t **slots = (flick_header_t **)arr->data;
    flick_header_t *old = slots[index];
    slots[index] = val;
    if (old != NULL) {
        flick_rc_release(old);
    }
}

flick_header_t *flick_array_load_ptr_retained(const flick_array_t *arr, uint32_t index) {
    if (arr == NULL || index >= arr->len || arr->data == NULL) {
        return NULL;
    }
    flick_header_t *const *slots = (flick_header_t *const *)arr->data;
    flick_header_t *val = slots[index];
    if (val != NULL) {
        (void)flick_rc_retain(val);
    }
    return val;
}

flick_ref_t *flick_ref_make_ptr(flick_header_t *initial) {
    return flick_ref_new(initial != NULL ? flick_val_obj(initial) : flick_val_unit());
}

flick_header_t *flick_ref_get_ptr(const flick_ref_t *ref) {
    flick_val_t v = flick_ref_get_retained(ref);
    return v.kind == FLICK_VAL_OBJ ? v.as.obj : NULL;
}

void flick_ref_set_ptr(flick_ref_t *ref, flick_header_t *next_val) {
    flick_ref_set(ref, next_val != NULL ? flick_val_obj(next_val) : flick_val_unit());
}

static void drop_owned_array(flick_header_t *hdr) {
    flick_owned_array_t *oa = (flick_owned_array_t *)hdr;
    if (oa->backing != NULL) {
        flick_rc_release(&oa->backing->header);
        oa->backing = NULL;
    }
}

flick_owned_array_t *flick_owned_new(flick_array_t *backing, uint32_t start, uint32_t end) {
    flick_owned_array_t *oa = (flick_owned_array_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_owned_array_t),
        FLICK_TAG_OWNED_ARRAY,
        drop_owned_array
    );
    if (oa == NULL) {
        if (backing != NULL) {
            flick_rc_release(&backing->header);
        }
        return NULL;
    }
    oa->backing = backing;
    oa->start = start;
    oa->end = end;
    return oa;
}

uint32_t flick_owned_len(const flick_owned_array_t *arr) {
    return (arr == NULL || arr->end < arr->start) ? 0u : (arr->end - arr->start);
}

uint32_t flick_owned_start(const flick_owned_array_t *arr) { return arr != NULL ? arr->start : 0u; }
uint32_t flick_owned_end(const flick_owned_array_t *arr) { return arr != NULL ? arr->end : 0u; }
flick_array_t *flick_owned_backing(const flick_owned_array_t *arr) { return arr != NULL ? arr->backing : NULL; }

uint8_t *flick_owned_data_ptr(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL || arr->backing->data == NULL) { return NULL; }
    return arr->backing->data + (size_t)arr->start * (size_t)arr->backing->elem_size;
}

flick_owned_array_t *flick_owned_slice_view(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL) { return NULL; }
    (void)flick_rc_retain(&arr->backing->header);
    return flick_owned_new(arr->backing, arr->start, arr->end);
}

flick_array_t *flick_owned_to_list(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL) {
        return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    }
    uint32_t len = flick_owned_len(arr);
    flick_array_t *b = arr->backing;
    flick_array_t *out = flick_array_new(len, len, b->elem_size, b->elem_kind, FLICK_TAG_LIST);
    if (out == NULL) { return NULL; }
    if (len > 0u && b->data != NULL) {
        arr_memcpy(out->data, b->data + (size_t)arr->start * (size_t)b->elem_size, (size_t)len * (size_t)b->elem_size);
        if (b->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **slots = (flick_header_t **)out->data;
            for (uint32_t i = 0u; i < len; ++i) {
                if (slots[i] != NULL) { (void)flick_rc_retain(slots[i]); }
            }
        }
    }
    return out;
}

/* Returns: 0 = adjacent join OK, 1 = UnrelatedBacking, 2 = Overlapping, 3 = Reordered, 4 = NonAdjacent. */
int32_t flick_owned_join_check(const flick_owned_array_t *lhs, const flick_owned_array_t *rhs) {
    if (lhs == NULL || rhs == NULL || lhs->backing != rhs->backing) { return 1; }
    if (lhs->end == rhs->start) { return 0; }
    if (lhs->start < rhs->end && rhs->start < lhs->end) { return 2; }
    return lhs->start >= rhs->end ? 3 : 4;
}
