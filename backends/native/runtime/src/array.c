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
    }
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
    if (elem_kind == (uint32_t)FLICK_ELEM_PTR && payload_bytes > 0u) {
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
    if (src->len > 0u && src->data != NULL) {
        arr_memcpy(dst->data, src->data, (size_t)src->len * (size_t)src->elem_size);
        if (src->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **slots = (flick_header_t **)dst->data;
            for (uint32_t i = 0u; i < dst->len; ++i) {
                if (slots[i] != NULL) {
                    (void)flick_rc_retain(slots[i]);
                }
            }
        }
    }
    return dst;
}

flick_array_t *flick_array_concat(const flick_array_t *lhs, const flick_array_t *rhs) {
    uint32_t l_len = lhs != NULL ? lhs->len : 0u;
    uint32_t r_len = rhs != NULL ? rhs->len : 0u;
    uint32_t elem_size = lhs != NULL ? lhs->elem_size : (rhs != NULL ? rhs->elem_size : 4u);
    uint32_t elem_kind = lhs != NULL ? lhs->elem_kind : (rhs != NULL ? rhs->elem_kind : 0u);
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
    if (elem_kind == (uint32_t)FLICK_ELEM_PTR && total_len > 0u) {
        flick_header_t **slots = (flick_header_t **)out->data;
        for (uint32_t i = 0u; i < total_len; ++i) {
            if (slots[i] != NULL) {
                (void)flick_rc_retain(slots[i]);
            }
        }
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
    if (arr->len > 0u && arr->data != NULL) {
        arr_memcpy(grown->data, arr->data, (size_t)arr->len * (size_t)arr->elem_size);
        if (arr->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **slots = (flick_header_t **)grown->data;
            for (uint32_t i = 0u; i < arr->len; ++i) {
                if (slots[i] != NULL) {
                    (void)flick_rc_retain(slots[i]);
                }
            }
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
    if (arr == NULL || arr->end < arr->start) {
        return 0u;
    }
    return arr->end - arr->start;
}

uint32_t flick_owned_start(const flick_owned_array_t *arr) {
    return arr != NULL ? arr->start : 0u;
}

uint32_t flick_owned_end(const flick_owned_array_t *arr) {
    return arr != NULL ? arr->end : 0u;
}

flick_array_t *flick_owned_backing(const flick_owned_array_t *arr) {
    return arr != NULL ? arr->backing : NULL;
}

uint8_t *flick_owned_data_ptr(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL || arr->backing->data == NULL) {
        return NULL;
    }
    return arr->backing->data + (size_t)arr->start * (size_t)arr->backing->elem_size;
}

flick_owned_array_t *flick_owned_slice_view(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL) {
        return NULL;
    }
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
    if (out == NULL) {
        return NULL;
    }
    if (len > 0u && b->data != NULL) {
        arr_memcpy(
            out->data,
            b->data + (size_t)arr->start * (size_t)b->elem_size,
            (size_t)len * (size_t)b->elem_size
        );
        if (b->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **slots = (flick_header_t **)out->data;
            for (uint32_t i = 0u; i < len; ++i) {
                if (slots[i] != NULL) {
                    (void)flick_rc_retain(slots[i]);
                }
            }
        }
    }
    return out;
}

/*
 * Returns: 0 = adjacent join OK, 1 = UnrelatedBacking, 2 = Overlapping,
 * 3 = Reordered, 4 = NonAdjacent. Matches OwnedArray.Core.JoinError order.
 */
int32_t flick_owned_join_check(const flick_owned_array_t *lhs, const flick_owned_array_t *rhs) {
    if (lhs == NULL || rhs == NULL || lhs->backing != rhs->backing) {
        return 1;
    }
    if (lhs->end == rhs->start) {
        return 0;
    }
    if (lhs->start < rhs->end && rhs->start < lhs->end) {
        return 2;
    }
    if (lhs->start >= rhs->end) {
        return 3;
    }
    return 4;
}
