/* Dense typed arrays, immutable Lists (zero-copy tail views), OwnedArray/Slice. */
#include "flick_native.h"

#ifdef __wasm__
static void *arr_calloc(size_t count, size_t size) { return flick_wasm_calloc(count, size); }
static void arr_free(void *ptr) { flick_wasm_free(ptr); }
static void arr_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst; const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) d[i] = s[i];
}
static void arr_memzero(void *dst, size_t n) {
    uint8_t *d = (uint8_t *)dst; for (size_t i = 0u; i < n; ++i) d[i] = 0u;
}
#else
#include <stdlib.h>
#include <string.h>
static void *arr_calloc(size_t count, size_t size) { return calloc(count, size); }
static void arr_free(void *ptr) { free(ptr); }
static void arr_memcpy(void *dst, const void *src, size_t n) { if (n > 0u) memcpy(dst, src, n); }
static void arr_memzero(void *dst, size_t n) { if (n > 0u) memset(dst, 0, n); }
#endif

#define FLICK_LOCAL_INLINE_CAP 128u
static uint32_t g_local_region_depth = 0u;
static flick_array_t *g_local_inline[FLICK_LOCAL_INLINE_CAP];
static flick_array_t **g_local_extra = NULL;
static uint32_t g_local_len = 0u;
static uint32_t g_local_extra_cap = 0u;

static void local_region_track(flick_array_t *arr) {
    if (g_local_region_depth == 0u || arr == NULL
        || arr->header.tag != (uint16_t)FLICK_TAG_ARRAY
        || arr->elem_kind != (uint32_t)FLICK_ELEM_PTR) {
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

void flick_local_region_enter(void) { g_local_region_depth += 1u; }

void flick_local_region_exit(void) {
    if (g_local_region_depth == 0u || --g_local_region_depth > 0u) return;
    /* Detach managed slots in tracked mutable storage to break local handle cycles. */
    uint32_t count = g_local_len;
    g_local_len = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        flick_array_t *arr = i < FLICK_LOCAL_INLINE_CAP ? g_local_inline[i] : g_local_extra[i - FLICK_LOCAL_INLINE_CAP];
        if (i < FLICK_LOCAL_INLINE_CAP) g_local_inline[i] = NULL;
        else g_local_extra[i - FLICK_LOCAL_INLINE_CAP] = NULL;
        if (arr == NULL) continue;
        arr->header.flags &= (uint16_t)~(uint16_t)FLICK_FLAG_LOCAL_TRACKED;
        if (arr->owner == NULL && arr->elem_kind == (uint32_t)FLICK_ELEM_PTR && arr->data != NULL) {
            flick_header_t **slots = (flick_header_t **)arr->data;
            for (uint32_t j = 0u; j < arr->len; ++j) {
                flick_header_t *old = slots[j];
                slots[j] = NULL;
                if (old != NULL) flick_rc_release(old);
            }
        }
        flick_rc_release(&arr->header);
    }
    if (g_local_extra != NULL) { arr_free(g_local_extra); g_local_extra = NULL; g_local_extra_cap = 0u; }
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
    uint32_t len, uint32_t cap, uint32_t elem_size,
    flick_elem_fn elem_drop, flick_elem_fn elem_retain, uint16_t tag
) {
    flick_array_t *arr = flick_array_new(len, cap, elem_size, (uint32_t)FLICK_ELEM_AGG_MANAGED, tag);
    if (arr != NULL) { arr->elem_drop = elem_drop; arr->elem_retain = elem_retain; }
    return arr;
}

flick_array_t *flick_array_new(
    uint32_t len, uint32_t cap, uint32_t elem_size, uint32_t elem_kind, uint16_t tag
) {
    if (cap < len) cap = len;
    if (elem_size == 0u) elem_size = 1u;
    size_t hdr_bytes = aligned_array_header_bytes();
    size_t payload_bytes = (size_t)cap * (size_t)elem_size;
    flick_array_t *arr = (flick_array_t *)flick_rc_alloc((uint32_t)(hdr_bytes + payload_bytes), tag, drop_array);
    if (arr == NULL) return NULL;
    arr->len = len; arr->elem_size = elem_size; arr->elem_kind = elem_kind; arr->cap = cap;
    arr->data = ((uint8_t *)arr) + hdr_bytes; arr->owner = NULL;
    arr->elem_drop = NULL; arr->elem_retain = NULL; arr->elem_box = NULL; arr->field_keys = NULL;
    if (elem_kind != (uint32_t)FLICK_ELEM_SCALAR && payload_bytes > 0u) arr_memzero(arr->data, payload_bytes);
    return arr;
}

void flick_array_set_field_keys(flick_array_t *arr, const char *const *keys) {
    if (arr != NULL) arr->field_keys = keys;
}

flick_array_t *flick_array_clone(const flick_array_t *src, uint16_t tag) {
    if (src == NULL) return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, tag);
    flick_array_t *dst = flick_array_new(src->len, src->len, src->elem_size, src->elem_kind, tag);
    if (dst == NULL) return NULL;
    dst->elem_drop = src->elem_drop; dst->elem_retain = src->elem_retain;
    dst->elem_box = src->elem_box; dst->field_keys = src->field_keys;
    if (src->len > 0u && src->data != NULL) {
        arr_memcpy(dst->data, src->data, (size_t)src->len * (size_t)src->elem_size);
        retain_range(dst->data, dst->len, dst->elem_size, dst->elem_kind, dst->elem_retain);
    }
    return dst;
}

static flick_array_t *concat_boxed_mixed(const flick_array_t *lhs, const flick_array_t *rhs) {
    uint32_t l_len = lhs ? lhs->len : 0u, r_len = rhs ? rhs->len : 0u, total = l_len + r_len;
    flick_array_t *out = flick_array_new(total, total, (uint32_t)sizeof(void *), (uint32_t)FLICK_ELEM_PTR, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    flick_header_t **dst = (flick_header_t **)out->data;
    for (uint32_t i = 0u; i < l_len; ++i) dst[i] = flick_array_load_ptr_retained(lhs, i);
    for (uint32_t i = 0u; i < r_len; ++i) dst[l_len + i] = flick_array_load_ptr_retained(rhs, i);
    return out;
}

flick_array_t *flick_array_concat(const flick_array_t *lhs, const flick_array_t *rhs) {
    uint32_t l_len = lhs ? lhs->len : 0u, r_len = rhs ? rhs->len : 0u;
    if (l_len > 0u && r_len > 0u && (lhs->elem_kind != rhs->elem_kind || lhs->elem_size != rhs->elem_size)) {
        return concat_boxed_mixed(lhs, rhs);
    }
    const flick_array_t *m = l_len ? lhs : (r_len ? rhs : (lhs ? lhs : rhs));
    uint32_t es = m ? m->elem_size : 4u, ek = m ? m->elem_kind : 0u;
    flick_elem_fn ed = (m && m->elem_drop) ? m->elem_drop : (lhs && lhs->elem_drop ? lhs->elem_drop : (rhs ? rhs->elem_drop : NULL));
    flick_elem_fn er = (m && m->elem_retain) ? m->elem_retain : (lhs && lhs->elem_retain ? lhs->elem_retain : (rhs ? rhs->elem_retain : NULL));
    flick_elem_box_fn eb = (m && m->elem_box) ? m->elem_box : (lhs && lhs->elem_box ? lhs->elem_box : (rhs ? rhs->elem_box : NULL));
    uint32_t total = l_len + r_len;
    flick_array_t *out = flick_array_new(total, total, es, ek, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    out->elem_drop = ed; out->elem_retain = er; out->elem_box = eb;
    if (l_len && lhs->data) arr_memcpy(out->data, lhs->data, (size_t)l_len * es);
    if (r_len && rhs->data) arr_memcpy(out->data + (size_t)l_len * es, rhs->data, (size_t)r_len * es);
    retain_range(out->data, total, es, ek, er);
    return out;
}

flick_array_t *flick_array_concat_owned(flick_array_t *lhs, const flick_array_t *rhs) {
    uint32_t l_len = lhs ? lhs->len : 0u, r_len = rhs ? rhs->len : 0u;
    if (r_len == 0u && lhs != NULL) return lhs;
    if (l_len > 0u && r_len > 0u && (lhs->elem_kind != rhs->elem_kind || lhs->elem_size != rhs->elem_size)) {
        flick_array_t *mixed = concat_boxed_mixed(lhs, rhs);
        flick_rc_release(&lhs->header);
        return mixed;
    }
    const flick_array_t *meta = l_len ? lhs : (rhs ? rhs : lhs);
    uint32_t es = meta ? meta->elem_size : 4u, ek = meta ? meta->elem_kind : 0u;
    flick_elem_fn ed = (meta && meta->elem_drop) ? meta->elem_drop : (rhs ? rhs->elem_drop : NULL);
    flick_elem_fn er = (meta && meta->elem_retain) ? meta->elem_retain : (rhs ? rhs->elem_retain : NULL);
    flick_elem_box_fn eb = (meta && meta->elem_box) ? meta->elem_box : (rhs ? rhs->elem_box : NULL);
    uint32_t total = l_len + r_len;
    if (lhs && !lhs->owner && flick_rc_is_unique(&lhs->header) && lhs->elem_size == es && lhs->elem_kind == ek) {
        if (!lhs->elem_drop) lhs->elem_drop = ed;
        if (!lhs->elem_retain) lhs->elem_retain = er;
        if (!lhs->elem_box) lhs->elem_box = eb;
        if (total <= lhs->cap && lhs->data) {
            uint8_t *dst = lhs->data + (size_t)l_len * es;
            arr_memcpy(dst, rhs->data, (size_t)r_len * es);
            retain_range(dst, r_len, es, ek, lhs->elem_retain);
            lhs->len = total;
            return lhs;
        }
        uint32_t cap = lhs->cap < 8u ? 16u : lhs->cap * 2u;
        while (cap < total) cap = cap < (UINT32_MAX / 2u) ? cap * 2u : total;
        flick_array_t *g = flick_array_new(total, cap, es, ek, FLICK_TAG_LIST);
        if (!g) { flick_rc_release(&lhs->header); return NULL; }
        g->elem_drop = ed; g->elem_retain = er; g->elem_box = eb;
        if (l_len && lhs->data) arr_memcpy(g->data, lhs->data, (size_t)l_len * es);
        uint8_t *rdst = g->data + (size_t)l_len * es;
        arr_memcpy(rdst, rhs->data, (size_t)r_len * es);
        retain_range(rdst, r_len, es, ek, er);
        if (ek != (uint32_t)FLICK_ELEM_SCALAR) lhs->len = 0u;
        flick_rc_release(&lhs->header);
        return g;
    }
    uint32_t cap = (r_len <= 8u && total < (1u << 24)) ? (total * 2u < 16u ? 16u : total * 2u) : total;
    flick_array_t *out = flick_array_new(total, cap, es, ek, FLICK_TAG_LIST);
    if (!out) { if (lhs) flick_rc_release(&lhs->header); return NULL; }
    out->elem_drop = ed; out->elem_retain = er; out->elem_box = eb;
    if (l_len && lhs->data) arr_memcpy(out->data, lhs->data, (size_t)l_len * es);
    if (r_len && rhs->data) arr_memcpy(out->data + (size_t)l_len * es, rhs->data, (size_t)r_len * es);
    retain_range(out->data, total, es, ek, er);
    if (lhs) flick_rc_release(&lhs->header);
    return out;
}

flick_array_t *flick_array_tail_slice(flick_array_t *src, uint32_t skip) {
    if (src == NULL || skip >= src->len) {
        return flick_array_new(0u, 0u, src != NULL ? src->elem_size : 4u, src != NULL ? src->elem_kind : 0u, FLICK_TAG_LIST);
    }
    flick_array_t *root = src->owner != NULL ? src->owner : src;
    flick_array_t *view = (flick_array_t *)flick_rc_alloc((uint32_t)aligned_array_header_bytes(), FLICK_TAG_LIST, drop_array);
    if (view == NULL) return NULL;
    (void)flick_rc_retain(&root->header);
    view->len = src->len - skip; view->elem_size = src->elem_size; view->elem_kind = src->elem_kind;
    view->cap = view->len; view->data = src->data + (size_t)skip * (size_t)src->elem_size;
    view->owner = root; view->elem_drop = src->elem_drop; view->elem_retain = src->elem_retain; view->elem_box = src->elem_box;
    return view;
}

flick_array_t *flick_array_push_bytes(flick_array_t *arr, const void *elem_ptr) {
    if (arr == NULL) return NULL;
    if (arr->owner == NULL && flick_rc_is_unique(&arr->header) && arr->len < arr->cap) {
        arr_memcpy(arr->data + (size_t)arr->len * (size_t)arr->elem_size, elem_ptr, (size_t)arr->elem_size);
        arr->len += 1u;
        return arr;
    }
    uint32_t next_cap = arr->cap == 0u ? 8u : arr->cap * 2u;
    if (next_cap <= arr->len) next_cap = arr->len + 1u;
    flick_array_t *grown = flick_array_new(arr->len, next_cap, arr->elem_size, arr->elem_kind, arr->header.tag);
    if (grown == NULL) return NULL;
    grown->elem_drop = arr->elem_drop; grown->elem_retain = arr->elem_retain; grown->elem_box = arr->elem_box;
    if (arr->len > 0u && arr->data != NULL) {
        arr_memcpy(grown->data, arr->data, (size_t)arr->len * (size_t)arr->elem_size);
        if (arr->owner == NULL && flick_rc_is_unique(&arr->header)
            && arr->elem_kind != (uint32_t)FLICK_ELEM_SCALAR) {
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

uint32_t flick_array_elem_kind(const flick_array_t *arr) {
    return arr != NULL ? arr->elem_kind : 0u;
}

uint8_t *flick_array_data(const flick_array_t *arr) {
    return arr != NULL ? arr->data : NULL;
}

typedef struct { flick_header_t hdr; int32_t tag; uint32_t val; } flick_box32_t;
typedef struct { flick_header_t hdr; int32_t tag; uint64_t val; } flick_box64_t;

void flick_array_store_ptr(flick_array_t *arr, uint32_t index, flick_header_t *val) {
    if (arr == NULL || index >= arr->len || arr->data == NULL) {
        if (val != NULL) flick_rc_release(val);
        return;
    }
    if (arr->elem_kind == (uint32_t)FLICK_ELEM_SCALAR) {
        uint8_t *dst = (uint8_t *)arr->data + (size_t)index * (size_t)arr->elem_size;
        if (val != NULL && arr->elem_size <= 4u) {
            arr_memcpy(dst, &((const flick_box32_t *)val)->val, (size_t)arr->elem_size);
        } else if (val != NULL && arr->elem_size == 8u) {
            arr_memcpy(dst, &((const flick_box64_t *)val)->val, 8u);
        }
        if (val != NULL) flick_rc_release(val);
        return;
    }
    local_region_track(arr);
    flick_header_t **slots = (flick_header_t **)arr->data;
    flick_header_t *old = slots[index];
    slots[index] = val;
    if (old != NULL) flick_rc_release(old);
}

flick_header_t *flick_array_load_ptr_retained(const flick_array_t *arr, uint32_t index) {
    if (arr == NULL || index >= arr->len || arr->data == NULL) return NULL;
    if (arr->elem_box != NULL) {
        return arr->elem_box((const uint8_t *)arr->data + (size_t)index * (size_t)arr->elem_size);
    }
    if (arr->elem_kind == (uint32_t)FLICK_ELEM_SCALAR) {
        const uint8_t *src = (const uint8_t *)arr->data + (size_t)index * (size_t)arr->elem_size;
        if (arr->elem_size <= 4u) {
            flick_box32_t *b = (flick_box32_t *)flick_rc_alloc((uint32_t)sizeof(flick_box32_t), 1u, NULL);
            if (b == NULL) return NULL;
            b->tag = 0; b->val = 0u; arr_memcpy(&b->val, src, (size_t)arr->elem_size);
            return &b->hdr;
        }
        if (arr->elem_size == 8u) {
            flick_box64_t *b = (flick_box64_t *)flick_rc_alloc((uint32_t)sizeof(flick_box64_t), 1u, NULL);
            if (b == NULL) return NULL;
            b->tag = 0; arr_memcpy(&b->val, src, 8u);
            return &b->hdr;
        }
        return NULL;
    }
    flick_header_t *const *slots = (flick_header_t *const *)arr->data;
    flick_header_t *val = slots[index];
    if (val != NULL) (void)flick_rc_retain(val);
    return val;
}

static void drop_owned_array(flick_header_t *hdr) {
    flick_owned_array_t *oa = (flick_owned_array_t *)hdr;
    if (oa->backing != NULL) { flick_rc_release(&oa->backing->header); oa->backing = NULL; }
}

flick_owned_array_t *flick_owned_new(flick_array_t *backing, uint32_t start, uint32_t end) {
    flick_owned_array_t *oa = (flick_owned_array_t *)flick_rc_alloc((uint32_t)sizeof(flick_owned_array_t), FLICK_TAG_OWNED_ARRAY, drop_owned_array);
    if (oa == NULL) {
        if (backing != NULL) flick_rc_release(&backing->header);
        return NULL;
    }
    oa->backing = backing; oa->start = start; oa->end = end;
    return oa;
}

uint32_t flick_owned_len(const flick_owned_array_t *arr) { return (arr == NULL || arr->end < arr->start) ? 0u : (arr->end - arr->start); }
uint32_t flick_owned_start(const flick_owned_array_t *arr) { return arr != NULL ? arr->start : 0u; }
uint32_t flick_owned_end(const flick_owned_array_t *arr) { return arr != NULL ? arr->end : 0u; }
flick_array_t *flick_owned_backing(const flick_owned_array_t *arr) { return arr != NULL ? arr->backing : NULL; }

uint8_t *flick_owned_data_ptr(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL || arr->backing->data == NULL) return NULL;
    return arr->backing->data + (size_t)arr->start * (size_t)arr->backing->elem_size;
}

flick_owned_array_t *flick_owned_slice_view(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL) return NULL;
    (void)flick_rc_retain(&arr->backing->header);
    return flick_owned_new(arr->backing, arr->start, arr->end);
}

flick_array_t *flick_owned_to_list(const flick_owned_array_t *arr) {
    if (arr == NULL || arr->backing == NULL) return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    uint32_t len = flick_owned_len(arr);
    flick_array_t *b = arr->backing;
    flick_array_t *out = flick_array_new(len, len, b->elem_size, b->elem_kind, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    if (len > 0u && b->data != NULL) {
        arr_memcpy(out->data, b->data + (size_t)arr->start * (size_t)b->elem_size, (size_t)len * (size_t)b->elem_size);
        if (b->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **slots = (flick_header_t **)out->data;
            for (uint32_t i = 0u; i < len; ++i) if (slots[i] != NULL) (void)flick_rc_retain(slots[i]);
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
