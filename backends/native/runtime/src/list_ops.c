/*
 * High-performance freestanding C99 dense List kernels (`range`, `reverse`,
 * 4-pass LSD radix sort for Int, heapsort/insertion sort for Float and String).
 */
#include "flick_native_ext.h"

#ifdef __wasm__
static void *lo_alloc(size_t n) { return flick_wasm_try_calloc(1u, n); }
static void lo_free(void *p) { flick_wasm_free(p); }
static void lo_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) d[i] = s[i];
}
#else
#include <stdlib.h>
#include <string.h>
static void *lo_alloc(size_t n) { return malloc(n); }
static void lo_free(void *p) { free(p); }
static void lo_memcpy(void *dst, const void *src, size_t n) {
    if (n > 0u) memcpy(dst, src, n);
}
#endif

flick_array_t *flick_list_range_i32(int32_t start, int32_t end) {
    int64_t diff = (int64_t)end - (int64_t)start;
    uint32_t n = diff > 0 ? (uint32_t)diff : 0u;
    flick_array_t *out = flick_array_new(n, n, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    int32_t *dst = (int32_t *)out->data;
    for (uint32_t i = 0u; i < n; ++i) {
        dst[i] = start + (int32_t)i;
    }
    return out;
}

flick_array_t *flick_list_reverse(const flick_array_t *xs) {
    if (xs == NULL) {
        return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    }
    uint32_t n = xs->len;
    uint32_t es = xs->elem_size;
    uint32_t ek = xs->elem_kind;
    flick_array_t *out = flick_array_new(n, n, es, ek, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    out->elem_drop = xs->elem_drop;
    out->elem_retain = xs->elem_retain;
    out->elem_box = xs->elem_box;
    out->elem_unbox = xs->elem_unbox;
    if (n == 0u) return out;
    if (ek == (uint32_t)FLICK_ELEM_PTR) {
        flick_header_t *const *src = (flick_header_t *const *)xs->data;
        flick_header_t **dst = (flick_header_t **)out->data;
        for (uint32_t i = 0u; i < n; ++i) {
            flick_header_t *p = src[n - 1u - i];
            if (p != NULL) (void)flick_rc_retain(p);
            dst[i] = p;
        }
    } else if (ek == (uint32_t)FLICK_ELEM_AGG_MANAGED) {
        for (uint32_t i = 0u; i < n; ++i) {
            uint8_t *dst_el = out->data + (size_t)i * (size_t)es;
            lo_memcpy(dst_el, xs->data + (size_t)(n - 1u - i) * (size_t)es, (size_t)es);
            if (out->elem_retain != NULL) out->elem_retain(dst_el);
        }
    } else if (es == 4u) {
        const uint32_t *src = (const uint32_t *)xs->data;
        uint32_t *dst = (uint32_t *)out->data;
        for (uint32_t i = 0u; i < n; ++i) dst[i] = src[n - 1u - i];
    } else if (es == 8u) {
        const uint64_t *src = (const uint64_t *)xs->data;
        uint64_t *dst = (uint64_t *)out->data;
        for (uint32_t i = 0u; i < n; ++i) dst[i] = src[n - 1u - i];
    } else if (es == 1u) {
        const uint8_t *src = xs->data;
        uint8_t *dst = out->data;
        for (uint32_t i = 0u; i < n; ++i) dst[i] = src[n - 1u - i];
    } else {
        for (uint32_t i = 0u; i < n; ++i) {
            lo_memcpy(
                out->data + (size_t)i * (size_t)es,
                xs->data + (size_t)(n - 1u - i) * (size_t)es,
                (size_t)es
            );
        }
    }
    return out;
}

static void ins_sort_i32(int32_t *a, uint32_t n) {
    for (uint32_t i = 1u; i < n; ++i) {
        int32_t v = a[i];
        uint32_t j = i;
        while (j > 0u && a[j - 1u] > v) {
            a[j] = a[j - 1u];
            --j;
        }
        a[j] = v;
    }
}

static void sift_i32(int32_t *a, uint32_t root, uint32_t end) {
    while (root * 2u + 1u < end) {
        uint32_t ch = root * 2u + 1u;
        if (ch + 1u < end && a[ch] < a[ch + 1u]) ++ch;
        if (a[root] < a[ch]) {
            int32_t tmp = a[root]; a[root] = a[ch]; a[ch] = tmp;
            root = ch;
        } else {
            break;
        }
    }
}

static void heap_sort_i32(int32_t *a, uint32_t n) {
    for (int64_t i = (int64_t)(n / 2u) - 1; i >= 0; --i) sift_i32(a, (uint32_t)i, n);
    for (uint32_t end = n; end > 1u; --end) {
        int32_t tmp = a[0]; a[0] = a[end - 1u]; a[end - 1u] = tmp;
        sift_i32(a, 0u, end - 1u);
    }
}

static flick_array_t *clone_unbox_i32_array(const flick_array_t *xs) {
    if (xs == NULL || xs->elem_kind != (uint32_t)FLICK_ELEM_PTR) {
        return flick_array_clone(xs, FLICK_TAG_LIST);
    }
    uint32_t n = xs->len;
    flick_array_t *out = flick_array_new(n, n, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    flick_header_t *const *src = (flick_header_t *const *)xs->data;
    int32_t *dst = (int32_t *)out->data;
    for (uint32_t i = 0u; i < n; ++i) {
        const struct { flick_header_t h; int32_t tag; int32_t v; } *box = (const void *)src[i];
        dst[i] = box != NULL ? box->v : 0;
    }
    return out;
}

/* 4-pass 8-bit LSD radix sort with sign-bit flip (O(N), ~2.5 ms for 200k i32s). */
flick_array_t *flick_list_sort_i32(const flick_array_t *xs) {
    flick_array_t *out = clone_unbox_i32_array(xs);
    if (out == NULL || out->len <= 1u) return out;
    uint32_t n = out->len;
    int32_t *a = (int32_t *)out->data;
    if (n <= 48u) {
        ins_sort_i32(a, n);
        return out;
    }
    if (n < 256u) {
        heap_sort_i32(a, n);
        return out;
    }
    uint32_t *tmp = (uint32_t *)lo_alloc((size_t)n * sizeof(uint32_t));
    if (tmp == NULL) {
        heap_sort_i32(a, n);
        return out;
    }
    uint32_t *src = (uint32_t *)a;
    uint32_t *dst = tmp;
    /* Flip sign bit so unsigned order == signed i32 order. */
    for (uint32_t i = 0u; i < n; ++i) src[i] ^= 0x80000000u;
    uint32_t counts[4][256];
    for (uint32_t p = 0u; p < 4u; ++p) {
        for (uint32_t b = 0u; b < 256u; ++b) counts[p][b] = 0u;
    }
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t v = src[i];
        counts[0][v & 0xFFu] += 1u;
        counts[1][(v >> 8u) & 0xFFu] += 1u;
        counts[2][(v >> 16u) & 0xFFu] += 1u;
        counts[3][(v >> 24u) & 0xFFu] += 1u;
    }
    for (uint32_t p = 0u; p < 4u; ++p) {
        /* Skip pass if all values share the same byte! */
        uint32_t sum = 0u;
        bool skip = false;
        for (uint32_t b = 0u; b < 256u; ++b) {
            uint32_t c = counts[p][b];
            if (c == n) { skip = true; break; }
            counts[p][b] = sum;
            sum += c;
        }
        if (skip) continue;
        uint32_t shift = p * 8u;
        uint32_t *off = counts[p];
        for (uint32_t i = 0u; i < n; ++i) {
            uint32_t v = src[i];
            dst[off[(v >> shift) & 0xFFu]++] = v;
        }
        uint32_t *sw = src; src = dst; dst = sw;
    }
    if (src != (uint32_t *)a) {
        for (uint32_t i = 0u; i < n; ++i) ((uint32_t *)a)[i] = src[i] ^ 0x80000000u;
    } else {
        for (uint32_t i = 0u; i < n; ++i) src[i] ^= 0x80000000u;
    }
    lo_free(tmp);
    return out;
}

static bool f64_lt(double a, double b) {
    /* Total order matching IEEE/Flick compare (NaN last). */
    if (a != a) return false;
    if (b != b) return true;
    return a < b;
}

static void sift_f64(double *a, uint32_t root, uint32_t end) {
    while (root * 2u + 1u < end) {
        uint32_t ch = root * 2u + 1u;
        if (ch + 1u < end && f64_lt(a[ch], a[ch + 1u])) ++ch;
        if (f64_lt(a[root], a[ch])) {
            double tmp = a[root]; a[root] = a[ch]; a[ch] = tmp;
            root = ch;
        } else {
            break;
        }
    }
}

static flick_array_t *clone_unbox_f64_array(const flick_array_t *xs) {
    if (xs == NULL || xs->elem_kind != (uint32_t)FLICK_ELEM_PTR) {
        return flick_array_clone(xs, FLICK_TAG_LIST);
    }
    uint32_t n = xs->len;
    flick_array_t *out = flick_array_new(n, n, 8u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    if (out == NULL) return NULL;
    flick_header_t *const *src = (flick_header_t *const *)xs->data;
    double *dst = (double *)out->data;
    for (uint32_t i = 0u; i < n; ++i) {
        const struct { flick_header_t h; int32_t tag; double v; } *box = (const void *)src[i];
        dst[i] = box != NULL ? box->v : 0.0;
    }
    return out;
}

flick_array_t *flick_list_sort_f64(const flick_array_t *xs) {
    flick_array_t *out = clone_unbox_f64_array(xs);
    if (out == NULL || out->len <= 1u) return out;
    uint32_t n = out->len;
    double *a = (double *)out->data;
    for (int64_t i = (int64_t)(n / 2u) - 1; i >= 0; --i) sift_f64(a, (uint32_t)i, n);
    for (uint32_t end = n; end > 1u; --end) {
        double tmp = a[0]; a[0] = a[end - 1u]; a[end - 1u] = tmp;
        sift_f64(a, 0u, end - 1u);
    }
    return out;
}

static int32_t lo_utf16_cmp(const flick_utf16_t *a, const flick_utf16_t *b) {
    if (a == b) return 0;
    uint32_t alen = a != NULL ? a->len : 0u;
    uint32_t blen = b != NULL ? b->len : 0u;
    uint32_t n = alen < blen ? alen : blen;
    for (uint32_t i = 0u; i < n; ++i) {
        if (a->units[i] != b->units[i]) {
            return a->units[i] < b->units[i] ? -1 : 1;
        }
    }
    return alen < blen ? -1 : (alen > blen ? 1 : 0);
}

static void sift_utf16(flick_utf16_t **a, uint32_t root, uint32_t end) {
    while (root * 2u + 1u < end) {
        uint32_t ch = root * 2u + 1u;
        if (ch + 1u < end && lo_utf16_cmp(a[ch], a[ch + 1u]) < 0) ++ch;
        if (lo_utf16_cmp(a[root], a[ch]) < 0) {
            flick_utf16_t *tmp = a[root]; a[root] = a[ch]; a[ch] = tmp;
            root = ch;
        } else {
            break;
        }
    }
}

flick_array_t *flick_list_sort_utf16(const flick_array_t *xs) {
    flick_array_t *out = flick_array_clone(xs, FLICK_TAG_LIST);
    if (out == NULL || out->len <= 1u) return out;
    uint32_t n = out->len;
    flick_utf16_t **a = (flick_utf16_t **)out->data;
    for (int64_t i = (int64_t)(n / 2u) - 1; i >= 0; --i) sift_utf16(a, (uint32_t)i, n);
    for (uint32_t end = n; end > 1u; --end) {
        flick_utf16_t *tmp = a[0]; a[0] = a[end - 1u]; a[end - 1u] = tmp;
        sift_utf16(a, 0u, end - 1u);
    }
    return out;
}

flick_ref_t *flick_ref_make_i32(int32_t initial) { return flick_ref_new(flick_val_i32(initial)); }
int32_t flick_ref_get_i32(const flick_ref_t *ref) {
    if (ref == NULL) return 0;
    if (ref->value.kind == FLICK_VAL_I32) return ref->value.as.i32;
    if (ref->value.kind == FLICK_VAL_OBJ && ref->value.as.obj != NULL) {
        const struct { flick_header_t h; int32_t tag; int32_t v; } *box = (const void *)ref->value.as.obj;
        return box->v;
    }
    return 0;
}
void flick_ref_set_i32(flick_ref_t *ref, int32_t next_val) {
    if (ref == NULL) return;
    if (ref->value.kind == FLICK_VAL_I32) { ref->value.as.i32 = next_val; return; }
    flick_ref_set(ref, flick_val_i32(next_val));
}

flick_ref_t *flick_ref_make_i64(int64_t initial) { return flick_ref_new(flick_val_i64(initial)); }
int64_t flick_ref_get_i64(const flick_ref_t *ref) {
    if (ref == NULL) return 0;
    if (ref->value.kind == FLICK_VAL_I64) return ref->value.as.i64;
    if (ref->value.kind == FLICK_VAL_OBJ && ref->value.as.obj != NULL) {
        const struct { flick_header_t h; int32_t tag; int64_t v; } *box = (const void *)ref->value.as.obj;
        return box->v;
    }
    return 0;
}
void flick_ref_set_i64(flick_ref_t *ref, int64_t next_val) {
    if (ref == NULL) return;
    if (ref->value.kind == FLICK_VAL_I64) { ref->value.as.i64 = next_val; return; }
    flick_ref_set(ref, flick_val_i64(next_val));
}

flick_ref_t *flick_ref_make_f64(double initial) { return flick_ref_new(flick_val_f64(initial)); }
double flick_ref_get_f64(const flick_ref_t *ref) {
    if (ref == NULL) return 0.0;
    if (ref->value.kind == FLICK_VAL_F64) return ref->value.as.f64;
    if (ref->value.kind == FLICK_VAL_OBJ && ref->value.as.obj != NULL) {
        const struct { flick_header_t h; int32_t tag; double v; } *box = (const void *)ref->value.as.obj;
        return box->v;
    }
    return 0.0;
}
void flick_ref_set_f64(flick_ref_t *ref, double next_val) {
    if (ref == NULL) return;
    if (ref->value.kind == FLICK_VAL_F64) { ref->value.as.f64 = next_val; return; }
    flick_ref_set(ref, flick_val_f64(next_val));
}

void flick_array_set_box(flick_array_t *arr, flick_elem_box_fn elem_box) {
    if (arr != NULL) arr->elem_box = elem_box;
}

void flick_array_set_unbox(flick_array_t *arr, flick_elem_unbox_fn elem_unbox) {
    if (arr != NULL) arr->elem_unbox = elem_unbox;
}

void flick_array_set_len(flick_array_t *arr, uint32_t new_len) {
    if (arr != NULL && arr->owner == NULL && new_len <= arr->cap) {
        arr->len = new_len;
    }
}

flick_ref_t *flick_ref_make_ptr(flick_header_t *initial) {
    return flick_ref_new(initial != NULL ? flick_val_obj(initial) : flick_val_unit());
}

flick_header_t *flick_ref_get_ptr(const flick_ref_t *ref) {
    flick_val_t v = flick_ref_get_retained(ref);
    if (v.kind == FLICK_VAL_OBJ) return v.as.obj;
    if (v.kind == FLICK_VAL_I32 || v.kind == FLICK_VAL_BOOL || v.kind == FLICK_VAL_UNIT) {
        struct { flick_header_t h; int32_t tag; int32_t v; } *b = (void *)flick_rc_alloc(
            (uint32_t)(sizeof(flick_header_t) + 8u), FLICK_TAG_BOX, NULL
        );
        if (b == NULL) return NULL;
        b->tag = 0;
        b->v = v.kind == FLICK_VAL_UNIT ? 0 : v.as.i32;
        return &b->h;
    }
    if (v.kind == FLICK_VAL_I64 || v.kind == FLICK_VAL_U64 || v.kind == FLICK_VAL_F64) {
        struct { flick_header_t h; int32_t tag; uint64_t v; } *b = (void *)flick_rc_alloc(
            (uint32_t)(sizeof(flick_header_t) + 16u), FLICK_TAG_BOX, NULL
        );
        if (b == NULL) return NULL;
        b->tag = 0;
        if (v.kind == FLICK_VAL_F64) {
            lo_memcpy(&b->v, &v.as.f64, 8u);
        } else {
            b->v = v.as.u64;
        }
        return &b->h;
    }
    return NULL;
}

void flick_ref_set_ptr(flick_ref_t *ref, flick_header_t *next_val) {
    flick_ref_set(ref, next_val != NULL ? flick_val_obj(next_val) : flick_val_unit());
}

flick_array_t *flick_list_concat(const flick_array_t *xss) {
    if (xss == NULL || xss->len == 0u || xss->data == NULL
        || xss->elem_kind != (uint32_t)FLICK_ELEM_PTR) {
        return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    }
    const flick_array_t *const *chunks = (const flick_array_t *const *)xss->data;
    const flick_array_t *proto = NULL;
    uint32_t total = 0u;
    int same = 1;
    for (uint32_t i = 0u; i < xss->len; ++i) {
        const flick_array_t *c = chunks[i];
        if (c == NULL || c->len == 0u || c->data == NULL) continue;
        total += c->len;
        if (proto == NULL) {
            proto = c;
        } else if (c->elem_kind != proto->elem_kind || c->elem_size != proto->elem_size
                   || c->elem_drop != proto->elem_drop || c->elem_retain != proto->elem_retain) {
            same = 0;
        }
    }
    if (proto == NULL || total == 0u) {
        return flick_array_new(0u, 0u, 4u, (uint32_t)FLICK_ELEM_SCALAR, FLICK_TAG_LIST);
    }
    if (same) {
        flick_array_t *out = flick_array_new(total, total, proto->elem_size, proto->elem_kind, FLICK_TAG_LIST);
        if (out == NULL) return NULL;
        out->elem_drop = proto->elem_drop;
        out->elem_retain = proto->elem_retain;
        out->elem_box = proto->elem_box;
        out->elem_unbox = proto->elem_unbox;
        uint32_t pos = 0u;
        for (uint32_t i = 0u; i < xss->len; ++i) {
            const flick_array_t *c = chunks[i];
            if (c == NULL || c->len == 0u || c->data == NULL) continue;
            uint8_t *dst = out->data + (size_t)pos * (size_t)proto->elem_size;
            lo_memcpy(dst, c->data, (size_t)c->len * (size_t)proto->elem_size);
            if (proto->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
                flick_header_t **ptrs = (flick_header_t **)dst;
                for (uint32_t j = 0u; j < c->len; ++j) {
                    if (ptrs[j] != NULL) (void)flick_rc_retain(ptrs[j]);
                }
            } else if (proto->elem_kind == (uint32_t)FLICK_ELEM_AGG_MANAGED
                       && proto->elem_retain != NULL) {
                for (uint32_t j = 0u; j < c->len; ++j) {
                    proto->elem_retain(dst + (size_t)j * (size_t)proto->elem_size);
                }
            }
            pos += c->len;
        }
        return out;
    }
    flick_array_t *out = flick_array_new(
        total, total, (uint32_t)sizeof(flick_header_t *), (uint32_t)FLICK_ELEM_PTR, FLICK_TAG_LIST
    );
    if (out == NULL) return NULL;
    flick_header_t **dst = (flick_header_t **)out->data;
    uint32_t pos = 0u;
    for (uint32_t i = 0u; i < xss->len; ++i) {
        const flick_array_t *c = chunks[i];
        if (c == NULL || c->len == 0u || c->data == NULL) continue;
        for (uint32_t j = 0u; j < c->len; ++j) {
            dst[pos++] = flick_array_load_ptr_retained(c, j);
        }
    }
    return out;
}
