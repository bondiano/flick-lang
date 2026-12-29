/*
 * Freestanding row-polymorphic Record.* helpers (`get`, `extend`, `remove`,
 * `merge_disjoint`, `labels`) operating on `FLICK_TAG_DICT` values with
 * either C-string or UTF-16 keys.
 */
#include "flick_native_dict.h"

static void copy_entries_into_ro(flick_dict_t *dst, const flick_header_t *src, const flick_utf16_t *skip_key) {
    if (dst == NULL || src == NULL || src->tag != FLICK_TAG_DICT) return;
    uint32_t n = flick_dict_ro_len((const flick_dict_t *)src);
    for (uint32_t i = 0u; i < n; ++i) {
        flick_utf16_t *k = flick_struct_key_utf16(src, i);
        if (skip_key != NULL && flick_utf16_eq(k, skip_key)) {
            flick_rc_release(&k->header);
            continue;
        }
        flick_header_t *v = flick_struct_field_at(src, i);
        flick_dict_ro_set(dst, k, v);
        if (v != NULL) flick_rc_release(v);
        flick_rc_release(&k->header);
    }
}

static flick_dict_t *sort_ro_dict_utf16(flick_dict_t *src) {
    if (src == NULL) return NULL;
    uint32_t n = flick_dict_ro_len(src);
    if (n <= 1u) return src;
    flick_dict_t *out = flick_dict_ro_new(n);
    if (out == NULL) return src;
    /* Selection sort in UTF-16 code-unit order without heap malloc (freestanding-safe). */
    for (uint32_t placed = 0u; placed < n; ++placed) {
        uint32_t best_idx = 0u;
        flick_utf16_t *best_k = NULL;
        for (uint32_t i = 0u; i < n; ++i) {
            flick_utf16_t *k = flick_dict_ro_key_at(src, i);
            if (k == NULL) continue;
            if (flick_dict_ro_has(out, k)) {
                flick_rc_release(&k->header);
                continue;
            }
            if (best_k == NULL || flick_utf16_cmp(k, best_k) < 0) {
                if (best_k != NULL) flick_rc_release(&best_k->header);
                best_k = k;
                best_idx = i;
            } else {
                flick_rc_release(&k->header);
            }
        }
        if (best_k == NULL) break;
        flick_header_t *v = flick_dict_ro_val_at(src, best_idx);
        flick_dict_ro_set(out, best_k, v);
        if (v != NULL) flick_rc_release(v);
        flick_rc_release(&best_k->header);
    }
    flick_rc_release((flick_header_t *)src);
    return out;
}

flick_header_t *flick_rec_get_utf16(const flick_header_t *rec, const flick_utf16_t *key) {
    if (rec == NULL || key == NULL) return NULL;
    if (rec->tag == (uint16_t)FLICK_TAG_ARRAY) {
        const flick_array_t *arr = (const flick_array_t *)rec;
        if (arr->field_keys == NULL || arr->elem_kind != (uint32_t)FLICK_ELEM_PTR) return NULL;
        for (uint32_t i = 0u; i < arr->len; ++i) {
            const char *nm = arr->field_keys[i];
            if (nm == NULL) continue;
            uint32_t nlen = 0u;
            while (nm[nlen] != '\0') ++nlen;
            flick_utf16_t *k = flick_utf16_from_ascii(nm, nlen);
            bool eq = flick_utf16_eq(k, key);
            flick_rc_release(&k->header);
            if (eq) {
                flick_header_t *slot = arr->data != NULL
                    ? ((flick_header_t *const *)arr->data)[i]
                    : NULL;
                return slot != NULL ? flick_rc_retain(slot) : NULL;
            }
        }
        return NULL;
    }
    if (rec->tag != FLICK_TAG_DICT) return NULL;
    const flick_dict_t *d = (const flick_dict_t *)rec;
    if ((rec->flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u) {
        return flick_dict_ro_get(d, key);
    }
    uint32_t n = flick_dict_ro_len(d);
    for (uint32_t i = 0u; i < n; ++i) {
        flick_utf16_t *k = flick_struct_key_utf16(rec, i);
        bool eq = flick_utf16_eq(k, key);
        flick_rc_release(&k->header);
        if (eq) return flick_struct_field_at(rec, i);
    }
    return NULL;
}

flick_dict_t *flick_rec_extend_utf16(const flick_header_t *rec, flick_utf16_t *key, flick_header_t *val) {
    uint32_t n = (rec != NULL && rec->tag == FLICK_TAG_DICT)
        ? flick_dict_ro_len((const flick_dict_t *)rec)
        : 0u;
    flick_dict_t *out = flick_dict_ro_new(n + 1u);
    if (out == NULL) return NULL;
    copy_entries_into_ro(out, rec, NULL);
    flick_dict_ro_set(out, key, val);
    return sort_ro_dict_utf16(out);
}

flick_dict_t *flick_rec_remove_utf16(const flick_header_t *rec, const flick_utf16_t *key) {
    uint32_t n = (rec != NULL && rec->tag == FLICK_TAG_DICT)
        ? flick_dict_ro_len((const flick_dict_t *)rec)
        : 0u;
    flick_dict_t *out = flick_dict_ro_new(n);
    if (out == NULL) return NULL;
    copy_entries_into_ro(out, rec, key);
    return sort_ro_dict_utf16(out);
}

flick_dict_t *flick_rec_merge_any(const flick_header_t *left, const flick_header_t *right) {
    uint32_t ln = (left != NULL && left->tag == FLICK_TAG_DICT)
        ? flick_dict_ro_len((const flick_dict_t *)left)
        : 0u;
    uint32_t rn = (right != NULL && right->tag == FLICK_TAG_DICT)
        ? flick_dict_ro_len((const flick_dict_t *)right)
        : 0u;
    flick_dict_t *out = flick_dict_ro_new(ln + rn);
    if (out == NULL) return NULL;
    copy_entries_into_ro(out, left, NULL);
    copy_entries_into_ro(out, right, NULL);
    return sort_ro_dict_utf16(out);
}

flick_dict_t *flick_rec_sorted_keys_dict(const flick_header_t *rec) {
    uint32_t n = (rec != NULL && rec->tag == FLICK_TAG_DICT)
        ? flick_dict_ro_len((const flick_dict_t *)rec)
        : 0u;
    flick_dict_t *out = flick_dict_ro_new(n);
    if (out == NULL) return NULL;
    copy_entries_into_ro(out, rec, NULL);
    return sort_ro_dict_utf16(out);
}
