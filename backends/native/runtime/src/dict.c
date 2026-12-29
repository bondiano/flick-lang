/*
 * Freestanding C99 runtime class dictionary table (`flick_dict_t`).
 * Keys are NUL-terminated static UTF-8/ASCII method or superclass labels
 * (`"eq"`, `"show"`, `"$Eq"`, ...); values are Perceus RC heap pointers.
 */
#include "flick_native_dict.h"
#include "flick_native_bigint.h"

typedef struct flick_dict_entry {
    const char *key;
    flick_header_t *val;
} flick_dict_entry_t;

struct flick_dict {
    flick_header_t header;
    uint32_t len;
    uint32_t cap;
    flick_dict_entry_t entries[1];
};

static bool dict_cstr_eq(const char *a, const char *b) {
    if (a == b) return true;
    if (a == NULL || b == NULL) return false;
    while (*a != '\0' && *b != '\0') {
        if (*a != *b) return false;
        ++a;
        ++b;
    }
    return *a == *b;
}

static uint32_t dict_cstr_len(const char *s) {
    uint32_t n = 0u;
    if (s == NULL) return 0u;
    while (s[n] != '\0') ++n;
    return n;
}

static bool dict_key_eq_any(uint16_t fa, const char *ka, uint16_t fb, const char *kb);

static void drop_dict(flick_header_t *hdr) {
    flick_dict_t *d = (flick_dict_t *)hdr;
    bool u16_keys = (d->header.flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u;
    for (uint32_t i = 0u; i < d->len; ++i) {
        if (u16_keys && d->entries[i].key != NULL) {
            flick_rc_release((flick_header_t *)(uintptr_t)d->entries[i].key);
            d->entries[i].key = NULL;
        }
        if (d->entries[i].val != NULL) {
            flick_rc_release(d->entries[i].val);
            d->entries[i].val = NULL;
        }
    }
    d->len = 0u;
}

flick_dict_t *flick_dict_new(uint32_t cap) {
    uint32_t slots = cap > 0u ? cap : 1u;
    uint32_t total = (uint32_t)(
        sizeof(flick_dict_t) + (size_t)(slots - 1u) * sizeof(flick_dict_entry_t)
    );
    flick_dict_t *d = (flick_dict_t *)flick_rc_alloc(total, FLICK_TAG_DICT, drop_dict);
    if (d == NULL) return NULL;
    d->len = 0u;
    d->cap = slots;
    for (uint32_t i = 0u; i < slots; ++i) {
        d->entries[i].key = NULL;
        d->entries[i].val = NULL;
    }
    return d;
}

void flick_dict_set(flick_dict_t *dict, const char *key, flick_header_t *val) {
    if (dict == NULL || key == NULL) return;
    if ((dict->header.flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u) {
        flick_utf16_t *u = flick_utf16_from_ascii(key, dict_cstr_len(key));
        if (u != NULL) {
            flick_dict_ro_set(dict, u, val);
            flick_rc_release(&u->header);
        }
        return;
    }
    if (val != NULL) (void)flick_rc_retain(val);
    for (uint32_t i = 0u; i < dict->len; ++i) {
        if (dict_cstr_eq(dict->entries[i].key, key)) {
            flick_header_t *old = dict->entries[i].val;
            dict->entries[i].val = val;
            if (old != NULL) flick_rc_release(old);
            return;
        }
    }
    if (dict->len < dict->cap) {
        dict->entries[dict->len].key = key;
        dict->entries[dict->len].val = val;
        dict->len += 1u;
    } else if (val != NULL) {
        flick_rc_release(val);
    }
}

flick_header_t *flick_dict_get(const flick_dict_t *dict, const char *key) {
    if (dict == NULL || key == NULL) return NULL;
    for (uint32_t i = 0u; i < dict->len; ++i) {
        if (dict_key_eq_any(dict->header.flags, dict->entries[i].key, 0u, key)) {
            flick_header_t *v = dict->entries[i].val;
            if (v != NULL) (void)flick_rc_retain(v);
            return v;
        }
    }
    return NULL;
}

flick_dict_t *flick_dict_clone(const flick_dict_t *src, uint32_t extra_cap) {
    uint32_t base_len = src != NULL ? src->len : 0u;
    if (src != NULL && (src->header.flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u) {
        flick_dict_t *out = flick_dict_ro_new(base_len + extra_cap);
        if (out == NULL) return NULL;
        for (uint32_t i = 0u; i < src->len; ++i) {
            flick_dict_ro_set(out, (flick_utf16_t *)(uintptr_t)src->entries[i].key, src->entries[i].val);
        }
        return out;
    }
    flick_dict_t *out = flick_dict_new(base_len + extra_cap);
    if (out == NULL || src == NULL) return out;
    for (uint32_t i = 0u; i < src->len; ++i) {
        flick_header_t *v = src->entries[i].val;
        if (v != NULL) (void)flick_rc_retain(v);
        out->entries[i].key = src->entries[i].key;
        out->entries[i].val = v;
    }
    out->len = src->len;
    return out;
}

flick_dict_t *flick_dict_merge(const flick_dict_t *left, const flick_dict_t *right) {
    bool lu = left != NULL && (left->header.flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u;
    bool ru = right != NULL && (right->header.flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u;
    if (lu || ru) {
        return flick_rec_merge_any(
            left != NULL ? &left->header : NULL,
            right != NULL ? &right->header : NULL
        );
    }
    uint32_t rlen = right != NULL ? right->len : 0u;
    flick_dict_t *out = flick_dict_clone(left, rlen);
    if (out == NULL || right == NULL) return out;
    for (uint32_t i = 0u; i < right->len; ++i) {
        flick_dict_set(out, right->entries[i].key, right->entries[i].val);
    }
    return out;
}

flick_header_t *flick_record_get_ptr(const flick_header_t *rec, const char *key, uint32_t adt_slot) {
    if (rec == NULL) return NULL;
    if (rec->tag == FLICK_TAG_DICT) {
        return flick_dict_get((const flick_dict_t *)rec, key);
    }
    const uint8_t *base = (const uint8_t *)rec;
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u)
        + (size_t)adt_slot * sizeof(void *);
    flick_header_t *v = *(flick_header_t *const *)(base + off);
    if (v != NULL) (void)flick_rc_retain(v);
    return v;
}

uint32_t flick_struct_is_dict(const flick_header_t *obj) {
    return (obj != NULL && obj->tag == FLICK_TAG_DICT) ? 1u : 0u;
}

flick_utf16_t *flick_struct_key_utf16(const flick_header_t *obj, uint32_t idx) {
    if (obj == NULL || obj->tag != FLICK_TAG_DICT) return flick_utf16_from_ascii("", 0u);
    const flick_dict_t *d = (const flick_dict_t *)obj;
    if (idx >= d->len || d->entries[idx].key == NULL) return flick_utf16_from_ascii("", 0u);
    if ((d->header.flags & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u) {
        flick_utf16_t *u = (flick_utf16_t *)(uintptr_t)d->entries[idx].key;
        (void)flick_rc_retain(&u->header);
        return u;
    }
    const char *k = d->entries[idx].key;
    return flick_utf16_from_ascii(k, dict_cstr_len(k));
}

flick_header_t *flick_struct_field_at(const flick_header_t *obj, uint32_t idx) {
    if (obj == NULL) return NULL;
    if (obj->tag == FLICK_TAG_DICT) {
        const flick_dict_t *d = (const flick_dict_t *)obj;
        if (idx >= d->len) return NULL;
        flick_header_t *v = d->entries[idx].val;
        if (v != NULL) (void)flick_rc_retain(v);
        return v;
    }
    const uint8_t *base = (const uint8_t *)obj;
    size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u)
        + (size_t)idx * sizeof(void *);
    flick_header_t *v = *(flick_header_t *const *)(base + off);
    if (v != NULL) (void)flick_rc_retain(v);
    return v;
}

flick_dict_t *flick_dict_site(const char *place, const char *definition) {
    flick_dict_t *d = flick_dict_new(2u);
    if (d == NULL) return NULL;
    flick_utf16_t *p = flick_utf16_from_ascii(place != NULL ? place : "", dict_cstr_len(place));
    flick_utf16_t *def = flick_utf16_from_ascii(
        definition != NULL ? definition : "", dict_cstr_len(definition)
    );
    flick_dict_set(d, "place", p != NULL ? &p->header : NULL);
    flick_dict_set(d, "definition", def != NULL ? &def->header : NULL);
    if (p != NULL) flick_rc_release(&p->header);
    if (def != NULL) flick_rc_release(&def->header);
    return d;
}

void flick_dict_mark_typeclass(flick_dict_t *dict) {
    if (dict != NULL) {
        dict->header.flags = (uint16_t)(dict->header.flags | (uint16_t)FLICK_FLAG_TYPECLASS_DICT);
    }
}

static int32_t bytes_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0u; i < n; ++i) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static bool dict_key_eq_any(uint16_t fa, const char *ka, uint16_t fb, const char *kb) {
    bool ua = (fa & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u;
    bool ub = (fb & (uint16_t)FLICK_FLAG_UTF16_KEYS) != 0u;
    if (ua && ub) {
        return flick_utf16_eq((const flick_utf16_t *)(uintptr_t)ka, (const flick_utf16_t *)(uintptr_t)kb);
    }
    if (!ua && !ub) return dict_cstr_eq(ka, kb);
    const flick_utf16_t *u = ua ? (const flick_utf16_t *)(uintptr_t)ka : (const flick_utf16_t *)(uintptr_t)kb;
    const char *c = ua ? kb : ka;
    if (u == NULL || c == NULL) return false;
    uint32_t clen = dict_cstr_len(c);
    if (u->len != clen) return false;
    for (uint32_t i = 0u; i < clen; ++i) {
        if (u->units[i] != (uint16_t)(unsigned char)c[i]) return false;
    }
    return true;
}

static flick_json_eq_fn g_json_eq_hook = NULL;

void flick_register_json_eq(flick_json_eq_fn fn) { g_json_eq_hook = fn; }

static int32_t deep_eq_impl(const flick_header_t *a, const flick_header_t *b, int depth) {
    if (a == b) return 1;
    if (a == NULL || b == NULL) return 0;
    if (depth > 256) return 0;
    if (a->tag != b->tag) return 0;
    uint16_t tag = a->tag;
    if (tag == FLICK_TAG_REF || tag == FLICK_TAG_CLOSURE || tag == FLICK_TAG_FOREIGN
        || tag == FLICK_TAG_TASK || tag == FLICK_TAG_CONT) {
        return 0;
    }
    if (tag == 24u) {
        return g_json_eq_hook != NULL ? g_json_eq_hook(a, b) : 0;
    }
    if (tag == FLICK_TAG_UTF16) {
        return flick_utf16_eq((const flick_utf16_t *)a, (const flick_utf16_t *)b) ? 1 : 0;
    }
    if (tag == FLICK_TAG_BIGINT) {
        const flick_bigint_t *ba = (const flick_bigint_t *)a;
        const flick_bigint_t *bb = (const flick_bigint_t *)b;
        if (ba->sign != bb->sign || ba->len != bb->len) return 0;
        for (uint32_t i = 0u; i < ba->len; ++i) {
            if (ba->limbs[i] != bb->limbs[i]) return 0;
        }
        return 1;
    }
    if (tag == FLICK_TAG_BYTES) {
        const flick_bytes_t *ba = (const flick_bytes_t *)a;
        const flick_bytes_t *bb = (const flick_bytes_t *)b;
        if (ba->len != bb->len) return 0;
        return bytes_eq(ba->data, bb->data, (size_t)ba->len);
    }
    if (tag == FLICK_TAG_DICT) {
        if ((a->flags & FLICK_FLAG_TYPECLASS_DICT) != 0u
            && (b->flags & FLICK_FLAG_TYPECLASS_DICT) != 0u) {
            return 1;
        }
        const flick_dict_t *da = (const flick_dict_t *)a;
        const flick_dict_t *db = (const flick_dict_t *)b;
        if (da->len != db->len) return 0;
        for (uint32_t i = 0u; i < da->len; ++i) {
            int found = 0;
            for (uint32_t j = 0u; j < db->len; ++j) {
                if (dict_key_eq_any(a->flags, da->entries[i].key, b->flags, db->entries[j].key)) {
                    if (!deep_eq_impl(da->entries[i].val, db->entries[j].val, depth + 1)) return 0;
                    found = 1;
                    break;
                }
            }
            if (!found) return 0;
        }
        return 1;
    }
    if (tag == FLICK_TAG_LIST) {
        const flick_array_t *la = (const flick_array_t *)a;
        const flick_array_t *lb = (const flick_array_t *)b;
        if (la->len != lb->len) return 0;
        if (la->len == 0u) return 1;
        if (la->elem_kind == lb->elem_kind && la->elem_size == lb->elem_size) {
            if (la->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
                flick_header_t *const *sa = (flick_header_t *const *)la->data;
                flick_header_t *const *sb = (flick_header_t *const *)lb->data;
                for (uint32_t i = 0u; i < la->len; ++i) {
                    if (!deep_eq_impl(sa[i], sb[i], depth + 1)) return 0;
                }
                return 1;
            }
            if (la->elem_kind == (uint32_t)FLICK_ELEM_SCALAR && la->elem_box == NULL) {
                return bytes_eq(la->data, lb->data, (size_t)la->len * (size_t)la->elem_size);
            }
        }
        for (uint32_t i = 0u; i < la->len; ++i) {
            flick_header_t *ea = NULL;
            flick_header_t *eb = NULL;
            int rel_a = 0;
            int rel_b = 0;
            if (la->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
                ea = ((flick_header_t *const *)la->data)[i];
            } else if (la->elem_box != NULL) {
                ea = la->elem_box(la->data + (size_t)i * (size_t)la->elem_size);
                rel_a = 1;
            }
            if (lb->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
                eb = ((flick_header_t *const *)lb->data)[i];
            } else if (lb->elem_box != NULL) {
                eb = lb->elem_box(lb->data + (size_t)i * (size_t)lb->elem_size);
                rel_b = 1;
            }
            int32_t eq = (ea != NULL || eb != NULL)
                ? deep_eq_impl(ea, eb, depth + 1)
                : (la->elem_size == lb->elem_size
                    && bytes_eq(
                        la->data + (size_t)i * (size_t)la->elem_size,
                        lb->data + (size_t)i * (size_t)lb->elem_size,
                        (size_t)la->elem_size
                    ));
            if (rel_a && ea != NULL) flick_rc_release(ea);
            if (rel_b && eb != NULL) flick_rc_release(eb);
            if (!eq) return 0;
        }
        return 1;
    }
    if (tag == FLICK_TAG_BOX) {
        if (a->size != b->size || a->size < sizeof(flick_header_t) + 4u) return 0;
        const uint8_t *pa = (const uint8_t *)a + sizeof(flick_header_t);
        const uint8_t *pb = (const uint8_t *)b + sizeof(flick_header_t);
        int32_t btag = *(const int32_t *)pa;
        if (btag != *(const int32_t *)pb) return 0;
        if (btag == 1 && a->size >= sizeof(flick_header_t) + 8u) {
            float fa = *(const float *)(pa + 4u);
            float fb = *(const float *)(pb + 4u);
            return (fa == fb || (fa != fa && fb != fb)) ? 1 : 0;
        }
        if (btag == 2 && a->size >= sizeof(flick_header_t) + 16u) {
            double da = *(const double *)(pa + 8u);
            double db = *(const double *)(pb + 8u);
            return (da == db || (da != da && db != db)) ? 1 : 0;
        }
        return bytes_eq(pa + 4u, pb + 4u, (size_t)a->size - sizeof(flick_header_t) - 4u);
    }
    if (tag == FLICK_TAG_ADT) {
        if (a->size != b->size || a->size < sizeof(flick_header_t) + 4u) return 0;
        const uint8_t *pa = (const uint8_t *)a + sizeof(flick_header_t);
        const uint8_t *pb = (const uint8_t *)b + sizeof(flick_header_t);
        if (*(const int32_t *)pa != *(const int32_t *)pb) return 0;
        if (a->drop == NULL && b->drop == NULL) {
            return bytes_eq(pa + 4u, pb + 4u, (size_t)a->size - sizeof(flick_header_t) - 4u);
        }
        if ((a->flags & (1u << 6)) == 0u || (b->flags & (1u << 6)) == 0u) {
            return 0;
        }
        size_t off = sizeof(flick_header_t) + (sizeof(void *) == 8u ? 8u : 4u);
        if ((size_t)a->size < off) return 1;
        size_t n = ((size_t)a->size - off) / sizeof(void *);
        flick_header_t *const *fa = (flick_header_t *const *)((const uint8_t *)a + off);
        flick_header_t *const *fb = (flick_header_t *const *)((const uint8_t *)b + off);
        for (size_t i = 0u; i < n; ++i) {
            if (!deep_eq_impl(fa[i], fb[i], depth + 1)) return 0;
        }
        return 1;
    }
    return 0;
}

int32_t flick_val_deep_eq(const flick_header_t *a, const flick_header_t *b) {
    return deep_eq_impl(a, b, 0);
}

flick_dict_t *flick_dict_ro_new(uint32_t cap) {
    flick_dict_t *d = flick_dict_new(cap);
    if (d != NULL) d->header.flags = (uint16_t)(d->header.flags | (uint16_t)FLICK_FLAG_UTF16_KEYS);
    return d;
}

void flick_dict_ro_set(flick_dict_t *dict, flick_utf16_t *key, flick_header_t *val) {
    if (dict == NULL || key == NULL) return;
    if (val != NULL) (void)flick_rc_retain(val);
    for (uint32_t i = 0u; i < dict->len; ++i) {
        const flick_utf16_t *ek = (const flick_utf16_t *)(uintptr_t)dict->entries[i].key;
        if (flick_utf16_eq(ek, key)) {
            flick_header_t *old = dict->entries[i].val;
            dict->entries[i].val = val;
            if (old != NULL) flick_rc_release(old);
            return;
        }
    }
    if (dict->len < dict->cap) {
        (void)flick_rc_retain(&key->header);
        dict->entries[dict->len].key = (const char *)(uintptr_t)key;
        dict->entries[dict->len].val = val;
        dict->len += 1u;
    } else if (val != NULL) {
        flick_rc_release(val);
    }
}

flick_dict_t *flick_dict_ro_clone_set(const flick_dict_t *src, flick_utf16_t *key, flick_header_t *val) {
    uint32_t n = src != NULL ? src->len : 0u;
    flick_dict_t *out = flick_dict_ro_new(n + 1u);
    if (out == NULL) return NULL;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_dict_ro_set(out, (flick_utf16_t *)(uintptr_t)src->entries[i].key, src->entries[i].val);
    }
    flick_dict_ro_set(out, key, val);
    return out;
}

flick_dict_t *flick_dict_ro_clone_remove(const flick_dict_t *src, const flick_utf16_t *key) {
    uint32_t n = src != NULL ? src->len : 0u;
    flick_dict_t *out = flick_dict_ro_new(n);
    if (out == NULL || src == NULL) return out;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_utf16_t *ek = (flick_utf16_t *)(uintptr_t)src->entries[i].key;
        if (!flick_utf16_eq(ek, key)) flick_dict_ro_set(out, ek, src->entries[i].val);
    }
    return out;
}

uint32_t flick_dict_ro_len(const flick_dict_t *dict) { return dict != NULL ? dict->len : 0u; }

int32_t flick_dict_ro_has(const flick_dict_t *dict, const flick_utf16_t *key) {
    if (dict == NULL || key == NULL) return 0;
    for (uint32_t i = 0u; i < dict->len; ++i) {
        if (flick_utf16_eq((const flick_utf16_t *)(uintptr_t)dict->entries[i].key, key)) return 1;
    }
    return 0;
}

flick_header_t *flick_dict_ro_get(const flick_dict_t *dict, const flick_utf16_t *key) {
    if (dict == NULL || key == NULL) return NULL;
    for (uint32_t i = 0u; i < dict->len; ++i) {
        if (flick_utf16_eq((const flick_utf16_t *)(uintptr_t)dict->entries[i].key, key)) {
            flick_header_t *v = dict->entries[i].val;
            if (v != NULL) (void)flick_rc_retain(v);
            return v;
        }
    }
    return NULL;
}

flick_utf16_t *flick_dict_ro_key_at(const flick_dict_t *dict, uint32_t idx) {
    if (dict == NULL || idx >= dict->len) return NULL;
    flick_utf16_t *k = (flick_utf16_t *)(uintptr_t)dict->entries[idx].key;
    if (k != NULL) (void)flick_rc_retain(&k->header);
    return k;
}

flick_header_t *flick_dict_ro_val_at(const flick_dict_t *dict, uint32_t idx) {
    if (dict == NULL || idx >= dict->len) return NULL;
    flick_header_t *v = dict->entries[idx].val;
    if (v != NULL) (void)flick_rc_retain(v);
    return v;
}

flick_dict_t *flick_dict_ro_diff(const flick_dict_t *self, const flick_dict_t *that) {
    uint32_t ns = self != NULL ? self->len : 0u;
    uint32_t nt = that != NULL ? that->len : 0u;
    flick_dict_t *out = flick_dict_ro_new(ns + nt);
    if (out == NULL) return NULL;
    for (uint32_t i = 0u; i < ns; ++i) {
        flick_utf16_t *k = (flick_utf16_t *)(uintptr_t)self->entries[i].key;
        if (!flick_dict_ro_has(that, k)) flick_dict_ro_set(out, k, self->entries[i].val);
    }
    for (uint32_t i = 0u; i < nt; ++i) {
        flick_utf16_t *k = (flick_utf16_t *)(uintptr_t)that->entries[i].key;
        if (!flick_dict_ro_has(self, k)) flick_dict_ro_set(out, k, that->entries[i].val);
    }
    return out;
}
