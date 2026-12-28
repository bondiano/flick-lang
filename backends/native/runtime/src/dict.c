/*
 * Freestanding C99 runtime class dictionary table (`flick_dict_t`).
 * Keys are NUL-terminated static UTF-8/ASCII method or superclass labels
 * (`"eq"`, `"show"`, `"$Eq"`, ...); values are Perceus RC heap pointers.
 */
#include "flick_native_dict.h"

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

static void drop_dict(flick_header_t *hdr) {
    flick_dict_t *d = (flick_dict_t *)hdr;
    for (uint32_t i = 0u; i < d->len; ++i) {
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
        if (dict_cstr_eq(dict->entries[i].key, key)) {
            flick_header_t *v = dict->entries[i].val;
            if (v != NULL) (void)flick_rc_retain(v);
            return v;
        }
    }
    return NULL;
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
