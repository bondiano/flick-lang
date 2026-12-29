/*
 * Runtime class dictionary table (`flick_dict_t`) for `flick/native`.
 * Freestanding-safe on both native x86_64 and wasm32 targets.
 */
#ifndef FLICK_NATIVE_DICT_H
#define FLICK_NATIVE_DICT_H

#include "flick_native.h"

#ifdef __cplusplus
extern "C" {
#endif

#define FLICK_TAG_DICT 23u
#define FLICK_FLAG_TYPECLASS_DICT (1u << 5)
#define FLICK_FLAG_UTF16_KEYS (1u << 7)

typedef struct flick_dict flick_dict_t;

flick_dict_t *flick_dict_new(uint32_t cap);
void flick_dict_mark_typeclass(flick_dict_t *dict);
void flick_dict_set(flick_dict_t *dict, const char *key, flick_header_t *val);
flick_header_t *flick_dict_get(const flick_dict_t *dict, const char *key);
flick_dict_t *flick_dict_clone(const flick_dict_t *src, uint32_t extra_cap);
flick_dict_t *flick_dict_merge(const flick_dict_t *left, const flick_dict_t *right);
flick_dict_t *flick_dict_ro_new(uint32_t cap);
void flick_dict_ro_set(flick_dict_t *dict, flick_utf16_t *key, flick_header_t *val);
flick_dict_t *flick_dict_ro_clone_set(const flick_dict_t *src, flick_utf16_t *key, flick_header_t *val);
flick_dict_t *flick_dict_ro_clone_remove(const flick_dict_t *src, const flick_utf16_t *key);
uint32_t flick_dict_ro_len(const flick_dict_t *dict);
int32_t flick_dict_ro_has(const flick_dict_t *dict, const flick_utf16_t *key);
flick_header_t *flick_dict_ro_get(const flick_dict_t *dict, const flick_utf16_t *key);
flick_utf16_t *flick_dict_ro_key_at(const flick_dict_t *dict, uint32_t idx);
flick_header_t *flick_dict_ro_val_at(const flick_dict_t *dict, uint32_t idx);
flick_dict_t *flick_dict_ro_diff(const flick_dict_t *self, const flick_dict_t *that);
flick_header_t *flick_record_get_ptr(const flick_header_t *rec, const char *key, uint32_t adt_slot);
uint32_t flick_struct_is_dict(const flick_header_t *obj);
flick_utf16_t *flick_struct_key_utf16(const flick_header_t *obj, uint32_t idx);
flick_header_t *flick_struct_field_at(const flick_header_t *obj, uint32_t idx);
flick_dict_t *flick_dict_site(const char *place, const char *definition);
int32_t flick_val_deep_eq(const flick_header_t *a, const flick_header_t *b);
typedef int32_t (*flick_json_eq_fn)(const flick_header_t *a, const flick_header_t *b);
void flick_register_json_eq(flick_json_eq_fn fn);
flick_header_t *flick_rec_get_utf16(const flick_header_t *rec, const flick_utf16_t *key);
flick_dict_t *flick_rec_extend_utf16(const flick_header_t *rec, flick_utf16_t *key, flick_header_t *val);
flick_dict_t *flick_rec_remove_utf16(const flick_header_t *rec, const flick_utf16_t *key);
flick_dict_t *flick_rec_merge_any(const flick_header_t *left, const flick_header_t *right);
flick_dict_t *flick_rec_sorted_keys_dict(const flick_header_t *rec);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_DICT_H */
