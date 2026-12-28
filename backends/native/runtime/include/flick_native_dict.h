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

typedef struct flick_dict flick_dict_t;

flick_dict_t *flick_dict_new(uint32_t cap);
void flick_dict_set(flick_dict_t *dict, const char *key, flick_header_t *val);
flick_header_t *flick_dict_get(const flick_dict_t *dict, const char *key);
flick_dict_t *flick_dict_site(const char *place, const char *definition);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_DICT_H */
