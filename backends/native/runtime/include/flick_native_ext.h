/*
 * Extended C99 runtime helpers for strings, fast string operations, and
 * future runtime slices kept separate from flick_native.h to respect file
 * modularity boundaries.
 */
#ifndef FLICK_NATIVE_EXT_H
#define FLICK_NATIVE_EXT_H

#include "flick_native.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Consumes ownership of `lhs` and borrows `rhs`. Appends in place with
 * geometric capacity growth when `lhs` is uniquely owned and mutable. */
flick_utf16_t *flick_utf16_concat_owned(flick_utf16_t *lhs, const flick_utf16_t *rhs);

int32_t flick_utf16_to_f64(const flick_utf16_t *str, double *out);
flick_utf16_t *flick_utf16_from_f64(double value);

/* High-level linear-time UTF-16 string operations (`runtime/src/string_ops.c`). */
flick_utf16_t *flick_utf16_join(const flick_utf16_t *sep, const flick_array_t *list);
flick_array_t *flick_utf16_split(const flick_utf16_t *sep, const flick_utf16_t *str);
flick_utf16_t *flick_utf16_replace_all(
    const flick_utf16_t *pattern,
    const flick_utf16_t *replacement,
    const flick_utf16_t *str
);
flick_utf16_t *flick_utf16_trim(const flick_utf16_t *str);
flick_utf16_t *flick_utf16_trim_start(const flick_utf16_t *str);
flick_utf16_t *flick_utf16_trim_end(const flick_utf16_t *str);
/* Returns NULL when any code unit >= 0x80 so caller falls back to full Unicode. */
flick_utf16_t *flick_utf16_to_upper_ascii(const flick_utf16_t *str);
flick_utf16_t *flick_utf16_to_lower_ascii(const flick_utf16_t *str);
bool flick_utf16_starts_with(const flick_utf16_t *prefix, const flick_utf16_t *str);
bool flick_utf16_ends_with(const flick_utf16_t *suffix, const flick_utf16_t *str);
bool flick_utf16_contains(const flick_utf16_t *needle, const flick_utf16_t *str);
flick_utf16_t *flick_utf16_repeat(int32_t count, const flick_utf16_t *str);
flick_utf16_t *flick_utf16_quote_json(const flick_utf16_t *str);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_EXT_H */
