/*
 * Extended C99 runtime helpers for strings, fast string operations, and
 * future runtime slices kept separate from flick_native.h to respect file
 * modularity boundaries.
 */
#ifndef FLICK_NATIVE_EXT_H
#define FLICK_NATIVE_EXT_H

#include "flick_native.h"

#ifdef __wasm__
static inline bool flick_wasm_in_memory(uint32_t address, uint64_t size) {
    return address + size <= (uint64_t)__builtin_wasm_memory_size(0) * 65536u;
}
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Consumes ownership of `lhs` and borrows `rhs`. Appends in place with
 * geometric capacity growth when `lhs` is uniquely owned and mutable. */
flick_utf16_t *flick_utf16_concat_owned(flick_utf16_t *lhs, const flick_utf16_t *rhs);
flick_utf16_t *flick_utf16_prefix_i64(const char *prefix, uint32_t prefix_len, int64_t value);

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

/* Owned list concatenation with geometric capacity growth (`runtime/src/array.c`). */
flick_array_t *flick_array_concat_owned(flick_array_t *lhs, const flick_array_t *rhs);
flick_header_t *flick_array_load_box(const flick_array_t *arr, uint32_t index);
void flick_array_set_len(flick_array_t *arr, uint32_t new_len);
void flick_array_set_box(flick_array_t *arr, flick_elem_box_fn elem_box);
void flick_array_set_unbox(flick_array_t *arr, flick_elem_unbox_fn elem_unbox);

/* Fast dense list kernels (`runtime/src/list_ops.c`). */
flick_array_t *flick_list_range_i32(int32_t start, int32_t end);
flick_array_t *flick_list_reverse(const flick_array_t *xs);
flick_array_t *flick_list_sort_i32(const flick_array_t *xs);
flick_array_t *flick_list_sort_f64(const flick_array_t *xs);
flick_array_t *flick_list_sort_utf16(const flick_array_t *xs);

/* Zero-allocation unboxed scalar Ref operations (`runtime/src/list_ops.c`). */
flick_ref_t *flick_ref_make_i32(int32_t initial);
int32_t flick_ref_get_i32(const flick_ref_t *ref);
void flick_ref_set_i32(flick_ref_t *ref, int32_t next_val);
flick_ref_t *flick_ref_make_i64(int64_t initial);
int64_t flick_ref_get_i64(const flick_ref_t *ref);
void flick_ref_set_i64(flick_ref_t *ref, int64_t next_val);
flick_ref_t *flick_ref_make_f64(double initial);
double flick_ref_get_f64(const flick_ref_t *ref);
void flick_ref_set_f64(flick_ref_t *ref, double next_val);

flick_utf16_t *flick_bytes_encode_base64url(const flick_bytes_t *b);
flick_bytes_t *flick_bytes_decode_base64url(const flick_utf16_t *str);
int32_t flick_f64_to_i32_wrap(double x);
double flick_f64_log(double x);
double flick_f64_round(double x);
int32_t flick_hash_f64(double x);
flick_array_t *flick_list_concat(const flick_array_t *xss);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_EXT_H */
