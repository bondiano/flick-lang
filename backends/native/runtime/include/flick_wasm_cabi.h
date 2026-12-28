/*
 * Freestanding WebAssembly Canonical ABI arena, UTF-16 string/list adapters,
 * Perceus heap counters, generation-checked resource handles, and opt-in
 * async callback/cancellation ticket state (#2537).
 *
 * Strictly separates canonical ABI buffers (`cabi_realloc` + `flick_arena_*`)
 * from private Perceus RC heap layout (`flick_header_t` stays guest-private).
 */
#ifndef FLICK_WASM_CABI_H
#define FLICK_WASM_CABI_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "flick_native.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Canonical ABI allocator & call-scoped scratch arena (separate from RC heap). */
void *cabi_realloc(void *old_ptr, size_t old_size, size_t align, size_t new_size);
uint32_t flick_arena_mark(void);
void flick_arena_reset(uint32_t mark);

/* Core ownership tokens (never expose private RC header offsets to callers). */
void *flick_retain(void *ptr);
void flick_release(void *ptr);
uint32_t flick_rc_unique(const void *ptr);

/* Freestanding wasm32 synchronous typed error register (zero POSIX / 0 imports). */
void flick_wasm_err_set(uint64_t err_bits, uint32_t err_is_ptr);
uint32_t flick_wasm_err_pending(void);
uint32_t flick_wasm_err_take(uint64_t *bits_out, uint32_t *is_ptr_out);

/* Guest Perceus heap counters matching `tools/wasm-perceus/measure.mjs`. */
uint32_t flick_heap_live_objects(void);
uint32_t flick_heap_live_bytes(void);
uint32_t flick_heap_peak_live_bytes(void);
uint32_t flick_heap_allocations(void);
uint32_t flick_heap_reuses(void);
uint32_t flick_heap_in_place_reuses(void);

/* Canonical UTF-16 validation & string lift/lower (`string-encoding=utf16`). */
bool flick_cabi_utf16_well_formed(const uint16_t *units, uint32_t len);
flick_utf16_t *flick_cabi_lift_utf16(const uint16_t *units, uint32_t len);
uint32_t flick_cabi_lower_utf16(flick_utf16_t *str, uint32_t *out_pair);
uint32_t flick_cabi_lower_utf16_borrowed(const flick_utf16_t *str, uint32_t *out_pair);

/* Canonical nested list<string> lift/lower with rollback on mid-list failure. */
typedef struct flick_cabi_str_pair {
    uint32_t ptr;
    uint32_t len;
} flick_cabi_str_pair_t;

typedef struct flick_cabi_str_list {
    flick_header_t header;
    uint32_t len;
    flick_utf16_t *items[1];
} flick_cabi_str_list_t;

flick_cabi_str_list_t *flick_cabi_lift_str_list(const flick_cabi_str_pair_t *pairs, uint32_t count);
uint32_t flick_cabi_lower_str_list(flick_cabi_str_list_t *list, uint32_t *out_pair);

/* Generation-checked opaque resource handles with LIFO finalizer logging. */
uint32_t flick_cabi_handle_new(flick_header_t *owned_payload, uint32_t finalizer_tag);
flick_header_t *flick_cabi_handle_borrow(uint32_t handle);
int32_t flick_cabi_handle_drop(uint32_t handle);
uint32_t flick_cabi_live_handles(void);
uint32_t flick_cabi_finalizer_count(void);
uint32_t flick_cabi_finalizer_at(uint32_t index);
void flick_cabi_finalizer_reset(void);

/* Opt-in async callback / cancellation state (profiles declaring async only). */
uint32_t flick_cabi_cb_start(int32_t seed, flick_header_t *owned_scope, uint32_t fin_tag);
int32_t flick_cabi_cb_finish(uint32_t ticket, int32_t abort_flag, int32_t delta, int32_t *out_val);
int32_t flick_cabi_cb_cancel(uint32_t ticket);
uint32_t flick_cabi_cb_closes(void);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_WASM_CABI_H */
