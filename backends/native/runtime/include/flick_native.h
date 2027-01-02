/* Flick Native Runtime C99 ABI v1 (POSIX bindings in <flick_native_posix.h>). */
#ifndef FLICK_NATIVE_H
#define FLICK_NATIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define FLICK_NATIVE_ABI_VERSION 1u

uint32_t flick_native_abi_version(void);

typedef enum flick_tag {
    FLICK_TAG_BOX = 1,
    FLICK_TAG_UTF16 = 2,
    FLICK_TAG_CLOSURE = 3,
    FLICK_TAG_ADT = 4,
    FLICK_TAG_REF = 5,
    FLICK_TAG_TASK = 6,
    FLICK_TAG_CONT = 7,
    FLICK_TAG_FOREIGN = 8,
    FLICK_TAG_BYTES = 9,
    FLICK_TAG_ARRAY = 10,
    FLICK_TAG_LIST = 11,
    FLICK_TAG_OWNED_ARRAY = 12,
    FLICK_TAG_HAMT_LEAF = 13,
    FLICK_TAG_HAMT_BRANCH = 14,
    FLICK_TAG_HAMT = 15,
    FLICK_TAG_HAMT_TRANSIENT = 16,
    FLICK_TAG_TRIE_NODE = 17,
    FLICK_TAG_TRIE = 18,
    FLICK_TAG_TRIE_TRANSIENT = 19,
    FLICK_TAG_HASHRING = 20,
    FLICK_TAG_HASHRING_TRANSIENT = 21,
    FLICK_TAG_SEQ = 22
} flick_tag_t;

enum {
    FLICK_FLAG_NONE = 0u,
    FLICK_FLAG_STATIC = 1u << 0,
    FLICK_FLAG_ARENA = 1u << 1,
    FLICK_FLAG_UNIQUE_REUSED = 1u << 2,
    FLICK_FLAG_LOCAL_TRACKED = 1u << 3,
    FLICK_FLAG_SLAB = 1u << 4
};

typedef enum flick_error_kind {
    FLICK_OK = 0,
    FLICK_ERR_FAIL = 1,
    FLICK_ERR_DIE = 2,
    FLICK_ERR_INTERRUPTED = 3,
    FLICK_ERR_DOUBLE_RESUME = 4,
    FLICK_ERR_EXPIRED_HANDLE = 5,
    FLICK_ERR_CLOSED_OWNER = 6,
    FLICK_ERR_CYCLE_POLICY = 7,
    FLICK_ERR_INVALID_ARG = 8,
    FLICK_ERR_OOM = 9,
    FLICK_ERR_ARITHMETIC = 10,
    FLICK_ERR_ABI_MISMATCH = 11,
    FLICK_ERR_LAYOUT_MISMATCH = 12,
    FLICK_ERR_UNSUPPORTED_CAP = 13
} flick_error_kind_t;

typedef struct flick_error {
    flick_error_kind_t kind;
    int32_t code;
    const char *message;
} flick_error_t;

static inline flick_error_t flick_error_ok(void) {
    flick_error_t err;
    err.kind = FLICK_OK;
    err.code = 0;
    err.message = NULL;
    return err;
}

static inline flick_error_t flick_error_make(
    flick_error_kind_t kind,
    int32_t code,
    const char *message
) {
    flick_error_t err;
    err.kind = kind;
    err.code = code;
    err.message = message;
    return err;
}

typedef struct flick_header flick_header_t;
typedef void (*flick_drop_fn)(flick_header_t *obj);

struct flick_header {
    uint32_t rc;
    uint16_t tag;
    uint16_t flags;
    uint32_t size;
    uint32_t arena_gen;
    flick_drop_fn drop;
};

typedef enum flick_val_kind {
    FLICK_VAL_UNIT = 0,
    FLICK_VAL_BOOL = 1,
    FLICK_VAL_I32 = 2,
    FLICK_VAL_I64 = 3,
    FLICK_VAL_U64 = 4,
    FLICK_VAL_F32 = 5,
    FLICK_VAL_F64 = 6,
    FLICK_VAL_OBJ = 7
} flick_val_kind_t;

typedef struct flick_val {
    flick_val_kind_t kind;
    uint32_t reserved;
    union {
        int32_t i32;
        int64_t i64;
        uint64_t u64;
        float f32;
        double f64;
        flick_header_t *obj;
    } as;
} flick_val_t;

static inline flick_val_t flick_val_unit(void) {
    flick_val_t v;
    v.kind = FLICK_VAL_UNIT;
    v.reserved = 0u;
    v.as.u64 = 0u;
    return v;
}

static inline flick_val_t flick_val_bool(bool b) {
    flick_val_t v;
    v.kind = FLICK_VAL_BOOL;
    v.reserved = 0u;
    v.as.i32 = b ? 1 : 0;
    return v;
}

static inline flick_val_t flick_val_i32(int32_t x) {
    flick_val_t v;
    v.kind = FLICK_VAL_I32;
    v.reserved = 0u;
    v.as.i32 = x;
    return v;
}

static inline flick_val_t flick_val_i64(int64_t x) {
    flick_val_t v;
    v.kind = FLICK_VAL_I64;
    v.reserved = 0u;
    v.as.i64 = x;
    return v;
}

static inline flick_val_t flick_val_f64(double x) {
    flick_val_t v;
    v.kind = FLICK_VAL_F64;
    v.reserved = 0u;
    v.as.f64 = x;
    return v;
}

static inline flick_val_t flick_val_obj(flick_header_t *obj) {
    flick_val_t v;
    v.kind = FLICK_VAL_OBJ;
    v.reserved = 0u;
    v.as.obj = obj;
    return v;
}

/* --------------------------------------------------------------------------
 * Perceus RC allocator, reuse, aggregates, closures, and M3 Ref cells
 * -------------------------------------------------------------------------- */

typedef struct flick_alloc_stats {
    uint64_t allocations;
    uint64_t frees;
    uint64_t live_allocations;
    uint64_t reuses;
    uint64_t pool_reuses;
    uint64_t live_bytes;
    uint64_t peak_live_bytes;
    uint64_t peak_live_allocations;
    uint64_t ref_cycles_detected;
} flick_alloc_stats_t;

#ifdef __wasm__
void *flick_wasm_page_alloc(size_t bytes);
void *flick_wasm_calloc(size_t count, size_t size);
void *flick_wasm_try_calloc(size_t count, size_t size);
void flick_wasm_free(void *ptr);
#endif

flick_alloc_stats_t flick_alloc_stats(void);
void flick_alloc_stats_reset(void);
void flick_rc_pool_drain(void);

flick_header_t *flick_rc_alloc(uint32_t total_size, uint16_t tag, flick_drop_fn drop);
flick_header_t *flick_rc_retain(flick_header_t *obj);
void flick_rc_release(flick_header_t *obj);
bool flick_rc_is_unique(const flick_header_t *obj);
flick_header_t *flick_rc_drop_reuse(flick_header_t *obj);
flick_header_t *flick_rc_reuse(
    flick_header_t *token,
    uint32_t total_size,
    uint16_t tag,
    flick_drop_fn drop
);

flick_val_t flick_val_retain(flick_val_t val);
void flick_val_release(flick_val_t val);

typedef struct flick_adt {
    flick_header_t header;
    uint32_t ctor_tag;
    uint32_t field_count;
    flick_val_t fields[1];
} flick_adt_t;

flick_adt_t *flick_adt_new(uint32_t ctor_tag, uint32_t field_count, const flick_val_t *fields);
flick_adt_t *flick_adt_reuse(
    flick_header_t *token,
    uint32_t ctor_tag,
    uint32_t field_count,
    const flick_val_t *fields
);
uint32_t flick_adt_tag(const flick_adt_t *adt);
uint32_t flick_adt_field_count(const flick_adt_t *adt);
flick_val_t flick_adt_field_borrow(const flick_adt_t *adt, uint32_t index);

typedef struct flick_closure flick_closure_t;
typedef flick_val_t (*flick_closure_fn)(
    const flick_closure_t *self,
    flick_val_t arg,
    flick_error_t *err_out
);

struct flick_closure {
    flick_header_t header;
    flick_closure_fn entry;
    uint32_t env_len;
    uint32_t arity;
    flick_val_t env[1];
};

flick_closure_t *flick_closure_new(
    flick_closure_fn entry,
    uint32_t arity,
    uint32_t env_len,
    const flick_val_t *captures
);
flick_val_t flick_closure_call(
    flick_closure_t *closure,
    flick_val_t arg,
    flick_error_t *err_out
);

typedef struct flick_ref {
    flick_header_t header;
    flick_val_t value;
} flick_ref_t;

flick_ref_t *flick_ref_new(flick_val_t initial);
flick_val_t flick_ref_get_retained(const flick_ref_t *ref);
void flick_ref_set(flick_ref_t *ref, flick_val_t next_value);
flick_error_t flick_ref_set_acyclic(flick_ref_t *ref, flick_val_t next_value);
void flick_ref_clear(flick_ref_t *ref);

typedef struct flick_foreign_box {
    flick_header_t header;
    void *payload;
    void (*finalizer)(void *payload);
} flick_foreign_box_t;

flick_foreign_box_t *flick_foreign_new(void *payload, void (*finalizer)(void *payload));
void *flick_foreign_payload(const flick_foreign_box_t *box);

/* --------------------------------------------------------------------------
 * Immutable UTF-16 strings (BMP + surrogate code units)
 * -------------------------------------------------------------------------- */

typedef struct flick_utf16 {
    flick_header_t header;
    uint32_t len;
    uint32_t reserved;
    uint16_t units[1];
} flick_utf16_t;

flick_utf16_t *flick_utf16_from_units(const uint16_t *units, uint32_t len);
flick_utf16_t *flick_utf16_from_ascii(const char *ascii, uint32_t len);
uint32_t flick_utf16_len(const flick_utf16_t *str);
uint16_t flick_utf16_unit_at(const flick_utf16_t *str, uint32_t index);
flick_utf16_t *flick_utf16_slice(const flick_utf16_t *str, uint32_t start, uint32_t end);
flick_utf16_t *flick_utf16_slice_i32(const flick_utf16_t *str, int32_t start, int32_t end);
int32_t flick_utf16_index_of(const flick_utf16_t *haystack, const flick_utf16_t *needle);
int32_t flick_utf16_last_index_of(const flick_utf16_t *haystack, const flick_utf16_t *needle);
flick_utf16_t *flick_utf16_concat(const flick_utf16_t *lhs, const flick_utf16_t *rhs);
bool flick_utf16_eq(const flick_utf16_t *lhs, const flick_utf16_t *rhs);
int32_t flick_utf16_cmp(const flick_utf16_t *lhs, const flick_utf16_t *rhs);
uint64_t flick_utf16_hash(const flick_utf16_t *str);
flick_utf16_t *flick_utf16_from_i64(int64_t value);
flick_utf16_t *flick_utf16_from_u64(uint64_t value);

/* --------------------------------------------------------------------------
 * Contiguous dense typed arrays / Lists / OwnedArrays & immutable Bytes
 * -------------------------------------------------------------------------- */

typedef enum flick_elem_kind {
    FLICK_ELEM_SCALAR = 0,
    FLICK_ELEM_PTR = 1,
    FLICK_ELEM_AGG_MANAGED = 2
} flick_elem_kind_t;

typedef void (*flick_elem_fn)(void *elem);
typedef flick_header_t *(*flick_elem_box_fn)(const void *elem);
typedef void (*flick_elem_unbox_fn)(uint64_t bits, void *dst);

typedef struct flick_array {
    flick_header_t header;
    uint32_t len;
    uint32_t elem_size;
    uint32_t elem_kind;
    uint32_t cap;
    uint8_t *data;
    struct flick_array *owner;
    flick_elem_fn elem_drop;
    flick_elem_fn elem_retain;
    flick_elem_box_fn elem_box;
    const char *const *field_keys;
    flick_elem_unbox_fn elem_unbox;
} flick_array_t;

flick_array_t *flick_array_new(uint32_t len, uint32_t cap, uint32_t elem_size, uint32_t elem_kind, uint16_t tag);
flick_array_t *flick_array_new_agg(uint32_t len, uint32_t cap, uint32_t elem_size, flick_elem_fn elem_drop, flick_elem_fn elem_retain, uint16_t tag);
void flick_array_set_field_keys(flick_array_t *arr, const char *const *keys);
flick_array_t *flick_array_clone(const flick_array_t *src, uint16_t tag);
flick_array_t *flick_array_concat(const flick_array_t *lhs, const flick_array_t *rhs);
flick_array_t *flick_array_tail_slice(flick_array_t *src, uint32_t skip);
flick_array_t *flick_array_push_bytes(flick_array_t *arr, const void *elem_ptr);
uint32_t flick_array_len(const flick_array_t *arr);
uint32_t flick_array_elem_kind(const flick_array_t *arr);
uint8_t *flick_array_data(const flick_array_t *arr);
void flick_array_store_ptr(flick_array_t *arr, uint32_t index, flick_header_t *val);
flick_header_t *flick_array_load_ptr_retained(const flick_array_t *arr, uint32_t index);
void flick_local_region_enter(void);
void flick_local_region_exit(void);

typedef struct flick_owned_array {
    flick_header_t header;
    flick_array_t *backing;
    uint32_t start;
    uint32_t end;
} flick_owned_array_t;

flick_owned_array_t *flick_owned_new(flick_array_t *backing, uint32_t start, uint32_t end);
uint32_t flick_owned_len(const flick_owned_array_t *arr);
uint32_t flick_owned_start(const flick_owned_array_t *arr);
uint32_t flick_owned_end(const flick_owned_array_t *arr);
flick_array_t *flick_owned_backing(const flick_owned_array_t *arr);
uint8_t *flick_owned_data_ptr(const flick_owned_array_t *arr);
flick_owned_array_t *flick_owned_slice_view(const flick_owned_array_t *arr);
flick_array_t *flick_owned_to_list(const flick_owned_array_t *arr);
int32_t flick_owned_join_check(const flick_owned_array_t *lhs, const flick_owned_array_t *rhs);

typedef struct flick_bytes {
    flick_header_t header;
    uint32_t len;
    uint32_t reserved;
    uint8_t data[1];
} flick_bytes_t;

flick_bytes_t *flick_bytes_alloc_uninit(uint32_t len);
flick_bytes_t *flick_bytes_new(const uint8_t *src, uint32_t len);
uint32_t flick_bytes_len(const flick_bytes_t *b);
const uint8_t *flick_bytes_data(const flick_bytes_t *b);
int32_t flick_bytes_at(const flick_bytes_t *b, uint32_t index);
bool flick_bytes_get(const flick_bytes_t *b, int32_t index, int32_t *out_byte);
flick_bytes_t *flick_bytes_slice(const flick_bytes_t *b, int32_t start, int32_t end);
bool flick_bytes_equal_ct(const flick_bytes_t *lhs, const flick_bytes_t *rhs);
flick_bytes_t *flick_bytes_encode_utf8(const flick_utf16_t *str);
flick_utf16_t *flick_bytes_decode_utf8(const flick_bytes_t *b);
flick_array_t *flick_bytes_to_list(const flick_bytes_t *b);
flick_bytes_t *flick_bytes_from_list(const flick_array_t *list, int32_t *err_index_out, int32_t *err_val_out);

/* --------------------------------------------------------------------------
 * Causes (R8), cold tasks, handlers, and one-shot continuations
 * -------------------------------------------------------------------------- */

typedef enum flick_reason_kind {
    FLICK_REASON_FAIL = 1,
    FLICK_REASON_DIE = 2,
    FLICK_REASON_INT = 3
} flick_reason_kind_t;

typedef struct flick_reason {
    flick_reason_kind_t kind;
    int32_t code;
    uint64_t fiber_id;
    const char *message;
    bool thrown;
} flick_reason_t;

typedef struct flick_cause {
    flick_reason_t *reasons;
    uint32_t len;
    uint32_t cap;
} flick_cause_t;

flick_cause_t flick_cause_empty(void);
flick_cause_t flick_cause_fail(int32_t code, const char *message);
flick_cause_t flick_cause_die(int32_t code, const char *message, bool thrown);
flick_cause_t flick_cause_int(uint64_t fiber_id);
flick_cause_t flick_cause_clone(const flick_cause_t *cause);
void flick_cause_free(flick_cause_t *cause);
flick_cause_t flick_cause_concat(const flick_cause_t *lhs, const flick_cause_t *rhs);
flick_cause_t flick_cause_combine(const flick_cause_t *lhs, const flick_cause_t *rhs);
flick_cause_t flick_cause_elect(const flick_cause_t *cause);
bool flick_cause_has_die(const flick_cause_t *cause);
bool flick_cause_is_empty(const flick_cause_t *cause);
bool flick_cause_is_only_int(const flick_cause_t *cause);
const flick_reason_t *flick_cause_primary_fail(const flick_cause_t *cause);

typedef struct flick_exit {
    bool is_ok;
    flick_val_t value;
    flick_cause_t cause;
} flick_exit_t;

flick_exit_t flick_exit_ok(flick_val_t value);
flick_exit_t flick_exit_fail(flick_cause_t cause);
void flick_exit_release(flick_exit_t *exit_val);

typedef struct flick_scope flick_scope_t;
typedef struct flick_task flick_task_t;

typedef flick_exit_t (*flick_task_fn)(flick_task_t *self, void *env);
typedef flick_exit_t (*flick_supervisor_fn)(
    const flick_cause_t *cause,
    bool shutdown,
    void *user_data
);

flick_task_t *flick_task_cold(flick_task_fn fn, void *env, void (*drop_env)(void *));
uint64_t flick_task_id(const flick_task_t *task);
bool flick_task_is_started(const flick_task_t *task);
bool flick_task_is_done(const flick_task_t *task);
void flick_task_mask(flick_task_t *task);
void flick_task_unmask(flick_task_t *task);
bool flick_task_interrupt_point(flick_task_t *task);
void flick_task_interrupt(flick_task_t *task, uint64_t by_fiber);
flick_exit_t flick_task_run(flick_task_t *task);
flick_exit_t flick_task_join(flick_task_t *task);
void flick_task_release(flick_task_t *task);

typedef struct flick_cont flick_cont_t;
typedef flick_val_t (*flick_cont_fn)(flick_val_t resumed, void *env, flick_error_t *err_out);

flick_cont_t *flick_cont_new(flick_cont_fn fn, void *env, void (*drop_env)(void *));
bool flick_cont_is_consumed(const flick_cont_t *cont);
flick_val_t flick_cont_resume(flick_cont_t *cont, flick_val_t value, flick_error_t *err_out);
void flick_cont_release(flick_cont_t *cont);

typedef flick_val_t (*flick_handler_arm_fn)(
    uint32_t op_id,
    flick_val_t arg,
    flick_cont_t *cont,
    void *env,
    flick_error_t *err_out
);

typedef struct flick_handler_frame {
    uint64_t effect_id;
    flick_handler_arm_fn arm;
    void *env;
    struct flick_handler_frame *prev;
} flick_handler_frame_t;

void flick_handler_push(flick_handler_frame_t *frame);
void flick_handler_pop(flick_handler_frame_t *frame);
flick_val_t flick_handler_perform(
    uint64_t effect_id,
    uint32_t op_id,
    flick_val_t arg,
    flick_cont_t *cont,
    flick_error_t *err_out
);

/* --------------------------------------------------------------------------
 * Scoped owners (C0-C6, R1-R4), arenas, and SafeUse/T4' foreign callbacks
 * -------------------------------------------------------------------------- */

typedef enum flick_owner_state {
    FLICK_OWNER_OPEN = 0,
    FLICK_OWNER_CLOSING = 1,
    FLICK_OWNER_FINALIZING = 2,
    FLICK_OWNER_CLOSED = 3
} flick_owner_state_t;

typedef struct flick_handle {
    flick_scope_t *scope;
    uint64_t generation;
    uint32_t slot;
} flick_handle_t;

typedef flick_cause_t (*flick_hook_fn)(void *user_data);
typedef flick_cause_t (*flick_finalizer_fn)(const flick_exit_t *outcome, void *user_data);
typedef flick_error_t (*flick_callback_fn)(flick_val_t arg, void *user_data, flick_val_t *result);

typedef struct flick_callback_handle {
    flick_scope_t *scope;
    uint64_t generation;
    uint32_t slot;
} flick_callback_handle_t;

flick_scope_t *flick_scope_open(flick_scope_t *parent);
flick_owner_state_t flick_scope_state(const flick_scope_t *scope);
uint64_t flick_scope_generation(const flick_scope_t *scope);
bool flick_scope_generation_live(const flick_scope_t *scope, uint64_t generation);
flick_error_t flick_scope_on_close(flick_scope_t *scope, flick_hook_fn hook, void *user_data);
flick_cause_t flick_scope_defer(flick_scope_t *scope, flick_finalizer_fn fin, void *user_data);
flick_error_t flick_scope_spawn(
    flick_scope_t *scope,
    flick_task_t *task,
    flick_supervisor_fn supervisor,
    void *supervisor_data
);
flick_handle_t flick_scope_arena_alloc(flick_scope_t *scope, size_t size, void **ptr_out);
bool flick_scope_handle_valid(flick_handle_t handle);
void *flick_scope_handle_deref(flick_handle_t handle, flick_error_t *err_out);

flick_error_t flick_callback_register(
    flick_scope_t *scope,
    flick_callback_fn fn,
    void *user_data,
    bool one_shot,
    flick_callback_handle_t *out_handle
);
flick_error_t flick_callback_invoke(
    flick_callback_handle_t handle,
    flick_val_t arg,
    flick_val_t *result_out
);
flick_error_t flick_callback_settle(flick_callback_handle_t handle);

flick_exit_t flick_scope_close(flick_scope_t *scope, flick_exit_t body_outcome);
void flick_scope_destroy(flick_scope_t *scope);

/* --------------------------------------------------------------------------
 * Portable numeric primitives matching docs/backends/numeric-policy.md
 * -------------------------------------------------------------------------- */

int32_t flick_i32_add(int32_t a, int32_t b);
int32_t flick_i32_sub(int32_t a, int32_t b);
int32_t flick_i32_mul(int32_t a, int32_t b);
int32_t flick_i32_div(int32_t a, int32_t b);
int32_t flick_i32_rem(int32_t a, int32_t b);
int32_t flick_i32_shl(int32_t a, int32_t shift);
int32_t flick_i32_shr(int32_t a, int32_t shift);
int32_t flick_i32_shr_u(int32_t a, int32_t shift);
flick_error_t flick_i32_checked_add(int32_t a, int32_t b, int32_t *out);
flick_error_t flick_i32_checked_div(int32_t a, int32_t b, int32_t *out);
flick_error_t flick_i32_unsafe_div(int32_t a, int32_t b, int32_t *out);
flick_error_t flick_i32_unsafe_rem(int32_t a, int32_t b, int32_t *out);

int64_t flick_i64_add(int64_t a, int64_t b);
int64_t flick_i64_sub(int64_t a, int64_t b);
int64_t flick_i64_mul(int64_t a, int64_t b);
int64_t flick_i64_div(int64_t a, int64_t b);
int64_t flick_i64_rem(int64_t a, int64_t b);
uint32_t flick_u32_div(uint32_t a, uint32_t b);
uint32_t flick_u32_rem(uint32_t a, uint32_t b);
uint64_t flick_u64_div(uint64_t a, uint64_t b);
uint64_t flick_u64_rem(uint64_t a, uint64_t b);

bool flick_f32_same_value_zero(float a, float b);
int32_t flick_f32_compare_total(float a, float b);
bool flick_f64_same_value_zero(double a, double b);
int32_t flick_f64_compare_total(double a, double b);

/* Compact selective-CPS one-shot continuation frames (#2532). */
#include "flick_native_cps.h"

/* Freestanding persistent + bounded edit-token transient collections (#2563). */
#include "flick_native_collections.h"

/* Versioned VM / native / standalone library ABI boundary (#2531). */
#include "flick_native_boundary.h"

/* Bounded slab bump-pointer arenas for inferred temporaries (#2564). */
#include "flick_native_arena.h"

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_H */
