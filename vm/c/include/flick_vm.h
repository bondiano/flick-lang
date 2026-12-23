/*
 * Flick VM C99 Embedding API (flick-vm-c).
 *
 * Ownership and lifetime rules:
 * - Every handle created by `flick_config_new`, `flick_vm_new`,
 *   `flick_vm_lookup_export`, `flick_val_*` builders, or returned via an
 *   out-parameter (`flick_vm_call`, `flick_vm_step`, `flick_vm_run_until_idle`,
 *   `flick_val_list_get`, `flick_val_record_get`) is heap-allocated and MUST be
 *   released with its matching `*_free` function.
 * - Container mutators (`flick_val_list_push`, `flick_val_tuple_push`,
 *   `flick_val_record_set`, `flick_val_variant_push_field`) borrow and copy the
 *   supplied value; the caller retains ownership of both handles.
 * - Inside a `flick_host_fn_t` callback: `argv` elements are borrowed for the
 *   duration of the callback and MUST NOT be freed; writing a handle to
 *   `*out_result` transfers ownership of that handle to the VM.
 * - Borrowed string pointers (`flick_vm_last_error`, `flick_fn_type_string`,
 *   `flick_val_as_string`, `flick_val_variant_tag`) are NUL-terminated UTF-8
 *   and remain valid until the owning handle is mutated or freed.
 * - `flick_vm_global_live_handles()` tracks every live handle process-wide
 *   (configs, VMs, functions, values) and reaches 0 when all handles are freed.
 * - `flick_vm_live_handles(vm)` tracks live child handles (functions and
 *   VM-returned values) associated with `vm`.
 */

#ifndef FLICK_VM_H
#define FLICK_VM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Opaque handle types. */
typedef struct flick_vm flick_vm_t;
typedef struct flick_config flick_config_t;
typedef struct flick_fn flick_fn_t;
typedef struct flick_val flick_val_t;

#ifdef FLICK_VM_MOBILE
/* Available with flick-vm-c's dist-mobile feature. Use one handle per view
 * on its UI thread. The image is borrowed only during construction. Exactly
 * one module must export viewport, init, update and view. */
typedef struct flick_mobile flick_mobile_t;
flick_mobile_t *flick_mobile_new(const uint8_t *bytes, size_t length);
/* An out-of-bounds tap is ignored. A failed update keeps the prior frame. */
bool flick_mobile_tap(flick_mobile_t *game, int32_t x, int32_t y);
/* Send one pointer in logical viewport units. Cancel on interruption,
 * multitouch or a coordinate transform change. The VM recognizes taps
 * and drags, so don't also call flick_mobile_tap for these contacts. */
enum {
    FLICK_MOBILE_DOWN = 0, FLICK_MOBILE_MOVE = 1,
    FLICK_MOBILE_UP = 2, FLICK_MOBILE_CANCEL = 3
};
enum {
    FLICK_MOBILE_ERROR = -1, FLICK_MOBILE_IDLE = 0,
    FLICK_MOBILE_CHANGED = 1, FLICK_MOBILE_TAPPED = 2
};
int32_t flick_mobile_pointer(flick_mobile_t *game, int32_t phase, int32_t x, int32_t y);
/* Borrowed until tap, a non-idle pointer result, or free. NULL on invalid arguments.
 * The native views and runtime ship together. The buffer starts with the
 * logical width and height, then commands until the end of the buffer.
 * Each command contains op, x, y, a, b, size, ARGB, UTF-8 byte length,
 * followed by exactly that many bytes without padding or terminator.
 * All words are little-endian 32-bit integers, possibly unaligned.
 *   0 disk   (x,y) radius a          1 ring   as disk, stroke size
 *   2 line   (x,y) to (a,b), size    3 box    (x,y) w=a h=b radius=size
 *   4 label  center (x,y), font size a, style b (regular, bold, serif bold)
 *   5 sky    y to b, ARGB to RGB size   6 glow  (x,y) radius a */
const uint8_t *flick_mobile_frame(const flick_mobile_t *game, size_t *len);
void flick_mobile_free(flick_mobile_t *game);
#endif

/* Stable C status codes. */
typedef enum flick_status {
    FLICK_OK = 0,
    FLICK_ERR_INVALID_ARG = 1,
    FLICK_ERR_IMAGE = 2,
    FLICK_ERR_MISSING_EXPORT = 3,
    FLICK_ERR_SIGNATURE_MISMATCH = 4,
    FLICK_ERR_TYPE_MISMATCH = 5,
    FLICK_ERR_CAPABILITY_DENIED = 6,
    FLICK_ERR_LIMIT_FUEL = 7,
    FLICK_ERR_LIMIT_HEAP = 8,
    FLICK_ERR_LIMIT_WALL_TIME = 9,
    FLICK_ERR_LIMIT_STACK = 10,
    FLICK_ERR_TYPED_ERROR = 11,
    FLICK_ERR_IDLE = 12,
    FLICK_ERR_INTERNAL = 13
} flick_status_t;

/* Sandbox capability bitmask constants (pure + console are always permitted). */
#define FLICK_CAP_PURE    (0u)
#define FLICK_CAP_FS      (1u << 0)
#define FLICK_CAP_NET     (1u << 1)
#define FLICK_CAP_PROCESS (1u << 2)
#define FLICK_CAP_ENV     (1u << 3)
#define FLICK_CAP_CLOCK   (1u << 4)
#define FLICK_CAP_RANDOM  (1u << 5)
#define FLICK_CAP_FFI     (1u << 6)
#define FLICK_CAP_PLUGINS (1u << 7)
#define FLICK_CAP_GRAPHICS (1u << 8)
#define FLICK_CAP_WINDOW   (1u << 9)
#define FLICK_CAP_INPUT    (1u << 10)
#define FLICK_CAP_ALL      (0x7FFu)

/* Embeddable value discriminant tags. */
typedef enum flick_val_kind {
    FLICK_VAL_UNIT = 0,
    FLICK_VAL_BOOL = 1,
    FLICK_VAL_INT = 2,
    FLICK_VAL_INT64 = 3,
    FLICK_VAL_FLOAT = 4,
    FLICK_VAL_STRING = 5,
    FLICK_VAL_BYTES = 6,
    FLICK_VAL_LIST = 7,
    FLICK_VAL_TUPLE = 8,
    FLICK_VAL_RECORD = 9,
    FLICK_VAL_VARIANT = 10
} flick_val_kind_t;

/* Outcome kind produced by `flick_vm_step` and `flick_vm_run_until_idle`. */
typedef enum flick_step_kind {
    FLICK_STEP_YIELDED = 0,
    FLICK_STEP_IDLE = 1,
    FLICK_STEP_COMPLETED = 2
} flick_step_kind_t;

/* Step result populated by `flick_vm_step` and `flick_vm_run_until_idle`. */
typedef struct flick_step_result {
    flick_step_kind_t kind;
    flick_status_t status;
    uint64_t fuel_used;
    size_t pending_tasks;
    uint64_t first_pending_task_id;
    bool has_next_timer_ns;
    uint64_t next_timer_ns;
    /* Owned value on COMPLETED (FLICK_OK return or FLICK_ERR_TYPED_ERROR payload); NULL otherwise. */
    flick_val_t *value;
} flick_step_result_t;

/* Action returned by a host callback registered via `flick_vm_register_host_fn`. */
typedef enum flick_host_action {
    FLICK_HOST_READY = 0,
    FLICK_HOST_SUSPEND = 1,
    FLICK_HOST_TYPED_ERROR = 2,
    FLICK_HOST_FAULT = 3
} flick_host_action_t;

/*
 * Host callback invoked when Flick code calls `foreign ... from "host" ...`.
 *
 * - `userdata` is the opaque pointer passed to `flick_vm_register_host_fn`.
 * - `argv` holds `argc` borrowed arguments (do not free them).
 * - For `FLICK_HOST_READY`, `FLICK_HOST_TYPED_ERROR`, or optional
 *   `FLICK_HOST_FAULT` string, write a newly created `flick_val_t *` to
 *   `*out_result`; ownership transfers to the VM.
 * - For `FLICK_HOST_SUSPEND`, `*out_task_id` is pre-populated with a fresh
 *   monotonic non-zero task ID (which the callback may record or replace with
 *   another non-zero ID) and later resume via `flick_vm_wake_task` /
 *   `flick_vm_fail_task`.
 */
typedef flick_host_action_t (*flick_host_fn_t)(
    void *userdata,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result,
    uint64_t *out_task_id
);

/* ---- Handle counters ---- */

size_t flick_vm_global_live_handles(void);
size_t flick_vm_live_handles(const flick_vm_t *vm);

/* ---- Sandbox configuration ---- */

flick_config_t *flick_config_new(void);
void flick_config_free(flick_config_t *cfg);
flick_status_t flick_config_set_capabilities(flick_config_t *cfg, uint32_t cap_mask);
flick_status_t flick_config_set_fuel(flick_config_t *cfg, uint64_t fuel);
flick_status_t flick_config_set_heap_bytes(flick_config_t *cfg, size_t max_bytes);
flick_status_t flick_config_set_wall_time_ms(flick_config_t *cfg, uint64_t wall_time_ms);
flick_status_t flick_config_set_max_stack_depth(flick_config_t *cfg, size_t max_depth);

/* ---- VM lifecycle and diagnostics ---- */

/* Creates a new VM. Passing NULL for `cfg` creates a pure untrusted sandbox. */
flick_vm_t *flick_vm_new(const flick_config_t *cfg);
flick_status_t flick_vm_shutdown(flick_vm_t *vm);
void flick_vm_free(flick_vm_t *vm);
const char *flick_vm_last_error(const flick_vm_t *vm);
size_t flick_vm_heap_live_bytes(const flick_vm_t *vm);
flick_status_t flick_vm_set_drop_budget(flick_vm_t *vm, size_t budget);
size_t flick_vm_pending_drops(const flick_vm_t *vm);
flick_status_t flick_vm_drain_drops(flick_vm_t *vm, size_t budget, size_t *out_drained);

/* ---- Image loading and export lookup ---- */

flick_status_t flick_vm_load_image_bytes(flick_vm_t *vm, const uint8_t *bytes, size_t len);
flick_status_t flick_vm_load_image_file(flick_vm_t *vm, const char *path);
flick_status_t flick_vm_lookup_export(
    flick_vm_t *vm,
    const char *module,
    const char *name,
    flick_fn_t **out_fn
);
const char *flick_fn_type_string(const flick_fn_t *fn);
size_t flick_fn_arity(const flick_fn_t *fn);
void flick_fn_free(flick_fn_t *fn);

/* ---- Host callbacks ---- */

flick_status_t flick_vm_register_host_fn(
    flick_vm_t *vm,
    const char *from,
    const char *name,
    const char *signature,
    flick_host_fn_t callback,
    void *userdata
);

/* ---- Execution and non-blocking scheduler ---- */

flick_status_t flick_vm_call(
    flick_vm_t *vm,
    const flick_fn_t *fn,
    size_t argc,
    const flick_val_t *const *argv,
    flick_val_t **out_result
);
flick_status_t flick_vm_start_call(
    flick_vm_t *vm,
    const flick_fn_t *fn,
    size_t argc,
    const flick_val_t *const *argv
);
flick_status_t flick_vm_step(flick_vm_t *vm, uint64_t fuel, flick_step_result_t *out_step);
flick_status_t flick_vm_run_until_idle(flick_vm_t *vm, flick_step_result_t *out_step);
flick_status_t flick_vm_wake_task(flick_vm_t *vm, uint64_t task_id, const flick_val_t *value);
flick_status_t flick_vm_fail_task(flick_vm_t *vm, uint64_t task_id, const flick_val_t *error);
flick_status_t flick_vm_abandon_call(flick_vm_t *vm);

/* ---- Value constructors ---- */

void flick_val_free(flick_val_t *val);
flick_val_kind_t flick_val_kind(const flick_val_t *val);
flick_val_t *flick_val_unit(void);
flick_val_t *flick_val_bool(bool value);
flick_val_t *flick_val_int(int32_t value);
flick_val_t *flick_val_int64(int64_t value);
flick_val_t *flick_val_float(double value);
flick_val_t *flick_val_string(const char *utf8_nul);
flick_val_t *flick_val_string_len(const char *utf8, size_t len);
flick_val_t *flick_val_bytes(const uint8_t *data, size_t len);
flick_val_t *flick_val_list_new(void);
flick_status_t flick_val_list_push(flick_val_t *list, const flick_val_t *item);
flick_val_t *flick_val_tuple_new(void);
flick_status_t flick_val_tuple_push(flick_val_t *tuple, const flick_val_t *item);
flick_val_t *flick_val_record_new(void);
flick_status_t flick_val_record_set(flick_val_t *record, const char *field, const flick_val_t *value);
flick_val_t *flick_val_variant_new(const char *tag);
flick_status_t flick_val_variant_push_field(flick_val_t *variant, const flick_val_t *field);

/* ---- Value inspectors ---- */

flick_status_t flick_val_as_bool(const flick_val_t *val, bool *out);
flick_status_t flick_val_as_int(const flick_val_t *val, int32_t *out);
flick_status_t flick_val_as_int64(const flick_val_t *val, int64_t *out);
flick_status_t flick_val_as_float(const flick_val_t *val, double *out);
flick_status_t flick_val_as_string(const flick_val_t *val, const char **out_utf8, size_t *out_len);
flick_status_t flick_val_as_bytes(const flick_val_t *val, const uint8_t **out_ptr, size_t *out_len);
size_t flick_val_list_len(const flick_val_t *val);
flick_status_t flick_val_list_get(const flick_val_t *val, size_t index, flick_val_t **out_item);
flick_status_t flick_val_record_get(const flick_val_t *val, const char *field, flick_val_t **out_value);
flick_status_t flick_val_variant_tag(const flick_val_t *val, const char **out_tag);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_VM_H */
