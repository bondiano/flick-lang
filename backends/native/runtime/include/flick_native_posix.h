/*
 * Flick Native Runtime POSIX Host Slice.
 *
 * Strictly separated from <flick_native.h> so freestanding and pure scalar
 * targets never link POSIX/libc I/O or OS clock symbols.
 */
#ifndef FLICK_NATIVE_POSIX_H
#define FLICK_NATIVE_POSIX_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct flick_utf16;
struct flick_array;

void flick_posix_set_argc_argv(int argc, char **argv);
int flick_posix_argc(void);
char **flick_posix_argv(void);
void flick_posix_flush_stdout(void);
int flick_posix_write_stdout(const uint8_t *bytes, size_t len);
int flick_posix_write_stderr(const uint8_t *bytes, size_t len);
int flick_posix_println_utf16(const struct flick_utf16 *str);
int flick_posix_eprintln_utf16(const struct flick_utf16 *str);
int flick_posix_write_stdout_utf16(const struct flick_utf16 *str);
struct flick_array *flick_posix_args(void);
int32_t flick_posix_env(const struct flick_utf16 *name, struct flick_utf16 **out);
int32_t flick_posix_env_count(void);
void flick_posix_env_at(int32_t idx, struct flick_utf16 **key_out, struct flick_utf16 **val_out);
double flick_posix_current_time_millis(void);
int64_t flick_posix_current_time_nanos(void);
double flick_posix_random_next(void);
uint64_t flick_posix_random_swap_state(uint64_t next_state);
uint64_t flick_posix_monotonic_ns(void);
uint64_t flick_posix_peak_rss_kib(void);
void flick_posix_exit(int code);
typedef void (*flick_defect_hook_fn)(const struct flick_utf16 *msg);
void flick_posix_set_defect_hook(flick_defect_hook_fn hook);
void flick_defect_cstr(const char *msg);
void flick_defect_utf16(const struct flick_utf16 *msg);
void flick_defect_todo(const struct flick_utf16 *msg);
void flick_debug_echo_val(const struct flick_utf16 *place, const void *val_ptr);
void flick_debug_assert_fail(const struct flick_utf16 *msg, const void *val_ptr);
void flick_posix_mark_bg_defect(void);
int32_t flick_posix_bg_defect(void);

typedef struct flick_vclock_hooks {
    int32_t (*get_millis)(double *out);
    int32_t (*get_nanos)(int64_t *out);
    int32_t (*get_mono)(uint64_t *out);
    int32_t (*sleep_ms)(double ms, int32_t *intr_out);
    void *(*capture_cur)(void);
    void *(*swap_cur)(void *next);
    void (*running_delta)(void *vc, int64_t delta);
    void (*wake_all)(void *vc);
    void (*release_ref)(void *vc);
} flick_vclock_hooks_t;

void flick_posix_register_vclock_hooks(const flick_vclock_hooks_t *hooks);
const flick_vclock_hooks_t *flick_posix_vclock_hooks(void);

typedef int32_t (*flick_rng_override_fn)(double *out_val);
void flick_posix_register_rng_hook(flick_rng_override_fn fn);
uint64_t flick_random_with_seed(double seed, uint64_t (*tramp)(void *), void *task_cl);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_POSIX_H */
