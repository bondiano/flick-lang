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
double flick_posix_current_time_millis(void);
double flick_posix_random_next(void);
uint64_t flick_posix_monotonic_ns(void);
uint64_t flick_posix_peak_rss_kib(void);
void flick_posix_exit(int code);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_POSIX_H */
