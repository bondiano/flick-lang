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

int flick_posix_write_stdout(const uint8_t *bytes, size_t len);
int flick_posix_write_stderr(const uint8_t *bytes, size_t len);
int flick_posix_println_utf16(const struct flick_utf16 *str);
uint64_t flick_posix_monotonic_ns(void);
uint64_t flick_posix_peak_rss_kib(void);
void flick_posix_exit(int code);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_POSIX_H */
