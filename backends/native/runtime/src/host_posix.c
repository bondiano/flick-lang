/*
 * POSIX host bindings for Flick native executables.
 * Kept strictly out of the portable C99 core and freestanding builds.
 */
#define _POSIX_C_SOURCE 200809L

#include "flick_native.h"
#include "flick_native_posix.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__linux__)
#include <sys/resource.h>
#include <unistd.h>
#endif

int flick_posix_write_stdout(const uint8_t *bytes, size_t len) {
    if (len == 0u) {
        return 0;
    }
    if (bytes == NULL) {
        return -1;
    }
    size_t written = fwrite(bytes, 1u, len, stdout);
    if (written != len) {
        return -1;
    }
    return fflush(stdout) == 0 ? 0 : -1;
}

static int flush_utf8_chunk(const uint8_t *buf, size_t *pos) {
    if (*pos == 0u) {
        return 0;
    }
    size_t written = fwrite(buf, 1u, *pos, stdout);
    size_t expected = *pos;
    *pos = 0u;
    return written == expected ? 0 : -1;
}

int flick_posix_println_utf16(const struct flick_utf16 *str) {
    uint8_t buf[1024];
    size_t pos = 0u;
    uint32_t len = str != NULL ? str->len : 0u;
    const uint16_t *units = str != NULL ? str->units : NULL;
    for (uint32_t i = 0u; i < len; ++i) {
        if (pos + 4u >= sizeof(buf)) {
            if (flush_utf8_chunk(buf, &pos) != 0) {
                return -1;
            }
        }
        uint32_t cp = (uint32_t)units[i];
        if (cp >= 0xD800u && cp <= 0xDBFFu && (i + 1u) < len) {
            uint32_t lo = (uint32_t)units[i + 1u];
            if (lo >= 0xDC00u && lo <= 0xDFFFu) {
                cp = 0x10000u + (((cp - 0xD800u) << 10u) | (lo - 0xDC00u));
                i += 1u;
            } else {
                cp = 0xFFFDu;
            }
        } else if (cp >= 0xD800u && cp <= 0xDFFFu) {
            cp = 0xFFFDu;
        }
        if (cp < 0x80u) {
            buf[pos++] = (uint8_t)cp;
        } else if (cp < 0x800u) {
            buf[pos++] = (uint8_t)(0xC0u | (cp >> 6u));
            buf[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else if (cp < 0x10000u) {
            buf[pos++] = (uint8_t)(0xE0u | (cp >> 12u));
            buf[pos++] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
            buf[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else {
            buf[pos++] = (uint8_t)(0xF0u | (cp >> 18u));
            buf[pos++] = (uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu));
            buf[pos++] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
            buf[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        }
    }
    if (pos + 1u > sizeof(buf)) {
        if (flush_utf8_chunk(buf, &pos) != 0) {
            return -1;
        }
    }
    buf[pos++] = (uint8_t)'\n';
    if (flush_utf8_chunk(buf, &pos) != 0) {
        return -1;
    }
    return fflush(stdout) == 0 ? 0 : -1;
}

int flick_posix_write_stderr(const uint8_t *bytes, size_t len) {
    if (len == 0u) {
        return 0;
    }
    if (bytes == NULL) {
        return -1;
    }
    size_t written = fwrite(bytes, 1u, len, stderr);
    if (written != len) {
        return -1;
    }
    return fflush(stderr) == 0 ? 0 : -1;
}

uint64_t flick_posix_monotonic_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0u;
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

uint64_t flick_posix_peak_rss_kib(void) {
#if defined(__linux__)
    FILE *f = fopen("/proc/self/status", "r");
    if (f != NULL) {
        char line[256];
        unsigned long value = 0ul;
        while (fgets(line, sizeof(line), f) != NULL) {
            if (strncmp(line, "VmHWM:", 6u) == 0) {
                if (sscanf(line + 6, "%lu", &value) == 1) {
                    fclose(f);
                    return (uint64_t)value;
                }
            }
        }
        fclose(f);
    }
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        return (uint64_t)ru.ru_maxrss;
    }
#endif
    return 0u;
}

void flick_posix_exit(int code) {
    exit(code);
}
