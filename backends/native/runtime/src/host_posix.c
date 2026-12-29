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

#define FLICK_STDOUT_BUF_CAP 65536u

static uint8_t g_stdout_buf[FLICK_STDOUT_BUF_CAP];
static size_t g_stdout_pos = 0u;
static int g_stdout_atexit_registered = 0;
static int g_argc = 0;
static char **g_argv = NULL;
static uint64_t g_rng_state = 0u;

void flick_posix_flush_stdout(void) {
    if (g_stdout_pos > 0u) {
        (void)fwrite(g_stdout_buf, 1u, g_stdout_pos, stdout);
        g_stdout_pos = 0u;
    }
    (void)fflush(stdout);
}

static void ensure_stdout_atexit(void) {
    if (!g_stdout_atexit_registered) {
        g_stdout_atexit_registered = 1;
        (void)atexit(flick_posix_flush_stdout);
    }
}

void flick_posix_set_argc_argv(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
    ensure_stdout_atexit();
}

int flick_posix_argc(void) {
    return g_argc;
}

char **flick_posix_argv(void) {
    return g_argv;
}

static int stdout_buf_write(const uint8_t *bytes, size_t len) {
    ensure_stdout_atexit();
    if (len == 0u) {
        return 0;
    }
    if (g_stdout_pos + len <= FLICK_STDOUT_BUF_CAP) {
        memcpy(g_stdout_buf + g_stdout_pos, bytes, len);
        g_stdout_pos += len;
        return 0;
    }
    if (g_stdout_pos > 0u) {
        if (fwrite(g_stdout_buf, 1u, g_stdout_pos, stdout) != g_stdout_pos) {
            g_stdout_pos = 0u;
            return -1;
        }
        g_stdout_pos = 0u;
    }
    if (len >= FLICK_STDOUT_BUF_CAP) {
        return fwrite(bytes, 1u, len, stdout) == len ? 0 : -1;
    }
    memcpy(g_stdout_buf, bytes, len);
    g_stdout_pos = len;
    return 0;
}

int flick_posix_write_stdout(const uint8_t *bytes, size_t len) {
    if (len == 0u) {
        return 0;
    }
    if (bytes == NULL) {
        return -1;
    }
    if (stdout_buf_write(bytes, len) != 0) {
        return -1;
    }
    flick_posix_flush_stdout();
    return 0;
}

static size_t encode_utf16_to_utf8_buf(
    const struct flick_utf16 *str,
    uint8_t *dst,
    size_t dst_cap,
    bool append_nl,
    int (*flush_fn)(const uint8_t *, size_t)
) {
    size_t pos = 0u;
    uint32_t len = str != NULL ? str->len : 0u;
    const uint16_t *units = str != NULL ? str->units : NULL;
    for (uint32_t i = 0u; i < len; ++i) {
        if (pos + 4u >= dst_cap) {
            if (flush_fn(dst, pos) != 0) {
                return (size_t)-1;
            }
            pos = 0u;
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
            dst[pos++] = (uint8_t)cp;
        } else if (cp < 0x800u) {
            dst[pos++] = (uint8_t)(0xC0u | (cp >> 6u));
            dst[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else if (cp < 0x10000u) {
            dst[pos++] = (uint8_t)(0xE0u | (cp >> 12u));
            dst[pos++] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
            dst[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        } else {
            dst[pos++] = (uint8_t)(0xF0u | (cp >> 18u));
            dst[pos++] = (uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu));
            dst[pos++] = (uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu));
            dst[pos++] = (uint8_t)(0x80u | (cp & 0x3Fu));
        }
    }
    if (append_nl) {
        if (pos + 1u > dst_cap) {
            if (flush_fn(dst, pos) != 0) {
                return (size_t)-1;
            }
            pos = 0u;
        }
        dst[pos++] = (uint8_t)'\n';
    }
    if (pos > 0u && flush_fn(dst, pos) != 0) {
        return (size_t)-1;
    }
    return 0u;
}

static int stderr_raw_write(const uint8_t *bytes, size_t len) {
    return fwrite(bytes, 1u, len, stderr) == len ? 0 : -1;
}

int flick_posix_println_utf16(const struct flick_utf16 *str) {
    uint8_t chunk[1024];
    size_t rc = encode_utf16_to_utf8_buf(str, chunk, sizeof(chunk), true, stdout_buf_write);
    return rc == 0u ? 0 : -1;
}

int flick_posix_write_stdout_utf16(const struct flick_utf16 *str) {
    uint8_t chunk[1024];
    size_t rc = encode_utf16_to_utf8_buf(str, chunk, sizeof(chunk), false, stdout_buf_write);
    return rc == 0u ? 0 : -1;
}

int flick_posix_eprintln_utf16(const struct flick_utf16 *str) {
    flick_posix_flush_stdout();
    uint8_t chunk[1024];
    size_t rc = encode_utf16_to_utf8_buf(str, chunk, sizeof(chunk), true, stderr_raw_write);
    (void)fflush(stderr);
    return rc == 0u ? 0 : -1;
}

int flick_posix_write_stderr(const uint8_t *bytes, size_t len) {
    if (len == 0u) {
        return 0;
    }
    if (bytes == NULL) {
        return -1;
    }
    flick_posix_flush_stdout();
    size_t written = fwrite(bytes, 1u, len, stderr);
    if (written != len) {
        return -1;
    }
    return fflush(stderr) == 0 ? 0 : -1;
}

static flick_utf16_t *utf16_from_cstr(const char *s) {
    if (s == NULL) {
        return flick_utf16_from_units(NULL, 0u);
    }
    size_t n = strlen(s);
    uint16_t stack[256];
    uint16_t *units = stack;
    if (n > 256u) {
        units = (uint16_t *)malloc(n * sizeof(uint16_t));
        if (units == NULL) {
            return flick_utf16_from_units(NULL, 0u);
        }
    }
    uint32_t out_len = 0u;
    for (size_t i = 0u; i < n;) {
        uint8_t b = (uint8_t)s[i];
        uint32_t cp = 0xFFFDu;
        if (b < 0x80u) {
            cp = b;
            i += 1u;
        } else if ((b & 0xE0u) == 0xC0u && i + 1u < n) {
            cp = ((uint32_t)(b & 0x1Fu) << 6u) | (uint32_t)((uint8_t)s[i + 1u] & 0x3Fu);
            i += 2u;
        } else if ((b & 0xF0u) == 0xE0u && i + 2u < n) {
            cp = ((uint32_t)(b & 0x0Fu) << 12u)
                | ((uint32_t)((uint8_t)s[i + 1u] & 0x3Fu) << 6u)
                | (uint32_t)((uint8_t)s[i + 2u] & 0x3Fu);
            i += 3u;
        } else if ((b & 0xF8u) == 0xF0u && i + 3u < n) {
            cp = ((uint32_t)(b & 0x07u) << 18u)
                | ((uint32_t)((uint8_t)s[i + 1u] & 0x3Fu) << 12u)
                | ((uint32_t)((uint8_t)s[i + 2u] & 0x3Fu) << 6u)
                | (uint32_t)((uint8_t)s[i + 3u] & 0x3Fu);
            i += 4u;
        } else {
            i += 1u;
        }
        if (cp < 0x10000u) {
            units[out_len++] = (uint16_t)cp;
        } else {
            cp -= 0x10000u;
            units[out_len++] = (uint16_t)(0xD800u + (cp >> 10u));
            units[out_len++] = (uint16_t)(0xDC00u + (cp & 0x3FFu));
        }
    }
    flick_utf16_t *res = flick_utf16_from_units(units, out_len);
    if (units != stack) {
        free(units);
    }
    return res;
}

int32_t flick_posix_arg_count(void) {
    return g_argc > 1 ? (int32_t)(g_argc - 1) : 0;
}

struct flick_utf16 *flick_posix_arg_at(int32_t index) {
    if (index < 0 || index + 1 >= g_argc || g_argv == NULL) {
        return flick_utf16_from_units(NULL, 0u);
    }
    return utf16_from_cstr(g_argv[index + 1]);
}

int32_t flick_posix_env(const struct flick_utf16 *name, struct flick_utf16 **out) {
    if (name == NULL || name->len == 0u || name->len >= 511u) {
        return 0;
    }
    char key[512];
    for (uint32_t i = 0u; i < name->len; ++i) {
        uint16_t u = name->units[i];
        if (u == 0u || u > 0x7Fu) {
            return 0;
        }
        key[i] = (char)u;
    }
    key[name->len] = '\0';
    const char *val = getenv(key);
    if (val == NULL) {
        return 0;
    }
    if (out != NULL) {
        *out = utf16_from_cstr(val);
    }
    return 1;
}

double flick_posix_current_time_millis(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return 0.0;
    }
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

double flick_posix_random_next(void) {
    if (g_rng_state == 0u) {
        struct timespec ts;
        uint64_t seed = UINT64_C(0x9E3779B97F4A7C15);
        if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
            seed ^= ((uint64_t)ts.tv_sec << 32u) ^ (uint64_t)ts.tv_nsec;
        }
#if defined(__linux__)
        seed ^= (uint64_t)getpid() * UINT64_C(0xBF58476D1CE4E5B9);
#endif
        g_rng_state = seed != 0u ? seed : UINT64_C(0x2545F4914F6CDD1D);
    }
    uint64_t x = g_rng_state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    g_rng_state = x;
    uint64_t r = x * UINT64_C(0x2545F4914F6CDD1D);
    return (double)(r >> 11u) * (1.0 / 9007199254740992.0);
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
    flick_posix_flush_stdout();
    exit(code);
}
