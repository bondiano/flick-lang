/*
 * POSIX host bindings for Flick native executables.
 * Kept strictly out of the portable C99 core and freestanding builds.
 */
#define _POSIX_C_SOURCE 200809L

#include "flick_native.h"
#include "flick_native_ext.h"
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
static const flick_vclock_hooks_t *g_vclock_hooks = NULL;
static flick_rng_override_fn g_rng_hook = NULL;

void flick_posix_register_vclock_hooks(const flick_vclock_hooks_t *hooks) {
    g_vclock_hooks = hooks;
}

const flick_vclock_hooks_t *flick_posix_vclock_hooks(void) {
    return g_vclock_hooks;
}

void flick_posix_register_rng_hook(flick_rng_override_fn fn) {
    g_rng_hook = fn;
}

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

static flick_utf16_t *utf16_from_bytes(const char *s, size_t n) {
    if (s == NULL || n == 0u) {
        return flick_utf16_from_units(NULL, 0u);
    }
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

static flick_utf16_t *utf16_from_cstr(const char *s) {
    return s == NULL ? flick_utf16_from_units(NULL, 0u) : utf16_from_bytes(s, strlen(s));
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
    if (g_vclock_hooks != NULL && g_vclock_hooks->get_millis != NULL) {
        double ms = 0.0;
        if (g_vclock_hooks->get_millis(&ms) != 0) return ms;
    }
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return 0.0;
    }
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

double flick_posix_random_next(void) {
    if (g_rng_hook != NULL) {
        double v = 0.0;
        if (g_rng_hook(&v) != 0) return v;
    }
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

uint64_t flick_posix_random_swap_state(uint64_t next_state) {
    uint64_t prev = g_rng_state;
    g_rng_state = next_state;
    return prev;
}

uint64_t flick_posix_monotonic_ns(void) {
    if (g_vclock_hooks != NULL && g_vclock_hooks->get_mono != NULL) {
        uint64_t ns = 0u;
        if (g_vclock_hooks->get_mono(&ns) != 0) return ns;
    }
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0u;
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

int64_t flick_posix_current_time_nanos(void) {
    if (g_vclock_hooks != NULL && g_vclock_hooks->get_nanos != NULL) {
        int64_t ns = 0;
        if (g_vclock_hooks->get_nanos(&ns) != 0) return ns;
    }
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return 0;
    }
    return (int64_t)ts.tv_sec * INT64_C(1000000000) + (int64_t)ts.tv_nsec;
}

extern char **environ;

int32_t flick_posix_env_count(void) {
    if (environ == NULL) {
        return 0;
    }
    int32_t n = 0;
    while (environ[n] != NULL) {
        n += 1;
    }
    return n;
}

void flick_posix_env_at(int32_t idx, struct flick_utf16 **key_out, struct flick_utf16 **val_out) {
    const char *entry = (environ != NULL && idx >= 0) ? environ[idx] : NULL;
    if (entry == NULL) {
        *key_out = flick_utf16_from_ascii("", 0u);
        *val_out = flick_utf16_from_ascii("", 0u);
        return;
    }
    const char *eq = strchr(entry, '=');
    if (eq == NULL) {
        *key_out = utf16_from_cstr(entry);
        *val_out = flick_utf16_from_ascii("", 0u);
    } else {
        *key_out = utf16_from_bytes(entry, (size_t)(eq - entry));
        *val_out = utf16_from_cstr(eq + 1);
    }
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

static flick_defect_hook_fn g_defect_hook = NULL;
static volatile int32_t g_bg_defect = 0;

void flick_posix_set_defect_hook(flick_defect_hook_fn hook) {
    g_defect_hook = hook;
}

void flick_posix_mark_bg_defect(void) {
    __atomic_store_n(&g_bg_defect, 1, __ATOMIC_RELEASE);
}

int32_t flick_posix_bg_defect(void) {
    return __atomic_load_n(&g_bg_defect, __ATOMIC_ACQUIRE);
}

static flick_utf16_t *cat_u16_take(flick_utf16_t *a, flick_utf16_t *b) {
    flick_utf16_t *out = flick_utf16_concat(a, b);
    if (a != NULL) flick_rc_release(&a->header);
    if (b != NULL) flick_rc_release(&b->header);
    return out;
}

static flick_utf16_t *debug_val_to_u16(const flick_header_t *h, int quote_str) {
    if (h == NULL) return flick_utf16_from_ascii("()", 2u);
    if (h->tag == FLICK_TAG_UTF16) {
        flick_utf16_t *s = (flick_utf16_t *)flick_rc_retain((flick_header_t *)h);
        if (!quote_str) return s;
        flick_utf16_t *q1 = flick_utf16_from_ascii("\"", 1u);
        flick_utf16_t *q2 = flick_utf16_from_ascii("\"", 1u);
        return cat_u16_take(cat_u16_take(q1, s), q2);
    }
    if (h->tag == FLICK_TAG_BOX) {
        const uint8_t *p = (const uint8_t *)h;
        if (h->size == (uint32_t)(sizeof(flick_header_t) + 5u)) {
            uint8_t bv = p[sizeof(flick_header_t) + 4u];
            return bv ? flick_utf16_from_ascii("true", 4u) : flick_utf16_from_ascii("false", 5u);
        }
        if (h->size <= (uint32_t)(sizeof(flick_header_t) + 8u)) {
            int32_t iv = 0;
            memcpy(&iv, p + sizeof(flick_header_t) + 4u, sizeof(iv));
            return flick_utf16_from_i64((int64_t)iv);
        }
        double dv = 0.0;
        memcpy(&dv, p + sizeof(flick_header_t) + 8u, sizeof(dv));
        return flick_utf16_from_f64(dv);
    }
    if (h->tag == FLICK_TAG_LIST) {
        const flick_array_t *a = (const flick_array_t *)h;
        flick_utf16_t *acc = flick_utf16_from_ascii("[", 1u);
        for (uint32_t i = 0u; i < a->len; ++i) {
            if (i > 0u) acc = cat_u16_take(acc, flick_utf16_from_ascii(",", 1u));
            flick_utf16_t *el = NULL;
            if (a->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
                el = debug_val_to_u16(((const flick_header_t *const *)a->data)[i], 1);
            } else if (a->elem_size == 4u) {
                el = flick_utf16_from_i64((int64_t)((const int32_t *)a->data)[i]);
            } else if (a->elem_size == 8u) {
                el = flick_utf16_from_f64(((const double *)a->data)[i]);
            } else {
                el = flick_utf16_from_i64((int64_t)((const uint8_t *)a->data)[i]);
            }
            acc = cat_u16_take(acc, el);
        }
        return cat_u16_take(acc, flick_utf16_from_ascii("]", 1u));
    }
    return flick_utf16_from_ascii("<value>", 7u);
}

void flick_debug_echo_val(const struct flick_utf16 *place, const void *val_ptr) {
    flick_posix_flush_stdout();
    flick_utf16_t *v = debug_val_to_u16((const flick_header_t *)val_ptr, 1);
    uint8_t chunk[512];
    (void)encode_utf16_to_utf8_buf(place, chunk, sizeof(chunk), false, stderr_raw_write);
    (void)fputc(' ', stderr);
    (void)encode_utf16_to_utf8_buf(v, chunk, sizeof(chunk), false, stderr_raw_write);
    (void)fputc('\n', stderr);
    (void)fflush(stderr);
    if (v != NULL) flick_rc_release(&v->header);
}

static int utf16_starts_ascii(const struct flick_utf16 *s, const char *prefix) {
    if (s == NULL || prefix == NULL) return 0;
    size_t n = strlen(prefix);
    if ((size_t)s->len < n) return 0;
    for (size_t i = 0u; i < n; ++i) {
        if (s->units[i] != (uint16_t)(unsigned char)prefix[i]) return 0;
    }
    return 1;
}

void flick_defect_utf16(const struct flick_utf16 *msg) {
    if (g_defect_hook != NULL) {
        g_defect_hook(msg);
    }
    flick_posix_flush_stdout();
    int is_range = utf16_starts_ascii(msg, "Int.unsafe_div:")
        || utf16_starts_ascii(msg, "Int.unsafe_rem:")
        || utf16_starts_ascii(msg, "Int32.unsafe_div:")
        || utf16_starts_ascii(msg, "Int32.unsafe_rem:");
    (void)fputs(is_range ? "RangeError: " : "Error: ", stderr);
    if (msg != NULL) {
        (void)flick_posix_eprintln_utf16(msg);
    } else {
        (void)fputs("defect\n", stderr);
        (void)fflush(stderr);
    }
    exit(1);
}

void flick_defect_todo(const struct flick_utf16 *msg) {
    if (g_defect_hook != NULL) {
        g_defect_hook(msg);
    }
    flick_posix_flush_stdout();
    (void)fputs("Error: ", stderr);
    if (msg != NULL) {
        (void)flick_posix_eprintln_utf16(msg);
    } else {
        (void)fputs("todo\n", stderr);
        (void)fflush(stderr);
    }
    exit(1);
}

void flick_debug_assert_fail(const struct flick_utf16 *msg, const void *val_ptr) {
    flick_utf16_t *v = debug_val_to_u16((const flick_header_t *)val_ptr, 1);
    flick_utf16_t *sep = flick_utf16_from_ascii(": ", 2u);
    flick_utf16_t *m = msg != NULL
        ? (flick_utf16_t *)flick_rc_retain((flick_header_t *)msg)
        : flick_utf16_from_ascii("assert", 6u);
    flick_utf16_t *full = cat_u16_take(cat_u16_take(m, sep), v);
    if (g_defect_hook != NULL) {
        g_defect_hook(full);
    }
    flick_posix_flush_stdout();
    (void)fputs("Error: ", stderr);
    (void)flick_posix_eprintln_utf16(full);
    if (full != NULL) flick_rc_release(&full->header);
    exit(1);
}

void flick_defect_cstr(const char *msg) {
    if (g_defect_hook != NULL && msg != NULL) {
        const char *clean = msg;
        if (strncmp(clean, "RangeError: ", 12u) == 0) clean += 12;
        const char *at = strstr(clean, "\n  at ");
        uint32_t clen = (at != NULL) ? (uint32_t)(at - clean) : (uint32_t)strlen(clean);
        flick_utf16_t *u = flick_utf16_from_ascii(clean, clen);
        g_defect_hook(u);
        if (u != NULL) {
            flick_rc_release(&u->header);
        }
    }
    flick_posix_flush_stdout();
    if (msg != NULL) {
        (void)fputs(msg, stderr);
        (void)fputc('\n', stderr);
    } else {
        (void)fputs("defect\n", stderr);
    }
    (void)fflush(stderr);
    exit(1);
}

void flick_posix_exit(int code) {
    flick_posix_flush_stdout();
    exit(code);
}
