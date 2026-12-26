/*
 * POSIX host bindings for Flick native executables.
 * Kept strictly out of the portable C99 core and freestanding builds.
 */
#define _POSIX_C_SOURCE 200809L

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
