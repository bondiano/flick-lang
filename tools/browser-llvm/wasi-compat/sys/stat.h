// WASI Preview 1 <sys/stat.h> compat shim for LLVM Support/Unix/Path.inc (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_STAT_H
#define FLICK_WASI_COMPAT_SYS_STAT_H

#include_next <sys/stat.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline mode_t umask(mode_t mask) {
  (void)mask;
  return 022;
}

#ifdef __cplusplus
}
#endif

#endif
