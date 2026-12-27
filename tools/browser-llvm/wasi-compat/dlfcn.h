// WASI Preview 1 <dlfcn.h> compat shim for LLVM Support/Unix/Path.inc (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_DLFCN_H
#define FLICK_WASI_COMPAT_DLFCN_H

#include_next <dlfcn.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
  const char *dli_fname;
  void *dli_fbase;
  const char *dli_sname;
  void *dli_saddr;
} Dl_info;

static inline int dladdr(const void *addr, Dl_info *info) {
  (void)addr;
  if (info) {
    info->dli_fname = 0;
    info->dli_fbase = 0;
    info->dli_sname = 0;
    info->dli_saddr = 0;
  }
  return 0;
}

#ifdef __cplusplus
}
#endif

#endif
