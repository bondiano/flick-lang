// WASI Preview 1 <setjmp.h> compatibility shim without Wasm EH dependency (#2536).
// Browser builds isolate each job in a fresh WebAssembly.Instance and keep
// CrashRecoveryContext disabled, so longjmp is never triggered during normal
// compilation or malformed-IR error reporting.
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SETJMP_H
#define FLICK_WASI_COMPAT_SETJMP_H

#include <stdlib.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef int jmp_buf[1];

static inline int setjmp(jmp_buf env) {
  (void)env;
  return 0;
}

__attribute__((noreturn)) static inline void longjmp(jmp_buf env, int val) {
  (void)env;
  _Exit(val ? val : 1);
}

#ifdef __cplusplus
}
#endif

#endif
