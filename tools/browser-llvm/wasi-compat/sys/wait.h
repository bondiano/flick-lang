// WASI Preview 1 <sys/wait.h> POSIX stub header for LLVM Support (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_WAIT_H
#define FLICK_WASI_COMPAT_SYS_WAIT_H

#include <errno.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/types.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef WNOHANG
#define WNOHANG 1
#endif
#ifndef WIFEXITED
#define WIFEXITED(s) (((s) & 0x7f) == 0)
#endif
#ifndef WEXITSTATUS
#define WEXITSTATUS(s) (((s) & 0xff00) >> 8)
#endif
#ifndef WIFSIGNALED
#define WIFSIGNALED(s) (((s) & 0x7f) != 0 && ((s) & 0x7f) != 0x7f)
#endif
#ifndef WTERMSIG
#define WTERMSIG(s) ((s) & 0x7f)
#endif

static inline pid_t waitpid(pid_t pid, int *status, int options) {
  (void)pid;
  (void)status;
  (void)options;
  errno = ENOSYS;
  return -1;
}

static inline pid_t wait(int *status) {
  return waitpid(-1, status, 0);
}

static inline pid_t wait4(pid_t pid, int *status, int options, struct rusage *rusage) {
  (void)rusage;
  return waitpid(pid, status, options);
}

#ifdef __cplusplus
}
#endif

#endif
