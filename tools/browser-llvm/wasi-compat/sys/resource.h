// WASI Preview 1 <sys/resource.h> POSIX rlimit/rusage shim for LLVM Support (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_RESOURCE_H
#define FLICK_WASI_COMPAT_SYS_RESOURCE_H

#include <stdint.h>
#include <sys/time.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef RUSAGE_SELF
#define RUSAGE_SELF 0
#endif
#ifndef RUSAGE_CHILDREN
#define RUSAGE_CHILDREN (-1)
#endif
#ifndef RLIM_INFINITY
#define RLIM_INFINITY (~(uint64_t)0)
#endif
#ifndef RLIMIT_CPU
#define RLIMIT_CPU 0
#endif
#ifndef RLIMIT_FSIZE
#define RLIMIT_FSIZE 1
#endif
#ifndef RLIMIT_DATA
#define RLIMIT_DATA 2
#endif
#ifndef RLIMIT_STACK
#define RLIMIT_STACK 3
#endif
#ifndef RLIMIT_CORE
#define RLIMIT_CORE 4
#endif
#ifndef RLIMIT_NOFILE
#define RLIMIT_NOFILE 7
#endif
#ifndef RLIMIT_AS
#define RLIMIT_AS 9
#endif

typedef uint64_t rlim_t;

struct rlimit {
  rlim_t rlim_cur;
  rlim_t rlim_max;
};

struct rusage {
  struct timeval ru_utime;
  struct timeval ru_stime;
  long ru_maxrss;
};

static inline int getrusage(int who, struct rusage *usage) {
  (void)who;
  if (usage) {
    usage->ru_utime.tv_sec = 0;
    usage->ru_utime.tv_usec = 0;
    usage->ru_stime.tv_sec = 0;
    usage->ru_stime.tv_usec = 0;
    usage->ru_maxrss = 0;
  }
  return 0;
}

static inline int getrlimit(int resource, struct rlimit *rlim) {
  (void)resource;
  if (rlim) {
    rlim->rlim_cur = 8u * 1024u * 1024u;
    rlim->rlim_max = 8u * 1024u * 1024u;
  }
  return 0;
}

static inline int setrlimit(int resource, const struct rlimit *rlim) {
  (void)resource;
  (void)rlim;
  return 0;
}

#ifdef __cplusplus
}
#endif

#endif
