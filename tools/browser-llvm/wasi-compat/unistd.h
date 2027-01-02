// WASI Preview 1 <unistd.h> POSIX stub extensions for LLVM Support (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_UNISTD_H
#define FLICK_WASI_COMPAT_UNISTD_H

#include_next <unistd.h>
#include <errno.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline unsigned int alarm(unsigned int seconds) {
  (void)seconds;
  return 0u;
}

static inline pid_t getsid(pid_t pid) {
  (void)pid;
  return 1;
}

static inline pid_t setsid(void) { return 1; }

static inline pid_t getppid(void) { return 0; }
static inline uid_t getuid(void) { return 0; }
static inline uid_t geteuid(void) { return 0; }
static inline gid_t getgid(void) { return 0; }
static inline gid_t getegid(void) { return 0; }

static inline int pipe(int fds[2]) {
  (void)fds;
  errno = ENOSYS;
  return -1;
}

static inline pid_t fork(void) {
  errno = ENOSYS;
  return -1;
}

static inline int execve(const char *path, char *const argv[], char *const envp[]) {
  (void)path;
  (void)argv;
  (void)envp;
  errno = ENOSYS;
  return -1;
}

static inline int execv(const char *path, char *const argv[]) {
  (void)path;
  (void)argv;
  errno = ENOSYS;
  return -1;
}

static inline int dup(int oldfd) {
  (void)oldfd;
  errno = ENOSYS;
  return -1;
}

static inline int dup2(int oldfd, int newfd) {
  (void)oldfd;
  (void)newfd;
  errno = ENOSYS;
  return -1;
}

static inline int chown(const char *path, uid_t owner, gid_t group) {
  (void)path;
  (void)owner;
  (void)group;
  return 0;
}

static inline int fchown(int fd, uid_t owner, gid_t group) {
  (void)fd;
  (void)owner;
  (void)group;
  return 0;
}

#ifdef __cplusplus
}
#endif

#endif
