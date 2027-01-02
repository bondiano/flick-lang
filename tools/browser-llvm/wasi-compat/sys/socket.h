// WASI Preview 1 <sys/socket.h> stub extensions for LLVM raw_socket_stream (#2536).
// Browser builds expose zero network/socket capabilities; all calls fail with ENOSYS.
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_SOCKET_H
#define FLICK_WASI_COMPAT_SYS_SOCKET_H

#include_next <sys/socket.h>
#include <errno.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef AF_UNIX
#define AF_UNIX 1
#endif

static inline int socket(int domain, int type, int protocol) {
  (void)domain;
  (void)type;
  (void)protocol;
  errno = ENOSYS;
  return -1;
}

static inline int connect(int sockfd, const struct sockaddr *addr, socklen_t addrlen) {
  (void)sockfd;
  (void)addr;
  (void)addrlen;
  errno = ENOSYS;
  return -1;
}

static inline int bind(int sockfd, const struct sockaddr *addr, socklen_t addrlen) {
  (void)sockfd;
  (void)addr;
  (void)addrlen;
  errno = ENOSYS;
  return -1;
}

static inline int listen(int sockfd, int backlog) {
  (void)sockfd;
  (void)backlog;
  errno = ENOSYS;
  return -1;
}

#ifdef __cplusplus
}
#endif

#endif
