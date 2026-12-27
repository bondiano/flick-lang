// WASI Preview 1 <sys/un.h> stub header for LLVM raw_socket_stream (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_UN_H
#define FLICK_WASI_COMPAT_SYS_UN_H

#include <sys/socket.h>

struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

#endif
