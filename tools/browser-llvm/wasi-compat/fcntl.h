// WASI Preview 1 <fcntl.h> lock constant shims for LLVM Support/Unix/Path.inc (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_FCNTL_H
#define FLICK_WASI_COMPAT_FCNTL_H

#include_next <fcntl.h>

#ifndef F_RDLCK
#define F_RDLCK 0
#endif
#ifndef F_WRLCK
#define F_WRLCK 1
#endif
#ifndef F_UNLCK
#define F_UNLCK 2
#endif
#ifndef F_GETLK
#define F_GETLK 5
#endif
#ifndef F_SETLK
#define F_SETLK 6
#endif
#ifndef F_SETLKW
#define F_SETLKW 7
#endif

#endif
