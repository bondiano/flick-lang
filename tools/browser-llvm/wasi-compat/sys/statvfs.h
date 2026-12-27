// WASI Preview 1 <sys/statvfs.h> compat shim for LLVM Support/Unix/Path.inc (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_STATVFS_H
#define FLICK_WASI_COMPAT_SYS_STATVFS_H

#include_next <sys/statvfs.h>

#ifndef MNT_LOCAL
#define MNT_LOCAL 0x1000
#endif

// wasilibc follows POSIX `struct statvfs::f_flag`; LLVM Path.inc falls back to
// BSD `f_flags` for unrecognized Unix targets.
#ifndef f_flags
#define f_flags f_flag
#endif

#endif
