// WASI Preview 1 <sys/ioctl.h> compatibility shim for LLVM Process.inc (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_IOCTL_H
#define FLICK_WASI_COMPAT_SYS_IOCTL_H

#include_next <sys/ioctl.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef TIOCGWINSZ
#define TIOCGWINSZ 0x5413
#endif

struct winsize {
  unsigned short ws_row;
  unsigned short ws_col;
  unsigned short ws_xpixel;
  unsigned short ws_ypixel;
};

#ifdef __cplusplus
}
#endif

#endif
