// WASI Preview 1 <machine/endian.h> compatibility shim for LLVM ADT/bit.h (#2536).
#ifndef FLICK_WASI_COMPAT_MACHINE_ENDIAN_H
#define FLICK_WASI_COMPAT_MACHINE_ENDIAN_H

#include <endian.h>

#ifndef LITTLE_ENDIAN
#define LITTLE_ENDIAN 1234
#endif
#ifndef BIG_ENDIAN
#define BIG_ENDIAN 4321
#endif
#ifndef BYTE_ORDER
#define BYTE_ORDER LITTLE_ENDIAN
#endif

#endif
