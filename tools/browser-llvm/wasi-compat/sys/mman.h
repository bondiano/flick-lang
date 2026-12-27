// WASI Preview 1 <sys/mman.h> shim supporting anonymous allocations and
// read-only private file mappings for LLVM Support/FileOutputBuffer (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SYS_MMAN_H
#define FLICK_WASI_COMPAT_SYS_MMAN_H

#ifdef _WASI_EMULATED_MMAN
#include_next <sys/mman.h>
#ifndef PROT_EXEC
#define PROT_EXEC 4
#endif
static inline int mprotect(void *addr, size_t len, int prot) {
  (void)addr;
  (void)len;
  (void)prot;
  return 0;
}
#else
#include <errno.h>
#include <stddef.h>
#include <stdlib.h>
#include <sys/types.h>
#include <unistd.h>

#ifdef __cplusplus
extern "C" {
#endif

#define PROT_NONE  0
#define PROT_READ  1
#define PROT_WRITE 2
#define PROT_EXEC  4

#define MAP_SHARED    0x01
#define MAP_PRIVATE   0x02
#define MAP_FIXED     0x10
#define MAP_ANON      0x20
#define MAP_ANONYMOUS 0x20
#define MAP_FAILED    ((void *)-1)

#ifndef MADV_NORMAL
#define MADV_NORMAL   0
#endif
#ifndef MADV_DONTNEED
#define MADV_DONTNEED 4
#endif

static inline void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
  (void)addr;
  (void)prot;
  if (len == 0) {
    errno = EINVAL;
    return MAP_FAILED;
  }
  if ((flags & MAP_SHARED) != 0) {
    // Reject MAP_SHARED so LLVM FileOutputBuffer falls back cleanly to InMemoryBuffer.
    errno = ENOSYS;
    return MAP_FAILED;
  }
  if ((flags & MAP_ANONYMOUS) != 0 || fd < 0) {
    void *mem = calloc(1, len);
    if (!mem) {
      errno = ENOMEM;
      return MAP_FAILED;
    }
    return mem;
  }
  unsigned char *buf = (unsigned char *)malloc(len);
  if (!buf) {
    errno = ENOMEM;
    return MAP_FAILED;
  }
  size_t done = 0;
  while (done < len) {
    ssize_t n = pread(fd, buf + done, len - done, off + (off_t)done);
    if (n < 0) {
      int saved = errno;
      free(buf);
      errno = saved;
      return MAP_FAILED;
    }
    if (n == 0) {
      for (size_t i = done; i < len; ++i) buf[i] = 0;
      break;
    }
    done += (size_t)n;
  }
  return buf;
}

static inline int munmap(void *addr, size_t len) {
  (void)len;
  if (addr && addr != MAP_FAILED) free(addr);
  return 0;
}

static inline int mprotect(void *addr, size_t len, int prot) {
  (void)addr;
  (void)len;
  (void)prot;
  return 0;
}

static inline int madvise(void *addr, size_t len, int advice) {
  (void)addr;
  (void)len;
  (void)advice;
  return 0;
}

#ifdef __cplusplus
}
#endif
#endif

#endif
