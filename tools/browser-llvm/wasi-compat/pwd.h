// WASI Preview 1 <pwd.h> stub header for LLVM Support/Unix/Path.inc (#2536).
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_PWD_H
#define FLICK_WASI_COMPAT_PWD_H

#include <stddef.h>
#include <sys/types.h>

#ifdef __cplusplus
extern "C" {
#endif

struct passwd {
  char *pw_name;
  char *pw_passwd;
  uid_t pw_uid;
  gid_t pw_gid;
  char *pw_gecos;
  char *pw_dir;
  char *pw_shell;
};

static inline struct passwd *getpwuid(uid_t uid) {
  (void)uid;
  return NULL;
}

static inline int getpwuid_r(uid_t uid, struct passwd *pwd, char *buf, size_t buflen, struct passwd **result) {
  (void)uid;
  (void)pwd;
  (void)buf;
  (void)buflen;
  if (result) *result = NULL;
  return 0;
}

static inline int getpwnam_r(const char *name, struct passwd *pwd, char *buf, size_t buflen, struct passwd **result) {
  (void)name;
  (void)pwd;
  (void)buf;
  (void)buflen;
  if (result) *result = NULL;
  return 0;
}

#ifdef __cplusplus
}
#endif

#endif
