// WASI Preview 1 <signal.h> compatibility shim for LLVM Support (#2536).
// WASI Preview 1 has no asynchronous POSIX signal delivery; signal registration
// hooks in LLVM Support / CrashRecoveryContext compile to clean no-ops.
#pragma GCC system_header
#ifndef FLICK_WASI_COMPAT_SIGNAL_H
#define FLICK_WASI_COMPAT_SIGNAL_H

#include_next <signal.h>
#include <__typedef_sigset_t.h>
#include <sys/types.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef SIGHUP
#define SIGHUP 1
#endif
#ifndef SIGQUIT
#define SIGQUIT 3
#endif
#ifndef SIGTRAP
#define SIGTRAP 5
#endif
#ifndef SIGBUS
#define SIGBUS 7
#endif
#ifndef SIGKILL
#define SIGKILL 9
#endif
#ifndef SIGPIPE
#define SIGPIPE 13
#endif
#ifndef SIG_UNBLOCK
#define SIG_UNBLOCK 1
#endif
#ifndef SIG_SETMASK
#define SIG_SETMASK 2
#endif
#ifndef SA_RESETHAND
#define SA_RESETHAND 0
#endif
#ifndef SA_ONSTACK
#define SA_ONSTACK 0
#endif
#ifndef SA_NODEFER
#define SA_NODEFER 0
#endif
#ifndef SA_SIGINFO
#define SA_SIGINFO 0
#endif

typedef struct siginfo {
  int si_signo;
  int si_errno;
  int si_code;
  pid_t si_pid;
} siginfo_t;

struct sigaction {
  union {
    void (*sa_handler)(int);
    void (*sa_sigaction)(int, siginfo_t *, void *);
  };
  sigset_t sa_mask;
  int sa_flags;
};

static inline int sigemptyset(sigset_t *set) {
  if (set) *set = 0;
  return 0;
}

static inline int sigfillset(sigset_t *set) {
  if (set) *set = (sigset_t)~0u;
  return 0;
}

static inline int sigaddset(sigset_t *set, int sig) {
  (void)sig;
  if (set) *set |= 1u;
  return 0;
}

static inline int sigprocmask(int how, const sigset_t *set, sigset_t *oldset) {
  (void)how;
  (void)set;
  if (oldset) *oldset = 0;
  return 0;
}

static inline int sigaction(int sig, const struct sigaction *act, struct sigaction *oldact) {
  (void)sig;
  (void)act;
  if (oldact) {
    oldact->sa_handler = SIG_DFL;
    oldact->sa_mask = 0;
    oldact->sa_flags = 0;
  }
  return 0;
}

static inline int kill(pid_t pid, int sig) {
  (void)pid;
  (void)sig;
  return 0;
}

#ifdef __cplusplus
}
#endif

#endif
