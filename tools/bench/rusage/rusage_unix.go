//go:build unix

package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
)

// Tiny C99 fork+execvp+wait4 launcher so Linux child ru_maxrss is not floored
// by the Go measurement harness's own CLONE_VFORK resident memory (~4 MiB).
const rssShimSource = `#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t mono_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        return 125;
    }
    uint64_t t0 = mono_ns();
    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        return 126;
    }
    if (pid == 0) {
        close(3);
        execvp(argv[1], argv + 1);
        perror(argv[1]);
        _exit(127);
    }
    int status = 0;
    struct rusage ru;
    while (wait4(pid, &status, 0, &ru) < 0) {
        if (errno != EINTR) {
            perror("wait4");
            return 126;
        }
    }
    uint64_t t1 = mono_ns();
    uint64_t cpu_us =
        (uint64_t)ru.ru_utime.tv_sec * 1000000ULL + (uint64_t)ru.ru_utime.tv_usec +
        (uint64_t)ru.ru_stime.tv_sec * 1000000ULL + (uint64_t)ru.ru_stime.tv_usec;
    long maxrss = ru.ru_maxrss;
    char buf[128];
    int n = snprintf(buf, sizeof(buf), "%llu %llu %ld\n",
                     (unsigned long long)(t1 - t0),
                     (unsigned long long)cpu_us,
                     maxrss);
    if (n > 0) {
        ssize_t ignored = write(3, buf, (size_t)n);
        (void)ignored;
    }
    if (WIFEXITED(status)) {
        return WEXITSTATUS(status);
    }
    if (WIFSIGNALED(status)) {
        return 128 + WTERMSIG(status);
    }
    return 1;
}
`

var (
	shimOnce sync.Once
	shimPath string
	shimDir  string
)

func getRssShim() string {
	shimOnce.Do(func() {
		if runtime.GOOS != "linux" {
			return
		}
		var cc string
		for _, candidate := range []string{"clang", "cc", "gcc"} {
			if p, err := exec.LookPath(candidate); err == nil {
				cc = p
				break
			}
		}
		if cc == "" {
			return
		}
		dir, err := os.MkdirTemp("", "flick-rusage-shim-*")
		if err != nil {
			return
		}
		src := filepath.Join(dir, "shim.c")
		bin := filepath.Join(dir, "shim")
		if err := os.WriteFile(src, []byte(rssShimSource), 0o600); err != nil {
			_ = os.RemoveAll(dir)
			return
		}
		build := exec.Command(cc, "-O2", "-std=c99", src, "-o", bin)
		if err := build.Run(); err != nil {
			_ = os.RemoveAll(dir)
			return
		}
		shimDir = dir
		shimPath = bin
	})
	return shimPath
}

func cleanupRssShim() {
	if shimDir != "" {
		_ = os.RemoveAll(shimDir)
		shimDir = ""
		shimPath = ""
	}
}

// maxRssKiB extracts peak resident set size in KiB from an exited child's rusage.
func maxRssKiB(state *os.ProcessState) int64 {
	if state == nil {
		return 0
	}
	ru, ok := state.SysUsage().(*syscall.Rusage)
	if !ok || ru == nil {
		return 0
	}
	if runtime.GOOS == "darwin" {
		return int64(ru.Maxrss) / 1024
	}
	return int64(ru.Maxrss)
}

func runOncePlatform(bin string, args []string, env []string) ([]byte, float64, float64, int64, error) {
	if shim := getRssShim(); shim != "" {
		pr, pw, err := os.Pipe()
		if err == nil {
			defer pr.Close()
			shimArgs := make([]string, 0, 1+len(args))
			shimArgs = append(shimArgs, bin)
			shimArgs = append(shimArgs, args...)
			var stdout, stderr bytes.Buffer
			cmd := exec.Command(shim, shimArgs...)
			cmd.Env = env
			cmd.Stdout = &stdout
			cmd.Stderr = &stderr
			cmd.ExtraFiles = []*os.File{pw}
			runErr := cmd.Run()
			_ = pw.Close()
			var metaBuf bytes.Buffer
			_, _ = metaBuf.ReadFrom(pr)
			if runErr != nil {
				return nil, 0, 0, 0, fmt.Errorf("%s %s failed (%v):\n%s", bin, strings.Join(args, " "), runErr, stderr.String())
			}
			fields := strings.Fields(metaBuf.String())
			if len(fields) == 3 {
				wallNs, e1 := strconv.ParseUint(fields[0], 10, 64)
				cpuUs, e2 := strconv.ParseUint(fields[1], 10, 64)
				maxRss, e3 := strconv.ParseInt(fields[2], 10, 64)
				if e1 == nil && e2 == nil && e3 == nil {
					return stdout.Bytes(), float64(cpuUs) / 1000.0, float64(wallNs) / 1e6, maxRss, nil
				}
			}
		}
	}
	var stdout, stderr bytes.Buffer
	cmd := exec.Command(bin, args...)
	cmd.Env = env
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	started := time.Now()
	err := cmd.Run()
	wall := time.Since(started)
	if err != nil {
		return nil, 0, 0, 0, fmt.Errorf("%s %s failed (%v):\n%s", bin, strings.Join(args, " "), err, stderr.String())
	}
	cpu := cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime()
	rss := maxRssKiB(cmd.ProcessState)
	return stdout.Bytes(), float64(cpu.Nanoseconds()) / 1e6, float64(wall.Nanoseconds()) / 1e6, rss, nil
}
