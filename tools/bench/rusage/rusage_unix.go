//go:build unix

package main

import (
	"os"
	"runtime"
	"syscall"
)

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
