//go:build linux

package flickrt

import (
	"runtime"
	"syscall"
	"time"
	"unsafe"
)

// Linux CLOCK_THREAD_CPUTIME_ID (3) gives nanosecond per-thread CPU time so
// linear-scaling tests measure execution work rather than OS scheduler steal
// time on contended hosts.
const clockThreadCPUTimeID = 3

func threadCPUTime() (time.Duration, bool) {
	var ts syscall.Timespec
	_, _, errno := syscall.Syscall(syscall.SYS_CLOCK_GETTIME, clockThreadCPUTimeID, uintptr(unsafe.Pointer(&ts)), 0)
	if errno != 0 {
		return 0, false
	}
	return time.Duration(ts.Nano()), true
}

func withThreadTimer(body func(measure func(func()) time.Duration)) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	body(func(fn func()) time.Duration {
		s, ok := threadCPUTime()
		if !ok {
			t0 := time.Now()
			fn()
			return time.Since(t0)
		}
		fn()
		e, ok := threadCPUTime()
		if !ok {
			return 0
		}
		return e - s
	})
}
