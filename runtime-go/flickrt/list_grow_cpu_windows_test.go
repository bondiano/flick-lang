//go:build windows

package flickrt

import (
	"math"
	"runtime"
	"syscall"
	"time"
	"unsafe"
)

var (
	listGrowKernel32             = syscall.NewLazyDLL("kernel32.dll")
	listGrowGetCurrentThread     = listGrowKernel32.NewProc("GetCurrentThread")
	listGrowQueryThreadCycleTime = listGrowKernel32.NewProc("QueryThreadCycleTime")
)

// threadCycleTime queries the calling OS thread's accumulated CPU clock cycles
// via kernel32!QueryThreadCycleTime. Unlike time.Now on Windows (which reads
// KUSER_SHARED_DATA.InterruptTime at coarse timer ticks and includes OS
// scheduler preemption), per-thread CPU cycles have sub-nanosecond granularity
// and measure only work executed by this thread.
func threadCycleTime(thread uintptr) (uint64, bool) {
	var cycles uint64
	r1, _, _ := listGrowQueryThreadCycleTime.Call(thread, uintptr(unsafe.Pointer(&cycles)))
	if r1 == 0 {
		return 0, false
	}
	return cycles, true
}

func withThreadTimer(body func(measure func(func()) time.Duration)) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()

	if listGrowGetCurrentThread.Find() == nil && listGrowQueryThreadCycleTime.Find() == nil {
		if thread, _, _ := listGrowGetCurrentThread.Call(); thread != 0 {
			if probe, ok := threadCycleTime(thread); ok && probe > 0 {
				body(func(fn func()) time.Duration {
					s, ok := threadCycleTime(thread)
					if !ok {
						return 0
					}
					fn()
					e, ok := threadCycleTime(thread)
					if !ok || e <= s {
						return 0
					}
					delta := e - s
					if delta > math.MaxInt64 {
						return 0
					}
					// Carry raw CPU cycles in time.Duration: minDurationPair
					// only uses the ratio best2/best1, so any proportional
					// monotonic per-thread work counter cancels its scale.
					return time.Duration(delta)
				})
				return
			}
		}
	}

	body(func(fn func()) time.Duration {
		t0 := time.Now()
		fn()
		return time.Since(t0)
	})
}
