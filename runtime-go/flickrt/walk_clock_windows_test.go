//go:build windows

package flickrt

import (
	"syscall"
	"time"
	"unsafe"
)

var (
	walkClockKernel32 = syscall.NewLazyDLL("kernel32.dll")
	walkClockCounter  = walkClockKernel32.NewProc("QueryPerformanceCounter")
	walkClockFreq     = func() int64 {
		var f int64
		walkClockKernel32.NewProc("QueryPerformanceFrequency").Call(uintptr(unsafe.Pointer(&f)))
		return f
	}()
)

// preciseNow reads the performance counter: Go's clock on Windows advances
// once a timer interrupt, about a millisecond, longer than a short walk.
func preciseNow() time.Duration {
	var c int64
	walkClockCounter.Call(uintptr(unsafe.Pointer(&c)))
	return time.Duration(c/walkClockFreq)*time.Second + time.Duration(c%walkClockFreq*int64(time.Second)/walkClockFreq)
}
