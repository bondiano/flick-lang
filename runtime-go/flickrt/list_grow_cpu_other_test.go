//go:build !linux && !windows

package flickrt

import "time"

func withThreadTimer(body func(measure func(func()) time.Duration)) {
	body(func(fn func()) time.Duration {
		t0 := time.Now()
		fn()
		return time.Since(t0)
	})
}
