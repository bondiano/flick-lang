//go:build !windows

package flickrt

import "time"

// preciseNow is monotonic time, precise to well below a short walk.
func preciseNow() time.Duration { return time.Since(clockStart) }
