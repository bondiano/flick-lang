package flickrt

import (
	"os"
	"runtime"
	"sync"
	"time"
)

// Stress (`just stress`): with FLICK_STRESS set to a seed, each
// checkpoint and each new fiber yields or sleeps at random and turns are
// off (startup.go), so the runs of a program take interleavings a plain
// run rarely does; the monitor of λRT checks the trace of each. Go's own
// scheduler is not seeded: a seed picks the delays, not the interleaving.
//
// Eager: every checkpoint and new fiber tests it, as a plain bool.
var stressing = os.Getenv("FLICK_STRESS") != ""

var stressRand struct {
	sync.Mutex
	seeded bool
	state  uint64
}

func nextStress(bound uint64) uint64 {
	if !stressRand.seeded {
		h := uint64(0xcbf29ce484222325)
		seed := os.Getenv("FLICK_STRESS")
		for i := 0; i < len(seed); i++ {
			h = (h ^ uint64(seed[i])) * 0x100000001b3
		}
		if h == 0 {
			h = 1
		}
		stressRand.state = h
		stressRand.seeded = true
	}
	// splitmix64 step
	stressRand.state += 0x9e3779b97f4a7c15
	z := stressRand.state
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb
	return (z ^ (z >> 31)) % bound
}

// stress yields a fifth of the time and sleeps up to half a millisecond a
// twentieth of it.
func stress() {
	stressRand.Lock()
	n, d := nextStress(100), nextStress(500)
	stressRand.Unlock()
	switch {
	case n < 20:
		runtime.Gosched()
	case n < 25:
		time.Sleep(time.Duration(d) * time.Microsecond)
	}
}
