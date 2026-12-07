package flickrt

import (
	"os"
	"path/filepath"
	"sync/atomic"
	"testing"
)

// TestStreamReadFileInterruptClosesOnce verifies the #1082 contract on Go:
// interrupting a run of `Stream.read_file` midway closes the file handle
// exactly once.
func TestStreamReadFileInterruptClosesOnce(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "data.bin")
	if err := os.WriteFile(p, make([]byte, 4096), 0o600); err != nil {
		t.Fatal(err)
	}

	var closeCount atomic.Int32
	prev := streamReadFileOnClose
	streamReadFileOnClose = func() { closeCount.Add(1) }
	defer func() { streamReadFileOnClose = prev }()

	opts := Rec("offset", None, "bytesToRead", None, "chunkSize", Some(int32(16)))
	stream := StreamReadFile(opts, p)

	var seen atomic.Int32
	midway := make(chan struct{})
	fb := rootFiber()
	ScopeRun(fb, Fn(func(fb *Fiber, owner Value) Value {
		return Eff(func(fb *Fiber) Value {
			noopSupervisor := Fn(func(_ *Fiber, _ Value) Value { return Succeed(Unit) })
			child := FiberSpawn(fb, owner, noopSupervisor, Eff(func(fb *Fiber) Value {
				return StreamRunForEach(fb, Fn(func(_ *Fiber, _ Value) Value {
					return Eff(func(fb *Fiber) Value {
						if seen.Add(1) == 2 {
							close(midway)
							return EffectNever(fb)
						}
						return Unit
					})
				}), stream)
			}))
			<-midway
			FiberInterrupt(fb, child)
			exit := FiberAwait(fb, child)
			if cause := exit.(*Exit).cause; cause == nil || !cause.has(causeInterrupt) {
				t.Fatalf("expected interruption cause, got %v", cause)
			}
			return Unit
		})
	}))

	if got := closeCount.Load(); got != 1 {
		t.Fatalf("expected Stream.read_file to close file exactly once, got %d", got)
	}
}
