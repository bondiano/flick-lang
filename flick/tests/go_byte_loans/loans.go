// Package loans is what a Go library does with bytes it gets in place.
package loans

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"time"
)

var calls int32

// Calls is how many of Fill and Move ran.
func Calls() int32 { return calls }

// Describe shows the bytes and the room after them.
func Describe(b []byte) string { return fmt.Sprintf("%v+%d", b, cap(b)-len(b)) }

// Spill appends to the bytes, which must not reach what follows them.
func Spill(b []byte) int32 { return int32(len(append(b, 99, 99))) }

func Fill(b []byte, with int32) {
	calls++
	for i := range b {
		b[i] = byte(with)
	}
}

func Move(to, from []byte) int32 {
	calls++
	return int32(copy(to, from))
}

// Load fills the first half and then fails when it is told to.
func Load(b []byte, with int32, fail bool) (int32, error) {
	half := b[:len(b)/2]
	for i := range half {
		half[i] = byte(with)
	}
	if fail {
		return 0, errors.New("the disk is gone")
	}
	return int32(len(half)), nil
}

// Linger writes after it was told to stop, before it returns.
func Linger(ctx context.Context, b []byte) int32 {
	<-ctx.Done()
	time.Sleep(20 * time.Millisecond)
	b[0] = 77
	return 0
}

var finish, finished = make(chan struct{}), make(chan struct{})

// Keep holds the slot past the call, in a goroutine of its own.
func Keep(b []byte, release func()) {
	go func() {
		<-finish
		for i := range b {
			b[i] = 88
		}
		release()
		release()
		finished <- struct{}{}
	}()
}

func Finish() {
	finish <- struct{}{}
	<-finished
}

// Serve holds the slot until it is told to stop.
func Serve(ctx context.Context, b []byte, release func()) int32 {
	defer release()
	<-ctx.Done()
	b[0] = 66
	return 0
}

var last *byte

// Same tells whether the bytes start where those of the last call did.
func Same(b []byte) bool {
	same := last == &b[0]
	last = &b[0]
	return same
}

var before runtime.MemStats

func Mark() { runtime.ReadMemStats(&before) }

// Bytes and Mallocs are what the program allocated since Mark.
func Bytes() int32 {
	var now runtime.MemStats
	runtime.ReadMemStats(&now)
	return int32(now.TotalAlloc - before.TotalAlloc)
}

func Mallocs() int32 {
	var now runtime.MemStats
	runtime.ReadMemStats(&now)
	return int32(now.Mallocs - before.Mallocs)
}

func Sum(b []byte) int32 {
	n := int32(0)
	for _, x := range b {
		n += int32(x)
	}
	return n
}
