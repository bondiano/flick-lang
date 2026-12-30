package flickrt

import (
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"sync"
	"testing"
	"time"
	"unsafe"
)

const (
	specU8  = int32(1*8 + 0)
	specI32 = int32(4*8 + 3)
	specF64 = int32(8*8 + 6)
)

func leaseFiber() *Fiber { return &Fiber{owner: newOwner()} }

func makePool(a *placedArena, spec int32, count, slots int32, fill Value) Value {
	return BufferPoolMake(a, spec, []Value{count, slots}, fill)
}

func lend(t *testing.T, fb *Fiber, pool Value) *arenaBuffer {
	t.Helper()
	slot := BufferPoolAcquire(fb, pool)
	if IsNone(slot) {
		t.Fatal("no free slot")
	}
	return UnwrapSome(slot).(*arenaBuffer)
}

func refusal(f func()) (reason any) {
	defer func() { reason = recover() }()
	f()
	return nil
}

func TestPlacedArenaRefusesWithoutTakingSpace(t *testing.T) {
	// one byte, then seven of padding and two numbers of eight bytes
	const exact = 1 + arenaSlotBytes + 7 + 16 + arenaSlotBytes
	for _, c := range []struct {
		name             string
		budget           int
		spec, count      int32
		fill             Value
		fits             bool
		offset, requests int
	}{
		{"exact fit after padding", exact, specF64, 2, 1.5, true, 24, 2},
		{"one byte over", exact - 1, specF64, 2, 1.5, false, 1, 1},
		{"no elements", 1 + 2*arenaSlotBytes, specU8, 0, uint8(1), true, 1, 2},
		{"payload above the range of Int", exact, specF64, math.MaxInt32, 1.5, false, 1, 1},
		{"negative count", exact, specU8, -1, uint8(1), false, 1, 1},
		{"alignment below the width", exact, 4*8 + 6, 1, 1.5, false, 1, 1},
		{"alignment not a power of two", exact, 12*8 + 3, 1, int32(1), false, 1, 1},
		{"no such element", exact, 8*8 + 7, 1, 1.5, false, 1, 1},
	} {
		t.Run(c.name, func(t *testing.T) {
			a := newPlacedArena(c.budget)
			first := UnwrapSome(ArenaBufferIn(a, specU8, int32(1), uint8(9)))
			made := ArenaBufferIn(a, c.spec, c.count, c.fill)
			if IsNone(made) == c.fits || a.offset != c.offset || a.requests != c.requests {
				t.Fatalf("made %v, offset %d, requests %d", made, a.offset, a.requests)
			}
			if ArenaRead(first, int32(0)) != uint8(9) {
				t.Error("a request must leave its neighbour as it was")
			}
			if !c.fits {
				return
			}
			b := UnwrapSome(made).(*arenaBuffer)
			for i := range int32(b.count) {
				if b.read(i) != c.fill {
					t.Errorf("element %d is not initialized", i)
				}
			}
		})
	}
}

func TestArenaElementsKeepTheirValues(t *testing.T) {
	for code, xs := range [][]Value{
		{uint8(0), uint8(255)},
		{uint16(0), uint16(65535)},
		{uint32(0), uint32(math.MaxUint32)},
		{int32(math.MinInt32), int32(math.MaxInt32)},
		{int64(math.MinInt64), int64(math.MaxInt64)},
		{float32(-0.5), float32(math.Inf(1))},
		{math.Copysign(0, -1), math.MaxFloat64},
	} {
		spec := int32(8*8 + code)
		b := UnwrapSome(ArenaBufferIn(newPlacedArena(64), spec, int32(3), xs[0])).(*arenaBuffer)
		b.write(1, xs[1])
		if got := ArenaElements(b).([]Value); !slices.Equal(got, []Value{xs[0], xs[1], xs[0]}) {
			t.Errorf("code %d: %v", code, got)
		}
		for _, i := range []int32{-1, 3} {
			if refusal(func() { ArenaRead(b, i) }) == nil || refusal(func() { ArenaWrite(b, i, xs[0]) }) == nil {
				t.Errorf("code %d: index %d is outside", code, i)
			}
		}
	}
}

func TestBufferPoolReusesItsBacking(t *testing.T) {
	a := newPlacedArena(arenaSlotBytes + 2*(8+arenaSlotBytes))
	pool := UnwrapSome(makePool(a, specI32, 2, 2, int32(1000)))
	if !IsNone(makePool(a, specU8, 0, 1, uint8(0))) || a.remaining() != 0 {
		t.Fatal("the pool must take the whole budget")
	}
	fb := leaseFiber()
	defer fb.owner.closeArenas()
	first, second := lend(t, fb, pool), lend(t, fb, pool)
	if !IsNone(BufferPoolAcquire(fb, pool)) || BufferPoolFree(pool) != int32(0) {
		t.Fatal("a third request of two slots")
	}
	block, offset, requests := a.block.Load(), a.offset, a.requests
	first.write(1, int32(-7))
	BufferPoolRelease(first)
	again := lend(t, fb, pool)
	if again.read(1) != int32(-7) || second.read(1) != int32(1000) {
		t.Error("the slot that is free must be lent again, as its holder left it")
	}
	if a.block.Load() != block || a.offset != offset || a.requests != requests {
		t.Error("lending a slot again must not take more of the arena")
	}
}

// A lease that was returned gives no right to the slot any more, even when
// another scope has it now.
func TestBufferPoolRefusesAStaleLease(t *testing.T) {
	pool := UnwrapSome(makePool(newPlacedArena(64), specU8, 4, 1, uint8(0)))
	one, two := leaseFiber(), leaseFiber()
	defer one.owner.closeArenas()
	stale := lend(t, one, pool)
	BufferPoolRelease(stale)
	if refusal(func() { BufferPoolRelease(stale) }) == nil {
		t.Error("a slot is returned once")
	}
	held := lend(t, two, pool)
	if refusal(func() { BufferPoolRelease(stale) }) == nil {
		t.Error("a stale lease must not return the slot of another holder")
	}
	if BufferPoolFree(pool) != int32(0) {
		t.Error("the slot is still lent")
	}
	one.owner.closeArenas()
	if BufferPoolFree(pool) != int32(0) {
		t.Error("the close of a scope returns what it holds and nothing else")
	}
	BufferPoolRelease(held)
	two.owner.closeArenas()
	if BufferPoolFree(pool) != int32(1) {
		t.Error("each lease is returned exactly once")
	}
}

// A lease knows its pool, so it cannot be returned to another one.
func TestBufferPoolReturnsToItsOwnPool(t *testing.T) {
	a := newPlacedArena(256)
	one := UnwrapSome(makePool(a, specU8, 4, 1, uint8(1)))
	two := UnwrapSome(makePool(a, specU8, 4, 1, uint8(2)))
	fb := leaseFiber()
	defer fb.owner.closeArenas()
	x, y := lend(t, fb, one), lend(t, fb, two)
	BufferPoolRelease(y)
	if BufferPoolFree(one) != int32(0) || BufferPoolFree(two) != int32(1) || x.read(0) != uint8(1) {
		t.Error("only the pool of the lease gets a slot back")
	}
	loose := UnwrapSome(ArenaBufferIn(a, specU8, int32(4), uint8(3)))
	if refusal(func() { BufferPoolRelease(loose) }) == nil {
		t.Error("a buffer of the arena is not a lease")
	}
}

// An inner scope returns its lease and not the one of the scope around it, and
// a finalizer still has the slot.
func TestBufferPoolNestedScopes(t *testing.T) {
	area := StaticArea(specU8, int32(2), uint8(7))
	pool := UnwrapSome(makePool(newPlacedArena(256), specU8, 2, 2, uint8(1)))
	var seen []Value
	Run(rootFiber(), Eff(func(fb *Fiber) Value {
		return Scope(fb, func(fb *Fiber, _, _ Value) Value {
			outer := lend(t, fb, pool)
			Scope(fb, func(fb *Fiber, owner, _ Value) Value {
				inner, static := lend(t, fb, pool), lend(t, fb, area)
				owner.(*Owner).add(fb, func(*Fiber, *Cause) Value {
					inner.write(0, uint8(5))
					static.write(0, uint8(6))
					seen = append(seen, inner.read(0), static.read(0), BufferPoolFree(pool))
					return Unit
				})
				return Unit
			})
			seen = append(seen, BufferPoolFree(pool), BufferPoolFree(area), outer.read(0))
			return Unit
		})
	}))
	want := []Value{uint8(5), uint8(6), int32(0), int32(1), int32(1), uint8(1)}
	if !slices.Equal(seen, want) || BufferPoolFree(pool) != int32(2) {
		t.Fatalf("got %v, want %v", seen, want)
	}
}

// The program is interrupted, as a signal does it, while an inner scope holds a
// slot: its finalizer still has the slot, and every lease is returned once.
func TestBufferPoolShutdown(t *testing.T) {
	area := StaticArea(specU8, int32(2), uint8(7))
	fb := rootFiber()
	var seen []Value
	_, cause := catch(func() Value {
		return region(fb, func(fb *Fiber, outer *Owner) Value {
			a := UnwrapSome(ArenaMakeIn(fb, int32(0), int32(256))).(*placedArena)
			pool := UnwrapSome(makePool(a, specU8, 2, 2, uint8(1)))
			lend(t, fb, pool).write(0, uint8(4))
			outer.add(fb, func(*Fiber, *Cause) Value {
				seen = append(seen, BufferPoolFree(pool), BufferPoolFree(area))
				return Unit
			})
			return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
				inner, static := lend(t, fb, pool), lend(t, fb, area)
				owner.(*Owner).add(fb, func(*Fiber, *Cause) Value {
					static.write(1, uint8(9))
					seen = append(seen, inner.read(0), BufferPoolFree(pool))
					return Unit
				})
				fb.state.interrupt(0)
				Check(fb)
				return Unit
			})
		})
	})
	if cause == nil || !cause.has(causeInterrupt) {
		t.Fatal("the program must end as interrupted")
	}
	if want := []Value{uint8(1), int32(0), int32(1), int32(1)}; !slices.Equal(seen, want) {
		t.Errorf("got %v, want %v", seen, want)
	}
	next := lend(t, leaseFiber(), area)
	if next.read(0) != uint8(7) || next.read(1) != uint8(9) {
		t.Error("the area outlives the scope and keeps what was written")
	}
}

// Each process has its own areas, filled before main.
func TestStaticAreaOfTwoProcesses(t *testing.T) {
	const child = "FLICK_TEST_STATIC_AREA"
	if mark := os.Getenv(child); mark != "" {
		area := lend(t, leaseFiber(), StaticArea(specU8, int32(1), uint8(7)))
		before := area.read(0)
		area.write(0, mark[0])
		fmt.Printf("%v ", before)
		// both have written by the time the input ends
		_, _ = io.Copy(io.Discard, os.Stdin)
		fmt.Printf("%v\n", area.read(0))
		os.Exit(0)
	}
	var ready, done sync.WaitGroup
	ready.Add(2)
	for _, mark := range "ab" {
		run := exec.Command(os.Args[0], "-test.run=^"+t.Name()+"$")
		run.Env = append(os.Environ(), child+"="+string(mark))
		in, inErr := run.StdinPipe()
		out, outErr := run.StdoutPipe()
		if err := errors.Join(inErr, outErr, run.Start()); err != nil {
			t.Fatal(err)
		}
		done.Add(1)
		go func() {
			defer done.Done()
			var before, after int
			_, first := fmt.Fscan(out, &before)
			ready.Done()
			ready.Wait()
			in.Close()
			_, second := fmt.Fscan(out, &after)
			if err := errors.Join(first, second, run.Wait()); err != nil || before != 7 || after != int(mark) {
				t.Errorf("%c saw %d, then %d: %v", mark, before, after, err)
			}
		}()
	}
	done.Wait()
}

// collected runs the collector until freed is closed, and reports whether it is.
func collected(freed <-chan struct{}) bool {
	for range 20 {
		runtime.GC()
		select {
		case <-freed:
			return true
		case <-time.After(time.Millisecond):
		}
	}
	return false
}

// A lease keeps the block while its owner is open; after the close a lease
// that is still referenced does not.
func TestBufferPoolBackingLifetime(t *testing.T) {
	fb := leaseFiber()
	var kept *arenaBuffer
	freed := make(chan struct{})
	func() {
		a := UnwrapSome(ArenaMakeIn(fb, int32(0), int32(1<<16))).(*placedArena)
		runtime.SetFinalizer((*uint64)(unsafe.Pointer(a.block.Load())), func(*uint64) { close(freed) })
		kept = lend(t, fb, UnwrapSome(makePool(a, specU8, 1<<15, 1, uint8(3))))
	}()
	if collected(freed) || kept.read(1<<15-1) != uint8(3) {
		t.Fatal("a slot that is lent keeps its block")
	}
	fb.owner.closeArenas()
	if !collected(freed) {
		t.Error("a closed owner must let go of the block")
	}
	if refusal(func() { kept.read(0) }) == nil {
		t.Error("a slot is not readable after the close")
	}
}

// Slots hold no pointers; a value that has some is placed in Go's own memory,
// where the collector sees it.
func TestPlacedArenaKeepsPointersVisible(t *testing.T) {
	fb := leaseFiber()
	a := UnwrapSome(ArenaMakeIn(fb, int32(0), int32(64))).(*placedArena)
	freed := make(chan struct{})
	view := func() Value {
		x := &struct{ words [1024]int }{}
		x.words[9] = 42
		runtime.SetFinalizer(x, func(any) { close(freed) })
		return Get(ArenaPlace(a, x), 0)
	}()
	if collected(freed) {
		t.Fatal("the arena must keep the value")
	}
	if ArenaGet(view).(*struct{ words [1024]int }).words[9] != 42 {
		t.Error("the value must be as it was")
	}
	fb.owner.closeArenas()
	if !collected(freed) {
		t.Error("the close must let go of the value")
	}
}

// Run with -race: each holder writes its whole slot without a lock of its own.
func TestBufferPoolConcurrentHolders(t *testing.T) {
	const slots, holders, rounds = 3, 16, 200
	pool := UnwrapSome(makePool(newPlacedArena(4096), specI32, 16, slots, int32(0)))
	var wg sync.WaitGroup
	for id := range int32(holders) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for round := range int32(rounds) {
				fb := leaseFiber()
				taken := BufferPoolAcquire(fb, pool)
				if !IsNone(taken) {
					lease, x := UnwrapSome(taken).(*arenaBuffer), id*rounds+round
					for i := range int32(lease.count) {
						lease.write(i, x)
					}
					for i := range int32(lease.count) {
						if lease.read(i) != x {
							t.Error("two holders of one slot")
						}
					}
					if round%2 == 0 {
						BufferPoolRelease(lease)
					}
				}
				fb.owner.closeArenas()
			}
		}()
	}
	wg.Wait()
	if BufferPoolFree(pool) != int32(slots) {
		t.Error("every slot must be free again")
	}
}
