package flickrt

import (
	"bytes"
	"testing"
	"unsafe"
)

func TestBufferPoolZeroedLeaseBoundaries(t *testing.T) {
	pool := UnwrapSome(BufferPoolMake(newPlacedArena(96), int32(8*8+4), []Value{int32(3), int32(2)}, int64(-1)))
	fb := &Fiber{owner: newOwner()}
	defer fb.owner.closeArenas()
	neighbor := UnwrapSome(BufferPoolAcquire(fb, pool)).(*arenaBuffer)
	slot := UnwrapSome(BufferPoolAcquireZeroed(fb, pool)).(*arenaBuffer)
	for i := range int32(slot.count) {
		if slot.read(i) != int64(0) {
			t.Fatal("all bytes of every element must be zero on acquisition")
		}
		slot.write(i, int64(-1))
	}
	if !IsNone(BufferPoolAcquireZeroed(fb, pool)) || slot.read(2) != int64(-1) {
		t.Fatal("exhausted acquisition must leave held slots untouched")
	}
	BufferPoolRelease(slot)
	next := UnwrapSome(BufferPoolAcquire(fb, pool)).(*arenaBuffer)
	for i := range int32(next.count) {
		if next.read(i) != int64(0) || neighbor.read(i) != int64(-1) {
			t.Fatal("clear only the released slot before ordinary reuse")
		}
	}
	next.write(0, int64(7))
	BufferPoolRelease(next)
	if next.read(0) != int64(7) {
		t.Fatal("an ordinary lease must not inherit the clearing policy")
	}
	BufferPoolRelease(neighbor)
}

func TestBufferPoolZeroedLeaseInterrupted(t *testing.T) {
	area := StaticArea(int32(8), int32(3), uint8(7))
	_, cause := catch(func() Value {
		return Run(rootFiber(), Eff(func(fb *Fiber) Value {
			return Scope(fb, func(fb *Fiber, _, _ Value) Value {
				slot := UnwrapSome(BufferPoolAcquireZeroed(fb, area)).(*arenaBuffer)
				slot.write(1, uint8(42))
				panic(&Failure{&Cause{kind: causeInterrupt}})
			})
		}))
	})
	if cause == nil || cause.kind != causeInterrupt {
		t.Fatal("expected interruption")
	}
	fb := &Fiber{owner: newOwner()}
	defer fb.owner.closeArenas()
	next := UnwrapSome(BufferPoolAcquire(fb, area)).(*arenaBuffer)
	for i := range int32(next.count) {
		if next.read(i) != uint8(0) {
			t.Fatal("owner close must clear the interrupted lease before reuse")
		}
	}
}

func TestBufferPoolZeroedLeaseRetiresBeforeOwnArena(t *testing.T) {
	fb := &Fiber{owner: newOwner()}
	a := UnwrapSome(ArenaMakeIn(fb, int32(0), int32(64))).(*placedArena)
	pool := UnwrapSome(BufferPoolMake(a, int32(8), []Value{int32(3), int32(1)}, uint8(0)))
	slot := UnwrapSome(BufferPoolAcquireZeroed(fb, pool)).(*arenaBuffer)
	slot.write(2, uint8(99))
	payload := unsafe.Slice(a.block.Load(), 3)
	fb.owner.closeArenas()
	if !a.closed || !bytes.Equal(payload, []byte{0, 0, 0}) {
		t.Fatal("wipe before retiring the owner's own arena")
	}
}

// A turn over a ready pool allocates the lease with its wrapper and nothing
// else: no slot, no record of the owner and no copy.
func TestBufferPoolTurnAllocations(t *testing.T) {
	a := newPlacedArena(2*4096 + 48)
	pool := UnwrapSome(BufferPoolMake(a, int32(8), []Value{int32(4096), int32(2)}, uint8(0)))
	fb := &Fiber{owner: newOwner()}
	defer fb.owner.closeArenas()
	block := a.block.Load()
	held := UnwrapSome(BufferPoolAcquire(fb, pool)).(*arenaBuffer)
	var last Value
	take := func() {
		last = UnwrapSome(BufferPoolAcquire(fb, pool))
		last.(*arenaBuffer).write(0, uint8(1))
		BufferPoolRelease(last)
	}
	if n := testing.AllocsPerRun(100, take); n != 1 {
		t.Errorf("taking and returning a slot: %v allocations, want 1", n)
	}
	again := lend(t, fb, pool)
	if again.start != last.(*arenaBuffer).start || a.block.Load() != block {
		t.Error("the same slot in the same block must be lent again")
	}
	if n := testing.AllocsPerRun(100, func() { last = BufferPoolAcquire(fb, pool) }); n != 0 {
		t.Errorf("an exhausted pool: %v allocations, want 0", n)
	}
	if !IsNone(last) {
		t.Error("the pool must be exhausted")
	}
	BufferPoolRelease(again)
	BufferPoolRelease(held)
}
