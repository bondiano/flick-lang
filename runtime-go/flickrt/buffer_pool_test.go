package flickrt

import (
	"bytes"
	"testing"
)

func TestBufferPoolZeroedLeaseBoundaries(t *testing.T) {
	pool := UnwrapSome(BufferPoolMake(newPlacedArena(96), int32(8*8+4), []Value{int32(3), int32(2)}, int64(-1)))
	fb := &Fiber{owner: newOwner()}
	defer fb.owner.closeArenas()
	neighbor := UnwrapSome(BufferPoolAcquire(fb, pool)).(*arenaBuffer)
	slot := UnwrapSome(BufferPoolAcquireZeroed(fb, pool)).(*arenaBuffer)
	for i := range slot.count {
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
	for i := range next.count {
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
	for i := range next.count {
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
	payload := a.block[:3]
	fb.owner.closeArenas()
	if !a.closed || !bytes.Equal(payload, []byte{0, 0, 0}) {
		t.Fatal("wipe before retiring the owner's own arena")
	}
}
