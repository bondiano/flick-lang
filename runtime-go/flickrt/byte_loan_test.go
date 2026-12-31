package flickrt

import (
	"bytes"
	"runtime"
	"sync"
	"testing"
	"unsafe"
)

func rangeOf(cells Value, at, n int32) Value {
	return NewData("Range#0", Rec("cells", cells, "offset", at, "length", n))
}

func writerOf(block Value, at, n int32) Value {
	return NewData("Writer#0", Rec("block", block, "offset", at, "length", n))
}

func inBlock(block Value) Value { return NewData("InBlock#0", block) }

// A loan is its own elements and nothing after them, wherever they are kept.
func TestArenaLentBytesAreTheExactRange(t *testing.T) {
	fb := leaseFiber()
	defer fb.owner.closeArenas()
	lease := lend(t, fb, UnwrapSome(makePool(newPlacedArena(256), specU8, 8, 2, uint8(1))))
	for i := range int32(8) {
		lease.write(i, uint8(i))
	}
	local := &packedArray[uint8]{slots: []uint8{0, 1, 2, 3, 4, 5, 6, 7}}
	inSlot := func(i int32) Value { return lease.read(i) }
	for name, c := range map[string]struct {
		loan Value
		at   func(int32) Value
	}{
		"slot":   {rangeOf(inBlock(lease), 2, 3), inSlot},
		"writer": {writerOf(lease, 2, 3), inSlot},
		"local":  {rangeOf(NewData("InArray#0", local), 2, 3), func(i int32) Value { return local.at(int(i)) }},
	} {
		b := LentBytes(c.loan)
		if !bytes.Equal(b, []byte{2, 3, 4}) || cap(b) != 3 {
			t.Errorf("%s: %v with room for %d", name, b, cap(b))
		}
		if _ = append(b, 99); c.at(5) != uint8(5) {
			t.Errorf("%s: an append reached the element after the range", name)
		}
		if b[0] = 42; c.at(2) != uint8(42) {
			t.Errorf("%s: the bytes must be the elements themselves", name)
		}
		b[0] = 2
	}
	if b := LentBytes(rangeOf(inBlock(lease), 8, 0)); b == nil || len(b) != 0 || cap(b) != 0 {
		t.Errorf("an empty range is empty and not nil: %v", b)
	}
}

func TestArenaLentBytesRefuseOtherElements(t *testing.T) {
	fb := leaseFiber()
	defer fb.owner.closeArenas()
	wide := lend(t, fb, UnwrapSome(makePool(newPlacedArena(256), specI32, 4, 1, int32(1))))
	for name, cells := range map[string]Value{
		"wide":  inBlock(wide),
		"boxed": NewData("InArray#0", &valueArray{[]Value{uint8(1)}}),
		"mixed": NewData("InArray#0", &packedArray[uint8]{mixed: []Value{uint8(1)}}),
	} {
		if refusal(func() { LentBytes(rangeOf(cells, 0, 1)) }) == nil {
			t.Errorf("%s elements are not bytes in place", name)
		}
	}
}

func TestArenaApartBytes(t *testing.T) {
	all := make([]byte, 8)
	if got := ApartBytes(all[0:4], all[4:8], all[2:2]); len(got) != 4 {
		t.Error("the writer comes back")
	}
	for _, other := range [][]byte{all[3:4], all[0:4], all[:], all[3:8]} {
		if refusal(func() { ApartBytes(all[0:4], all[4:5], other) }) == nil {
			t.Error("a shared element must be refused")
		}
	}
}

// Run with -race: Go keeps the slot past its scope, and returns it once from
// another goroutine while others take slots of the pool.
func TestBufferPoolLeaseGivenToGo(t *testing.T) {
	for _, zeroed := range []bool{false, true} {
		pool := UnwrapSome(makePool(newPlacedArena(256), specU8, 16, 2, uint8(0)))
		fb := leaseFiber()
		lease := UnwrapSome(acquireSlot(fb, pool, zeroed))
		buf, release := LeaseBytes(lease), LeaseRelease(lease)
		if refusal(func() { BufferPoolRelease(lease) }) == nil || refusal(func() { LeaseRelease(lease) }) == nil {
			t.Error("a slot that was given away is not the caller's")
		}
		var done sync.WaitGroup
		written := make(chan struct{})
		done.Add(5)
		go func() {
			defer done.Done()
			for i := range buf {
				buf[i] = 7
			}
			close(written)
		}()
		fb.owner.closeArenas()
		if BufferPoolFree(pool) != int32(1) {
			t.Error("the close of the scope must leave the slot with Go")
		}
		<-written
		for range 4 {
			go func() {
				defer done.Done()
				release()
			}()
		}
		done.Wait()
		if BufferPoolFree(pool) != int32(2) {
			t.Error("the slot comes back once")
		}
		next := leaseFiber()
		again := lend(t, next, pool)
		release()
		if BufferPoolFree(pool) != int32(1) {
			t.Error("an old release must not return the next lease")
		}
		if want := map[bool]uint8{false: 7, true: 0}[zeroed]; again.read(3) != want {
			t.Errorf("the next holder saw %v, want %d", again.read(3), want)
		}
		next.owner.closeArenas()
	}
}

// The bytes stay readable for Go after the arena closed, and its block is
// kept as long as Go holds them.
func TestBufferPoolLeaseGivenToGoOutlivesItsArena(t *testing.T) {
	fb := leaseFiber()
	freed := make(chan struct{})
	buf, release := func() ([]byte, func()) {
		a := UnwrapSome(ArenaMakeIn(fb, int32(0), int32(1<<16))).(*placedArena)
		runtime.SetFinalizer((*uint64)(unsafe.Pointer(a.block.Load())), func(*uint64) { close(freed) })
		lease := UnwrapSome(acquireSlot(fb, UnwrapSome(makePool(a, specU8, 64, 1, uint8(3))), true))
		b := LeaseBytes(lease)
		b[63] = 5
		return b, LeaseRelease(lease)
	}()
	fb.owner.closeArenas()
	if collected(freed) || buf[63] != 5 {
		t.Fatal("Go keeps the block of the slot it holds")
	}
	release()
	if buf[63] != 0 {
		t.Error("a zeroed lease is cleared when Go returns it")
	}
	buf, release = nil, nil
	if !collected(freed) {
		t.Error("nothing keeps the block after that")
	}
}

// A refused hand-over leaves the slot with its scope.
func TestBufferPoolRefusedLeaseStaysWithItsScope(t *testing.T) {
	fb := leaseFiber()
	pool := UnwrapSome(makePool(newPlacedArena(256), specI32, 4, 1, int32(0)))
	lease := lend(t, fb, pool)
	if refusal(func() { LeaseRelease(lease) }) == nil {
		t.Error("elements of four bytes are not bytes")
	}
	lease.write(0, int32(1))
	BufferPoolRelease(lease)
	if BufferPoolFree(pool) != int32(1) {
		t.Error("the lease was still the caller's to return")
	}
	if refusal(func() { LeaseBytes(lease) }) == nil {
		t.Error("the bytes of a slot that was returned are another holder's")
	}
}

func TestBufferPoolLoansDoNotAllocate(t *testing.T) {
	fb := leaseFiber()
	defer fb.owner.closeArenas()
	pool := UnwrapSome(makePool(newPlacedArena(1<<21), specU8, 1<<19, 2, uint8(0)))
	lease := lend(t, fb, pool)
	loan, writer := rangeOf(inBlock(lease), 0, 1<<18), writerOf(lease, 1<<18, 1<<18)
	total := 0
	if n := testing.AllocsPerRun(100, func() {
		total += len(ApartBytes(LentBytes(writer), LentBytes(loan))) + len(LeaseBytes(lease))
	}); n != 0 {
		t.Errorf("a loan allocates %v times", n)
	}
}
