package flickrt

import (
	"fmt"
	"testing"
)

// The four phases of a pool, each on its own: its creation, a turn that takes
// a slot and returns it, a refusal, and the close of a scope that holds one.

const slotBytes = 4096

func benchPool(b *testing.B, slots int32) Value {
	bytes := arenaSlotBytes + int(slots)*(slotBytes+arenaSlotBytes)
	return UnwrapSome(BufferPoolMake(newPlacedArena(bytes), specF64, []Value{int32(slotBytes / 8), slots}, 0.5))
}

func eachSize(b *testing.B, bench func(b *testing.B, slots int32)) {
	for _, slots := range []int32{2, 1024} {
		b.Run(fmt.Sprint("slots=", slots), func(b *testing.B) {
			b.ReportAllocs()
			bench(b, slots)
		})
	}
}

func BenchmarkBufferPoolMake(b *testing.B) {
	eachSize(b, func(b *testing.B, slots int32) {
		for range b.N {
			benchPool(b, slots)
		}
	})
}

// Every slot but the last is lent, each to a scope of its own.
func benchTurn(b *testing.B, slots int32, turn func(pool Value, fb *Fiber)) {
	pool := benchPool(b, slots)
	for range slots - 1 {
		BufferPoolAcquire(leaseFiber(), pool)
	}
	fb := leaseFiber()
	b.ResetTimer()
	for range b.N {
		turn(pool, fb)
	}
}

func BenchmarkBufferPoolTurn(b *testing.B) {
	eachSize(b, func(b *testing.B, slots int32) {
		benchTurn(b, slots, func(pool Value, fb *Fiber) { BufferPoolRelease(UnwrapSome(BufferPoolAcquire(fb, pool))) })
	})
}

func BenchmarkBufferPoolExhausted(b *testing.B) {
	eachSize(b, func(b *testing.B, slots int32) {
		held := false
		benchTurn(b, slots, func(pool Value, fb *Fiber) {
			if !held {
				BufferPoolAcquire(fb, pool)
				held = true
			}
			BufferPoolAcquire(fb, pool)
		})
	})
}

func BenchmarkBufferPoolReclaim(b *testing.B) {
	eachSize(b, func(b *testing.B, slots int32) {
		benchTurn(b, slots, func(pool Value, _ *Fiber) {
			fb := leaseFiber()
			BufferPoolAcquire(fb, pool)
			fb.owner.closeArenas()
		})
	})
}

func BenchmarkBufferPoolElements(b *testing.B) {
	fb := leaseFiber()
	slot := UnwrapSome(BufferPoolAcquire(fb, benchPool(b, 1))).(*arenaBuffer)
	b.ReportAllocs()
	b.ResetTimer()
	for range b.N {
		for i := range int32(slot.count) {
			slot.write(i, slot.read(i))
		}
	}
}
