package flickrt

import (
	"sync/atomic"
	"unsafe"
)

// Spare-room list append: records per backing array the length already claimed
// by existing lists so `xs ++ ys` and `List.append` write `ys` directly into the
// spare room after `xs` when `xs` ends at the claimed length and no other list
// has claimed it, matching `string_grow.go`. Claims use atomic CAS so concurrent
// fibers appending to the same list never write the same slot; the table is
// bounded to `listGrowSets * listGrowWays` (256) backing arrays and
// `listGrowMaxBytes` cumulative tracked bytes so finished buffers do not pin
// unbounded memory in the GC heap.

const (
	// listGrowFrom is the result length from which list append reserves spare
	// room and tracks the backing array; short one-off concats stay exact-sized.
	listGrowFrom = 8
	// Bounded 4-way set-associative cache of 256 backing arrays (64 * 4).
	listGrowSets = 64
	listGrowWays = 4
	// Maximum cumulative backing-array bytes retained by the table before
	// sweeping stale entries so finished large lists stay reclaimable by GC.
	listGrowMaxBytes = 16 << 20
)

type listGrowSlot struct {
	ptr     unsafe.Pointer // element 0 of the backing array; keeps it live while cached
	cap     int            // element capacity of the backing array
	bytes   int64          // backing-array byte size for bounded cache accounting
	claimed atomic.Int64   // claimed element length; monotonically increasing via CAS
}

var (
	listGrowTable [listGrowSets][listGrowWays]atomic.Pointer[listGrowSlot]
	listGrowRR    atomic.Uint32
	listGrowBytes atomic.Int64
)

func listGrowSetIndex(ptr unsafe.Pointer) uintptr {
	u := uintptr(ptr)
	// Mix bits above 8KB page alignment so large backing arrays spread across sets.
	u ^= u >> 13
	u ^= u >> 21
	u *= 0x9e3779b1
	return (u ^ (u >> 16)) & (listGrowSets - 1)
}

func listGrowLookup(ptr unsafe.Pointer) (*listGrowSlot, *[listGrowWays]atomic.Pointer[listGrowSlot], int) {
	set := &listGrowTable[listGrowSetIndex(ptr)]
	for i := range listGrowWays {
		if slot := set[i].Load(); slot != nil && slot.ptr == ptr {
			return slot, set, i
		}
	}
	return nil, nil, 0
}

func listGrowEvictIfFull(slot *listGrowSlot, set *[listGrowWays]atomic.Pointer[listGrowSlot], way int) {
	if slot.claimed.Load() >= int64(slot.cap) && set[way].CompareAndSwap(slot, nil) {
		listGrowBytes.Add(-slot.bytes)
	}
}

func listGrowSweep() {
	for s := range listGrowSets {
		for w := range listGrowWays {
			if old := listGrowTable[s][w].Swap(nil); old != nil {
				listGrowBytes.Add(-old.bytes)
			}
		}
	}
}

func listGrowRegister(ptr unsafe.Pointer, capLen, claimedLen int, elemSize uintptr) {
	slotBytes := int64(capLen) * int64(elemSize)
	if listGrowBytes.Load()+slotBytes > listGrowMaxBytes {
		listGrowSweep()
	}
	slot := &listGrowSlot{ptr: ptr, cap: capLen, bytes: slotBytes}
	slot.claimed.Store(int64(claimedLen))
	set := &listGrowTable[listGrowSetIndex(ptr)]
	for i := range listGrowWays {
		cur := set[i].Load()
		if cur == nil || cur.claimed.Load() >= int64(cur.cap) {
			if set[i].CompareAndSwap(cur, slot) {
				if cur != nil {
					listGrowBytes.Add(slotBytes - cur.bytes)
				} else {
					listGrowBytes.Add(slotBytes)
				}
				return
			}
		}
	}
	way := listGrowRR.Add(1) & (listGrowWays - 1)
	if old := set[way].Swap(slot); old != nil {
		listGrowBytes.Add(slotBytes - old.bytes)
	} else {
		listGrowBytes.Add(slotBytes)
	}
}

// listAppendGrow appends one element `x` to `a`, writing into tracked spare
// room when `a` ends at the array's claimed length and copying otherwise.
// Every returned slice caps its capacity (`len == cap`) so raw Go `append`
// can never alias tracked spare room.
func listAppendGrow[T any](x T, a []T) []T {
	var zero T
	elemSize := unsafe.Sizeof(zero)
	n := len(a)
	newLen := n + 1
	if elemSize == 0 {
		return make([]T, newLen)
	}
	if newLen < listGrowFrom {
		out := make([]T, newLen)
		copy(out, a)
		out[n] = x
		return out
	}
	if n > 0 {
		ptr := unsafe.Pointer(unsafe.SliceData(a))
		if slot, set, way := listGrowLookup(ptr); slot != nil {
			if newLen <= slot.cap {
				if slot.claimed.CompareAndSwap(int64(n), int64(newLen)) {
					full := unsafe.Slice((*T)(ptr), newLen)
					full[n] = x
					return full
				}
			} else {
				listGrowEvictIfFull(slot, set, way)
			}
		}
	}
	newCap := newLen * 2
	if newCap < newLen {
		newCap = newLen
	}
	backing := make([]T, newLen, newCap)
	copy(backing, a)
	backing[n] = x
	listGrowRegister(unsafe.Pointer(unsafe.SliceData(backing)), newCap, newLen, elemSize)
	return backing[:newLen:newLen]
}

// listConcatGrow concatenates `a` and `b`, writing `b` into tracked spare room
// after `a` when `a` ends at the array's claimed length and copying otherwise.
func listConcatGrow[T any](a, b []T) []T {
	if len(a) == 0 {
		if len(b) == 0 {
			return []T{}
		}
		return b[:len(b):len(b)]
	}
	if len(b) == 0 {
		return a[:len(a):len(a)]
	}
	var zero T
	elemSize := unsafe.Sizeof(zero)
	n := len(a)
	newLen := n + len(b)
	if elemSize == 0 {
		return make([]T, newLen)
	}
	if newLen < listGrowFrom {
		out := make([]T, newLen)
		copy(out, a)
		copy(out[n:], b)
		return out
	}
	ptr := unsafe.Pointer(unsafe.SliceData(a))
	if slot, set, way := listGrowLookup(ptr); slot != nil {
		if newLen <= slot.cap {
			if slot.claimed.CompareAndSwap(int64(n), int64(newLen)) {
				full := unsafe.Slice((*T)(ptr), newLen)
				if len(b) == 1 {
					full[n] = b[0]
				} else {
					copy(full[n:], b)
				}
				return full
			}
		} else {
			listGrowEvictIfFull(slot, set, way)
		}
	}
	newCap := newLen * 2
	if newCap < newLen {
		newCap = newLen
	}
	backing := make([]T, newLen, newCap)
	copy(backing, a)
	copy(backing[n:], b)
	listGrowRegister(unsafe.Pointer(unsafe.SliceData(backing)), newCap, newLen, elemSize)
	return backing[:newLen:newLen]
}

// ListConcat is `xs ++ ys` on erased lists: writes `ys` into spare room after
// `xs` when no other list has claimed it, and copies otherwise.
func ListConcat(a, b Value) Value {
	return listConcatGrow(a.([]Value), b.([]Value))
}
