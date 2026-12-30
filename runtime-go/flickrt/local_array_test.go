package flickrt

import (
	"math"
	"reflect"
	"testing"
	"unsafe"
)

func TestLocalArraysShareWritesAndCopyAtTheirEdges(t *testing.T) {
	for _, list := range []Value{BoxListInt([]int32{1, 2}), Value([]Value{"a", "b"})} {
		source, last := List(list)[0], List(list)[1]
		a := LocalArrayFromList(list)
		alias := a
		LocalArrayStore(alias, 0, last)
		if LocalArrayLoad(a, 0) != last || List(list)[0] != source {
			t.Fatalf("a write is seen through every handle and not in the source list")
		}
		out := LocalArrayToList(a)
		LocalArrayStore(a, 1, source)
		if List(out)[1] != last {
			t.Fatalf("a list of the elements is independent of later writes")
		}
	}
	for _, empty := range []Value{LocalArrayMake(0, int32(5)), LocalArrayFromList([]Value{})} {
		if LocalArrayLength(empty) != 0 || LocalArrayRead[int32](empty, 0) != nil || len(LocalArrayToGo[int32](empty)) != 0 {
			t.Fatalf("no slots")
		}
	}
}

// Each fixed-width element takes exactly its own bytes and keeps its value.
func packs[T packed](t *testing.T, xs ...T) {
	t.Helper()
	a := LocalArrayMake(int32(len(xs)), xs[0])
	p, ok := a.(*packedArray[T])
	if !ok || cap(p.slots) != len(xs) {
		t.Fatalf("%T is not packed: %T", xs[0], a)
	}
	for i, x := range xs {
		if i%2 == 0 {
			*LocalArraySlot[T](a, int32(i)) = x
		} else {
			LocalArrayStore(a, int32(i), x)
		}
	}
	for i, x := range xs {
		typed, boxed := LocalArrayRead[T](a, int32(i)), LocalArrayLoad(a, int32(i))
		if typed == nil || !sameBits(*typed, x) || !sameBits(boxed.(T), x) {
			t.Fatalf("element %d of %v: %v, %v", i, xs, typed, boxed)
		}
	}
	if list := LocalArrayToGo[T](LocalArrayFromList(LocalArrayToList(a))); len(list) != len(xs) || !sameBits(list[1], xs[1]) {
		t.Fatalf("list of %v is %v", xs, list)
	}
}

func sameBits[T packed](x, y T) bool {
	size := unsafe.Sizeof(x)
	return string(unsafe.Slice((*byte)(unsafe.Pointer(&x)), size)) == string(unsafe.Slice((*byte)(unsafe.Pointer(&y)), size))
}

func TestLocalArraysPackFixedWidthElements(t *testing.T) {
	packs(t, true, false)
	packs[int8](t, math.MinInt8, -1, math.MaxInt8)
	packs[int16](t, math.MinInt16, -1, math.MaxInt16)
	packs[int32](t, math.MinInt32, -1, math.MaxInt32)
	packs[int64](t, math.MinInt64, -1, math.MaxInt64)
	packs[uint8](t, 0, 128, math.MaxUint8)
	packs[uint16](t, 0, 1<<15, math.MaxUint16)
	packs[uint32](t, 0, 1<<31, math.MaxUint32)
	packs[uint64](t, 0, 1<<63, math.MaxUint64)
	packs(t, 0, NegZero32.(float32), NaN32.(float32), Inf32.(float32), math.SmallestNonzeroFloat32)
	packs(t, 0, NegZero.(float64), NaN.(float64), Inf.(float64), math.SmallestNonzeroFloat64)
}

func TestLocalArraysRefuseAnIndexOutside(t *testing.T) {
	a := LocalArrayMake(2, int32(7))
	for _, i := range []int32{-1, 2, math.MinInt32, math.MaxInt32} {
		if LocalArrayRead[int32](a, i) != nil {
			t.Fatalf("index %d", i)
		}
	}
}

// An element of another Go type moves the elements to Values, for every handle.
func TestLocalArraysHoldMixedElements(t *testing.T) {
	a := LocalArrayMake(3, int32(7))
	alias := a
	LocalArrayStore(alias, 1, "text")
	LocalArrayStore(alias, 2, int32(8))
	want := []Value{int32(7), "text", int32(8)}
	if LocalArrayLength(a) != 3 || !reflect.DeepEqual(LocalArrayToList(a), Value(want)) {
		t.Fatalf("mixed elements: %v", LocalArrayToList(a))
	}
	if got := LocalArrayToList(LocalArrayFromList(want)); !reflect.DeepEqual(got, Value(want)) {
		t.Fatalf("from a mixed list: %v", got)
	}
}

func TestPackedAccessDoesNotAllocate(t *testing.T) {
	a := LocalArrayMake(1000, float32(1.5))
	var sum float32
	if n := testing.AllocsPerRun(100, func() {
		for i := range int32(1000) {
			*LocalArraySlot[float32](a, i)++
			sum += *LocalArrayRead[float32](a, i)
		}
	}); n != 0 || sum == 0 {
		t.Fatalf("%v allocations", n)
	}
}
