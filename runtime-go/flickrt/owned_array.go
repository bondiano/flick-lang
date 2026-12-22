package flickrt

// Exclusive owned contiguous array ranges with zero-copy consuming split and
// checked provenance rejoin (`#1305`).
//
// Disjoint OwnedArray slices over the same backing write to disjoint indices
// of backing.slots, which Go's memory model and race detector treat as
// independent variables.

type ownedArrayBacking struct {
	slots []Value
}

// OwnedArray represents a half-open range [start, end) of an owned backing.
type OwnedArray struct {
	backing *ownedArrayBacking
	start   int32
	end     int32
}

func OwnedArrayMake(n, item Value) Value {
	length := n.(int32)
	if length < 0 {
		length = 0
	}
	slots := make([]Value, length)
	for i := range slots {
		slots[i] = item
	}
	return &OwnedArray{backing: &ownedArrayBacking{slots: slots}, start: 0, end: length}
}

func OwnedArrayFromList(xs Value) Value {
	src := List(xs)
	slots := make([]Value, len(src))
	copy(slots, src)
	return &OwnedArray{
		backing: &ownedArrayBacking{slots: slots},
		start:   0,
		end:     int32(len(slots)),
	}
}

func OwnedArrayLength(arr Value) Value {
	a := arr.(*OwnedArray)
	return []Value{a.end - a.start, a}
}

func OwnedArrayRange(arr Value) Value {
	a := arr.(*OwnedArray)
	return []Value{[]Value{a.start, a.end}, a}
}

func OwnedArrayBackingId(arr Value) Value {
	a := arr.(*OwnedArray)
	return []Value{a.backing, a}
}

func OwnedArraySameBacking(a, b Value) Value {
	return a.(*ownedArrayBacking) == b.(*ownedArrayBacking)
}

func OwnedArrayGet(arr, index Value) Value {
	a := arr.(*OwnedArray)
	i := index.(int32)
	return []Value{a.backing.slots[a.start+i], a}
}

func OwnedArraySet(arr, index, item Value) Value {
	a := arr.(*OwnedArray)
	i := index.(int32)
	a.backing.slots[a.start+i] = item
	return a
}

func OwnedArraySwap(arr, index, item Value) Value {
	a := arr.(*OwnedArray)
	i := index.(int32)
	slot := a.start + i
	prev := a.backing.slots[slot]
	a.backing.slots[slot] = item
	return []Value{prev, a}
}

func OwnedArraySplitAt(arr, mid Value) Value {
	a := arr.(*OwnedArray)
	cut := a.start + mid.(int32)
	left := &OwnedArray{backing: a.backing, start: a.start, end: cut}
	right := &OwnedArray{backing: a.backing, start: cut, end: a.end}
	return []Value{left, right}
}

func OwnedArrayJoin(leftVal, rightVal Value) Value {
	left := leftVal.(*OwnedArray)
	right := rightVal.(*OwnedArray)
	if left.backing != right.backing {
		return []Value{int32(1), left, right}
	}
	if left.end == right.start {
		joined := &OwnedArray{backing: left.backing, start: left.start, end: right.end}
		return []Value{int32(0), joined, right}
	}
	if right.end == left.start {
		return []Value{int32(2), left, right}
	}
	if left.start < right.end && right.start < left.end {
		return []Value{int32(3), left, right}
	}
	return []Value{int32(4), left, right}
}

func OwnedArrayIntoList(arr Value) Value {
	a := arr.(*OwnedArray)
	out := make([]Value, a.end-a.start)
	copy(out, a.backing.slots[a.start:a.end])
	return out
}

func OwnedArrayAsSlice(arr Value) Value {
	return []Value{arr, arr}
}

func OwnedArraySliceLength(s Value) Value {
	a := s.(*OwnedArray)
	return a.end - a.start
}

func OwnedArraySliceOffset(s Value) Value {
	return s.(*OwnedArray).start
}

func OwnedArraySliceBackingId(s Value) Value {
	return s.(*OwnedArray).backing
}

func OwnedArraySliceGet(s, index Value) Value {
	a := s.(*OwnedArray)
	return a.backing.slots[a.start+index.(int32)]
}

func OwnedArraySliceSet(s, index, item Value) Value {
	a := s.(*OwnedArray)
	a.backing.slots[a.start+index.(int32)] = item
	return Unit
}

func OwnedArraySliceSwap(s, index, item Value) Value {
	a := s.(*OwnedArray)
	slot := a.start + index.(int32)
	prev := a.backing.slots[slot]
	a.backing.slots[slot] = item
	return prev
}

func OwnedArraySliceToList(s Value) Value {
	return OwnedArrayIntoList(s)
}
