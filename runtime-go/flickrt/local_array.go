package flickrt

// A local array is a []Value its handles share: a write through one handle
// is seen through every other, and its length never changes.

// LocalArrayMake is n slots, each holding x; n is at least 0.
func LocalArrayMake(n, x Value) Value {
	out := make([]Value, n.(int32))
	for i := range out {
		out[i] = x
	}
	return out
}

// LocalArrayFromList is an array of the elements of xs, sharing no slot with it.
func LocalArrayFromList(xs Value) Value {
	src := List(xs)
	out := make([]Value, len(src))
	copy(out, src)
	return out
}

// LocalArrayToList is a list of the array's current elements, independent of
// later writes.
func LocalArrayToList(a Value) Value { return LocalArrayFromList(a) }
