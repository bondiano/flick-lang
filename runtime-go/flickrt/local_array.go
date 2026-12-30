package flickrt

import "slices"

// A local array is storage its handles share: a write through one handle is
// seen through every other, and its length never changes. The storage itself
// says how it holds the elements, so code that knows their type and code that
// does not agree on it. Fixed-width numbers and Bool are packed in a slice of
// their own Go type; every other element is a Value.

// packed is the element types a slice holds without boxing them.
type packed interface {
	bool | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64 | float32 | float64
}

type localArray interface {
	length() int
	at(i int) Value
	put(i int, x Value)
	list() []Value
	// holding is an array of the elements of xs, packed as this one is when
	// each of them can be.
	holding(xs []Value) Value
}

type valueArray struct{ slots []Value }

func (a *valueArray) length() int            { return len(a.slots) }
func (a *valueArray) at(i int) Value         { return a.slots[i] }
func (a *valueArray) put(i int, x Value)     { a.slots[i] = x }
func (a *valueArray) list() []Value          { return slices.Clone(a.slots) }
func (*valueArray) holding(xs []Value) Value { return &valueArray{slices.Clone(xs)} }

// packedArray holds its elements in slots until one of another Go type is
// stored, which an array of Unknown allows. From then on they are in mixed,
// and slots is empty.
type packedArray[T packed] struct {
	slots []T
	mixed []Value
}

func (a *packedArray[T]) length() int { return len(a.slots) + len(a.mixed) }

func (a *packedArray[T]) at(i int) Value {
	if a.mixed != nil {
		return a.mixed[i]
	}
	return a.slots[i]
}

func (a *packedArray[T]) put(i int, x Value) {
	if a.mixed == nil {
		if v, ok := x.(T); ok {
			a.slots[i] = v
			return
		}
		a.mixed, a.slots = a.list(), nil
	}
	a.mixed[i] = x
}

func (a *packedArray[T]) list() []Value {
	if a.mixed != nil {
		return slices.Clone(a.mixed)
	}
	return BoxListDirect(a.slots).([]Value)
}

func (*packedArray[T]) holding(xs []Value) Value {
	slots := make([]T, len(xs))
	for i, x := range xs {
		v, ok := x.(T)
		if !ok {
			return (*valueArray)(nil).holding(xs)
		}
		slots[i] = v
	}
	return &packedArray[T]{slots: slots}
}

func packedOf[T packed](n int32, x T) Value {
	slots := make([]T, n)
	for i := range slots {
		slots[i] = x
	}
	return &packedArray[T]{slots: slots}
}

// LocalArrayMake is n slots, each holding x; n is at least 0.
func LocalArrayMake(n int32, x Value) Value {
	switch x := x.(type) {
	case bool:
		return packedOf(n, x)
	case int8:
		return packedOf(n, x)
	case int16:
		return packedOf(n, x)
	case int32:
		return packedOf(n, x)
	case int64:
		return packedOf(n, x)
	case uint8:
		return packedOf(n, x)
	case uint16:
		return packedOf(n, x)
	case uint32:
		return packedOf(n, x)
	case uint64:
		return packedOf(n, x)
	case float32:
		return packedOf(n, x)
	case float64:
		return packedOf(n, x)
	}
	slots := make([]Value, n)
	for i := range slots {
		slots[i] = x
	}
	return &valueArray{slots}
}

// LocalArrayFromList is an array of the elements of xs, sharing no slot with it.
func LocalArrayFromList(xs Value) Value {
	src := List(xs)
	if len(src) == 0 {
		return &valueArray{}
	}
	return LocalArrayMake(0, src[0]).(localArray).holding(src)
}

// LocalArrayToList is a list of the array's current elements, independent of
// later writes.
func LocalArrayToList(a Value) Value { return a.(localArray).list() }

func LocalArrayLength(a Value) int32 { return int32(a.(localArray).length()) }

// LocalArrayLoad is the element at an index the caller has checked.
func LocalArrayLoad(a Value, index int32) Value { return a.(localArray).at(int(index)) }

// LocalArrayStore replaces the element at an index the caller has checked.
func LocalArrayStore(a Value, index int32, x Value) { a.(localArray).put(int(index), x) }

// The functions below are for code that knows the element type. Such an array
// is packed as T, or it was made without elements from code that did not know.

// LocalArraySlot is where the array holds the element at index, or nil outside
// the array. A caller that gets nil goes on with the function for any array.
func LocalArraySlot[T packed](a Value, index int32) *T {
	if p, ok := a.(*packedArray[T]); ok && uint(index) < uint(len(p.slots)) {
		return &p.slots[index]
	}
	return nil
}

// LocalArrayOutside checks that LocalArraySlot gave nil because of the index.
func LocalArrayOutside(a Value, index int32) {
	if index >= 0 && index < LocalArrayLength(a) {
		panic(Defect{"a local array holds elements of another type"})
	}
}

// LocalArrayRead is LocalArraySlot for a caller to which nil means None.
func LocalArrayRead[T packed](a Value, index int32) *T {
	slot := LocalArraySlot[T](a, index)
	if slot == nil {
		LocalArrayOutside(a, index)
	}
	return slot
}

// LocalArrayFromGo is LocalArrayFromList for a typed list.
func LocalArrayFromGo[T packed](xs []T) Value { return &packedArray[T]{slots: slices.Clone(xs)} }

// LocalArrayToGo is LocalArrayToList into a typed list.
func LocalArrayToGo[T packed](a Value) []T {
	if p, ok := a.(*packedArray[T]); ok && p.mixed == nil {
		return slices.Clone(p.slots)
	}
	return AsListCast[T](LocalArrayToList(a))
}
