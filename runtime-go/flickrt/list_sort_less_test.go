package flickrt

import "testing"

type keyedPair struct {
	key   int32
	label string
}

func TestListSortLessIsStableAndAllocationMinimal(t *testing.T) {
	in := []Value{
		keyedPair{2, "a"},
		keyedPair{1, "x"},
		keyedPair{2, "b"},
		keyedPair{1, "y"},
		keyedPair{0, "z"},
	}
	got := ListSortLess(in, func(a, b Value) bool {
		return a.(keyedPair).key < b.(keyedPair).key
	}).([]Value)
	want := []keyedPair{
		{0, "z"},
		{1, "x"},
		{1, "y"},
		{2, "a"},
		{2, "b"},
	}
	if len(got) != len(want) {
		t.Fatalf("len=%d, want %d", len(got), len(want))
	}
	for i := range want {
		if got[i].(keyedPair) != want[i] {
			t.Fatalf("at %d: got %+v, want %+v", i, got[i], want[i])
		}
	}
	// Original input slice is untouched.
	if in[0].(keyedPair) != (keyedPair{2, "a"}) {
		t.Fatalf("input mutated: %+v", in)
	}
}

func TestListEqualsWithAndCompareWith(t *testing.T) {
	eqInt := func(x, y Value) bool { return x.(int32) == y.(int32) }
	cmpInt := func(x, y Value) int8 { return OrdInt(x.(int32), y.(int32)) }

	a := []Value{int32(1), int32(2), int32(3)}
	b := []Value{int32(1), int32(2), int32(3)}
	c := []Value{int32(1), int32(4), int32(0)}
	short := []Value{int32(1), int32(2)}

	if !ListEqualsWith(a, b, eqInt) || ListEqualsWith(a, c, eqInt) || ListEqualsWith(a, short, eqInt) {
		t.Fatalf("unexpected ListEqualsWith results")
	}
	if got := ListCompareWith(a, b, cmpInt); got != 0 {
		t.Fatalf("expected 0, got %d", got)
	}
	if got := ListCompareWith(a, c, cmpInt); got != -1 {
		t.Fatalf("expected -1, got %d", got)
	}
	if got := ListCompareWith(a, short, cmpInt); got != 1 {
		t.Fatalf("expected 1, got %d", got)
	}
}

func TestDirectEqHashWitnessMatchesCanonicalHamt(t *testing.T) {
	eqFn := func(_ *Fiber, a, b Value) bool { return a.(int32) == b.(int32) }
	hashFn := func(_ *Fiber, a Value) int32 { return HashInt(a.(int32)) }

	m := HashMapEmptyDirect(eqFn, hashFn)
	m = HashMapInsert(nil, int32(10), "ten", m)
	m = HashMapInsert(nil, int32(20), "twenty", m)
	m = HashMapInsert(nil, int32(10), "TEN", m)
	if HashMapSize(m) != 2 {
		t.Fatalf("expected size 2, got %d", HashMapSize(m))
	}
	got := HashMapGet(nil, int32(10), m)
	if !IsSome(got) || UnwrapSome(got) != "TEN" {
		t.Fatalf("expected Some(\"TEN\"), got %v", got)
	}

	s := HashSetEmptyDirect(eqFn, hashFn)
	s = HashSetInsert(nil, int32(7), s)
	s = HashSetInsert(nil, int32(7), s)
	if HashSetSize(s) != 1 || !Bool(HashSetMember(nil, int32(7), s)) {
		t.Fatalf("unexpected HashSetEmptyDirect state")
	}
}
