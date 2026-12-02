package flickrt

import (
	"slices"
	"testing"
)

func testStepInt(fb *Fiber, x int32) int32 {
	_ = fb
	return x*2 + 1
}

func TestListMapSliceSingleAlloc(t *testing.T) {
	xs := ListRangeSlice(0, 1000)
	var sink []int32
	allocs := testing.AllocsPerRun(100, func() {
		sink = ListMapSlice(nil, xs, testStepInt)
	})
	if len(sink) != 1000 || sink[0] != 1 || sink[999] != 1999 {
		t.Fatalf("unexpected mapped slice: len=%d first=%d last=%d", len(sink), sink[0], sink[999])
	}
	if allocs != 1 {
		t.Fatalf("expected exactly 1 allocation for 1000-element ListMapSlice, got %v", allocs)
	}
}

func TestTailLoopOverTypedSliceZeroAllocs(t *testing.T) {
	xs := ListRangeSlice(0, 1000)
	var total int32
	allocs := testing.AllocsPerRun(100, func() {
		acc := int32(0)
		cur := xs
		for len(cur) > 0 {
			acc += cur[0]
			cur = cur[1:]
		}
		total = acc
	})
	if total != 499500 {
		t.Fatalf("unexpected sum: %d", total)
	}
	if allocs != 0 {
		t.Fatalf("expected 0 allocations for tail traversal over []int32, got %v", allocs)
	}
}

func TestOptSliceDistinguishesNoneFromSomeEmpty(t *testing.T) {
	none := Opt[[]int32]{}
	someEmpty := Opt[[]int32]{Val: []int32{}, Ok: true}
	someNil := Opt[[]int32]{Val: nil, Ok: true}
	someVals := Opt[[]int32]{Val: []int32{1, 2}, Ok: true}

	if EqOpt(none, someEmpty, EqListComparable[int32]) {
		t.Fatal("None must not equal Some []")
	}
	if !EqOpt(someEmpty, someNil, EqListComparable[int32]) {
		t.Fatal("Some [] and Some nil-slice both represent the empty list and must be equal")
	}
	boxedNone := BoxOpt(none, BoxListInt)
	boxedEmpty := BoxOpt(someEmpty, BoxListInt)
	boxedNil := BoxOpt(someNil, BoxListInt)
	boxedVals := BoxOpt(someVals, BoxListInt)

	if Equals(boxedNone, boxedEmpty) {
		t.Fatal("boxed None must not equal boxed Some []")
	}
	if !Equals(boxedEmpty, boxedNil) {
		t.Fatal("boxed Some [] and boxed Some nil must both equal Some([]Value{})")
	}
	rtNone := UnboxOpt(boxedNone, AsListInt)
	rtEmpty := UnboxOpt(boxedEmpty, AsListInt)
	rtVals := UnboxOpt(boxedVals, AsListInt)
	if rtNone.Ok {
		t.Fatal("round-tripped None must have Ok=false")
	}
	if !rtEmpty.Ok || len(rtEmpty.Val) != 0 {
		t.Fatalf("round-tripped Some [] must have Ok=true and len=0, got %+v", rtEmpty)
	}
	if !rtVals.Ok || !slices.Equal(rtVals.Val, []int32{1, 2}) {
		t.Fatalf("round-tripped Some [1, 2] mismatch: %+v", rtVals)
	}

	// ListTailSlice on 1-element list returns Some [], while on [] returns None.
	tailOne := ListTailSlice([]int32{42})
	tailEmpty := ListTailSlice([]int32{})
	if !tailOne.Ok || len(tailOne.Val) != 0 {
		t.Fatalf("tail [42] must be Some [], got %+v", tailOne)
	}
	if tailEmpty.Ok {
		t.Fatalf("tail [] must be None, got %+v", tailEmpty)
	}
}

func TestSliceViewsCapCapacityPreventingAliasing(t *testing.T) {
	orig := []int32{10, 20, 30, 40}
	taken := ListTakeSlice(2, orig)
	extended := append(taken, 99)
	if orig[2] != 30 {
		t.Fatalf("append on ListTakeSlice mutated original backing array: orig=%v extended=%v", orig, extended)
	}

	sliced := ListSliceRange(1, 3, orig)
	_ = append(sliced, 88)
	if orig[3] != 40 {
		t.Fatalf("append on ListSliceRange mutated original backing array: orig=%v", orig)
	}

	inited := ListInitSlice(orig)
	_ = append(inited.Val, 77)
	if orig[3] != 40 {
		t.Fatalf("append on ListInitSlice mutated original backing array: orig=%v", orig)
	}
}

func TestListSortSliceIsStableAndNonMutating(t *testing.T) {
	type item struct {
		key   int32
		label string
	}
	in := []item{
		{2, "a"},
		{1, "b"},
		{2, "c"},
		{1, "d"},
		{2, "e"},
		{1, "f"},
	}
	snap := slices.Clone(in)
	sorted := ListSortSlice(in, func(a, b item) int {
		return int(OrdInt(a.key, b.key))
	})
	if !slices.Equal(in, snap) {
		t.Fatalf("ListSortSlice mutated input: %v", in)
	}
	want := []item{
		{1, "b"},
		{1, "d"},
		{1, "f"},
		{2, "a"},
		{2, "c"},
		{2, "e"},
	}
	if !slices.Equal(sorted, want) {
		t.Fatalf("ListSortSlice broke stability: got %v, want %v", sorted, want)
	}
}

func TestTypedListOpsMatchErasedRuntime(t *testing.T) {
	xs := []int32{3, 1, 4, 1, 5}
	ys := []int32{3, 1, 4, 2}
	bxs := BoxListInt(xs)
	bys := BoxListInt(ys)

	erasedShow := ListShow(nil, Fn(func(_ *Fiber, v Value) Value { return ShowInt(v.(int32)) }), bxs).(string)
	if ShowList(xs, ShowInt) != erasedShow {
		t.Fatalf("ShowList mismatch: %q vs %q", ShowList(xs, ShowInt), erasedShow)
	}
	erasedHash := ListHash(nil, Fn(func(_ *Fiber, v Value) Value { return HashInt(v.(int32)) }), bxs)
	if HashList(xs, HashInt) != erasedHash {
		t.Fatalf("HashList mismatch: %d vs %d", HashList(xs, HashInt), erasedHash)
	}
	erasedCmp := ListCompareWith(bxs, bys, func(a, b Value) int8 { return OrdInt(a.(int32), b.(int32)) })
	if CmpList(xs, ys, OrdInt) != -1 || CmpList(xs, ys, OrdInt) != erasedCmp {
		t.Fatalf("CmpList mismatch: %d vs %d", CmpList(xs, ys, OrdInt), erasedCmp)
	}
	sorted := ListSortOrdered(xs)
	if !slices.Equal(sorted, []int32{1, 1, 3, 4, 5}) || !slices.Equal(xs, []int32{3, 1, 4, 1, 5}) {
		t.Fatalf("ListSortOrdered mismatch: sorted=%v xs=%v", sorted, xs)
	}
}
