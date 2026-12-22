package flickrt

import (
	"sync"
	"testing"
)

func TestOwnedArrayDisjointSplitConcurrentWriteAndRejoin(t *testing.T) {
	arr := OwnedArrayFromList([]Value{int32(10), int32(20), int32(30), int32(40), int32(50), int32(60)})
	origID := OwnedArrayBackingId(arr).([]Value)[0]

	parts := OwnedArraySplitAt(arr, int32(3)).([]Value)
	left, right := parts[0], parts[1]

	if !OwnedArraySameBacking(origID, OwnedArrayBackingId(left).([]Value)[0]).(bool) {
		t.Fatal("left split did not reuse original backing")
	}
	if !OwnedArraySameBacking(origID, OwnedArrayBackingId(right).([]Value)[0]).(bool) {
		t.Fatal("right split did not reuse original backing")
	}

	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		for i := int32(0); i < 3; i++ {
			v := OwnedArraySliceGet(left, i).(int32)
			OwnedArraySliceSet(left, i, v+1)
		}
	}()
	go func() {
		defer wg.Done()
		for i := int32(0); i < 3; i++ {
			v := OwnedArraySliceGet(right, i).(int32)
			OwnedArraySliceSet(right, i, v*2)
		}
	}()
	wg.Wait()

	// Reordered join fails with code 2 and preserves both halves.
	reord := OwnedArrayJoin(right, left).([]Value)
	if reord[0].(int32) != 2 {
		t.Fatalf("expected reordered code 2, got %v", reord[0])
	}

	// Unrelated backing fails with code 1.
	other := OwnedArrayMake(int32(2), int32(0))
	unrel := OwnedArrayJoin(left, other).([]Value)
	if unrel[0].(int32) != 1 {
		t.Fatalf("expected unrelated code 1, got %v", unrel[0])
	}

	// Valid adjacent join reuses exact backing.
	joined := OwnedArrayJoin(left, right).([]Value)
	if joined[0].(int32) != 0 {
		t.Fatalf("expected join ok (0), got %v", joined[0])
	}
	if !OwnedArraySameBacking(origID, OwnedArrayBackingId(joined[1]).([]Value)[0]).(bool) {
		t.Fatal("rejoined array did not reuse original backing")
	}

	got := List(OwnedArrayIntoList(joined[1]))
	want := []int32{11, 21, 31, 80, 100, 120}
	if len(got) != len(want) {
		t.Fatalf("length mismatch: got %v, want %v", got, want)
	}
	for i, w := range want {
		if got[i].(int32) != w {
			t.Fatalf("at %d: got %v, want %v", i, got[i], w)
		}
	}
}
