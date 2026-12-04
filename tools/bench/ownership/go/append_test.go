// From runtime-go: go test ../tools/bench/ownership/go/append_test.go -bench BenchmarkAppend -benchmem -cpu=1
package ownership_test

import (
	"fmt"
	"testing"

	rt "flick.app/flickrt"
)

func ownedAppend(value int32, xs []int32) []int32 {
	return append(xs, value)
}

func buildAppendSeries(xs []int32, size int, add func(int32, []int32) []int32, fork bool) (left, right []int32) {
	left = xs
	prefix := size
	if fork {
		prefix = size/2 - 1
	}
	for i := 0; i < prefix; i++ {
		left = add(int32(i+1), left)
	}
	if !fork {
		return left, nil
	}

	// Both continuations need the same tail slot. One root keeps the backing
	// array; the first append to the other root must fork it.
	right = rt.ListAppendSlice(-int32(prefix+1), left)
	for i := prefix; i < size; i++ {
		left = add(int32(i+1), left)
	}
	for i := prefix + 1; i < size; i++ {
		right = add(-int32(i+1), right)
	}
	return left, right
}

func checkAppendSeries(t testing.TB, xs []int32, size, positivePrefix int) {
	t.Helper()
	if len(xs) != size {
		t.Fatalf("length %d, want %d", len(xs), size)
	}
	for i, value := range xs {
		want := int32(i + 1)
		if i >= positivePrefix {
			want = -want
		}
		if value != want {
			t.Fatalf("index %d: got %d, want %d", i, value, want)
		}
	}
}

func TestAppendOverlappingTail(t *testing.T) {
	const n = 8
	// Force spare capacity at the split so an unchecked append in both
	// branches would overwrite the other branch's first divergent element.
	left, right := buildAppendSeries(make([]int32, 0, n*2), n, ownedAppend, true)
	checkAppendSeries(t, left, n, n)
	checkAppendSeries(t, right, n, n/2-1)
}

func BenchmarkAppend(b *testing.B) {
	for _, size := range []int{256, 1024, 4096} {
		for _, mode := range []struct {
			name string
			add  func(int32, []int32) []int32
			fork bool
		}{
			{"persistent", rt.ListAppendSlice[int32], false}, {"owned", ownedAppend, false},
			{"shared-persistent", rt.ListAppendSlice[int32], true}, {"shared-owned", ownedAppend, true},
		} {
			b.Run(fmt.Sprintf("%d/%s", size, mode.name), func(b *testing.B) {
				var left, right []int32
				b.ReportAllocs()
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					left, right = buildAppendSeries(nil, size, mode.add, mode.fork)
				}
				b.StopTimer()
				checkAppendSeries(b, left, size, size)
				if mode.fork {
					checkAppendSeries(b, right, size, size/2-1)
				}
			})
		}
	}
}
