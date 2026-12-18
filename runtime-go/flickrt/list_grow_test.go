package flickrt

import (
	"cmp"
	"runtime/debug"
	"slices"
	"sync"
	"testing"
	"time"
)

func buildListAppendTyped(n int32) []int32 {
	acc := []int32{}
	for i := int32(0); i < n; i++ {
		acc = ListAppendSlice(i, acc)
	}
	return acc
}

func buildListConcatTyped(n int32, items [16][]int32) []int32 {
	acc := []int32{}
	for i := int32(0); i < n; i++ {
		acc = ListConcatSlice(acc, items[i&15])
	}
	return acc
}

func buildListConcatErased(n int32, items [16][]Value) []Value {
	var acc Value = []Value{}
	for i := int32(0); i < n; i++ {
		acc = ListConcat(acc, items[i&15])
	}
	return List(acc)
}

// minDurationPairWith warms up fn1 and fn2 with a discarded pair, then runs
// `runs` alternating pairs through `measure` and returns the smallest positive
// reading for each along with their ratio (or ok=false if either side produced
// no positive reading).
func minDurationPairWith(measure func(func()) time.Duration, runs int, fn1, fn2 func()) (best1, best2 time.Duration, ratio float64, ok bool) {
	_ = measure(fn1)
	_ = measure(fn2)
	for range runs {
		if d1 := measure(fn1); d1 > 0 && (best1 == 0 || d1 < best1) {
			best1 = d1
		}
		if d2 := measure(fn2); d2 > 0 && (best2 == 0 || d2 < best2) {
			best2 = d2
		}
	}
	if best1 <= 0 || best2 <= 0 {
		return best1, best2, 0, false
	}
	return best1, best2, float64(best2) / float64(best1), true
}

// Within a batch the minima avoid GC and scheduling stalls. Take the median
// of five batch ratios so a single unusually fast reading of either size
// cannot determine the result. Keep the timings from the selected batch.
func medianBatchRatio(measure func(func()) time.Duration, runs int, fn1, fn2 func()) (time.Duration, time.Duration, float64, bool) {
	type batch struct {
		small, large time.Duration
		ratio        float64
	}
	var batches [5]batch
	for i := range batches {
		small, large, ratio, ok := minDurationPairWith(measure, runs, fn1, fn2)
		if !ok {
			return small, large, 0, false
		}
		batches[i] = batch{small, large, ratio}
	}
	slices.SortFunc(batches[:], func(a, b batch) int { return cmp.Compare(a.ratio, b.ratio) })
	mid := batches[len(batches)/2]
	return mid.small, mid.large, mid.ratio, true
}

// Use per-thread CPU time on Linux, per-thread CPU cycles on Windows, and
// monotonic wall time elsewhere.
func minDurationPair(t *testing.T, runs int, fn1, fn2 func()) (time.Duration, time.Duration, float64) {
	t.Helper()
	var (
		best1, best2 time.Duration
		ratio        float64
		ok           bool
	)
	withThreadTimer(func(measure func(func()) time.Duration) {
		best1, best2, ratio, ok = medianBatchRatio(measure, runs, fn1, fn2)
	})
	if !ok {
		t.Fatalf("minDurationPair: no positive duration samples (best1=%v, best2=%v)", best1, best2)
	}
	return best1, best2, ratio
}

func TestMinDurationPairGuards(t *testing.T) {
	// Warmup readings and non-positive readings must not skew the ratio or
	// divide by zero.
	samples := []time.Duration{
		10 * time.Nanosecond, 999 * time.Nanosecond, // discarded warmup pair
		0, 0, // ignored zero readings
		-5 * time.Nanosecond, 400 * time.Nanosecond, // ignored negative + valid
		200 * time.Nanosecond, 380 * time.Nanosecond,
		220 * time.Nanosecond, 0,
	}
	idx := 0
	b1, b2, ratio, ok := minDurationPairWith(func(fn func()) time.Duration {
		fn()
		d := samples[idx]
		idx++
		return d
	}, 4, func() {}, func() {})
	if !ok || b1 != 200*time.Nanosecond || b2 != 380*time.Nanosecond || ratio != 1.9 {
		t.Fatalf("minDurationPairWith got (%v, %v, %.2f, %v), want (200ns, 380ns, 1.90, true)", b1, b2, ratio, ok)
	}

	// All-zero readings on either side must report ok=false rather than
	// dividing by zero or returning a misleading sentinel ratio.
	if _, _, _, ok := minDurationPairWith(func(func()) time.Duration { return 0 }, 3, func() {}, func() {}); ok {
		t.Fatalf("minDurationPairWith unexpectedly succeeded on all-zero readings")
	}
	call := 0
	if _, _, _, ok := minDurationPairWith(func(func()) time.Duration {
		call++
		if call%2 == 1 {
			return 0
		}
		return 100 * time.Nanosecond
	}, 3, func() {}, func() {}); ok {
		t.Fatalf("minDurationPairWith unexpectedly succeeded when fn1 had only zero readings")
	}

	// The active platform thread timer must yield a strictly positive reading
	// for real work.
	var got time.Duration
	withThreadTimer(func(measure func(func()) time.Duration) {
		for range 10 {
			if d := measure(func() { _ = buildListAppendTyped(50_000) }); d > 0 {
				got = d
				break
			}
		}
	})
	if got <= 0 {
		t.Fatalf("withThreadTimer returned non-positive reading: %v", got)
	}
}

func TestDurationPairOutliers(t *testing.T) {
	// Inject one fast reading immediately after the first warmup pair.
	// It must neither manufacture a regression nor hide a real one.
	for _, tc := range []struct {
		name          string
		first, steady [2]time.Duration
		want          float64
	}{
		{"linear", [2]time.Duration{50, 200}, [2]time.Duration{100, 200}, 2},
		{"superlinear", [2]time.Duration{100, 100}, [2]time.Duration{100, 300}, 3},
	} {
		t.Run(tc.name, func(t *testing.T) {
			calls := 0
			measure := func(func()) time.Duration {
				pair, side := calls/2, calls%2
				calls++
				if pair == 1 {
					return tc.first[side]
				}
				return tc.steady[side]
			}
			small, large, ratio, ok := medianBatchRatio(measure, 15, func() {}, func() {})
			if !ok || ratio != tc.want || small != tc.steady[0] || large != tc.steady[1] {
				t.Fatalf("got (%v, %v, %.2f, %v), want a %.2fx batch", small, large, ratio, ok, tc.want)
			}
		})
	}
}

func TestListAppendLinearScaling(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping 200k linear-scaling test in -short mode")
	}
	// Match Flick's Go runtime startup GC target (`platform.go: debug.SetGCPercent(400)`)
	// so the 200k erased-slice run does not cross a cold 4 MB GOGC=100 pacer threshold
	// that 100k slips under.
	defer debug.SetGCPercent(debug.SetGCPercent(400))

	const n1 = 100_000
	const n2 = 200_000

	// Check correctness on 100k and 200k typed single-element append (`acc ++ [x]`).
	got1 := buildListAppendTyped(n1)
	if len(got1) != n1 || got1[0] != 0 || got1[n1-1] != n1-1 {
		t.Fatalf("buildListAppendTyped(%d) bad result: len=%d", n1, len(got1))
	}
	got2 := buildListAppendTyped(n2)
	if len(got2) != n2 || got2[0] != 0 || got2[n2-1] != n2-1 {
		t.Fatalf("buildListAppendTyped(%d) bad result: len=%d", n2, len(got2))
	}

	// Deterministic O(n) allocation check: 200k appends must stay well under
	// 2.5x the bytes of 100k appends and keep O(log n) slice allocations.
	b1, a1 := allocStatsPerRun(3, func() { _ = buildListAppendTyped(n1) })
	b2, a2 := allocStatsPerRun(3, func() { _ = buildListAppendTyped(n2) })
	t.Logf("ListAppendSlice allocs: 100k=%.0f B (%.0f allocs), 200k=%.0f B (%.0f allocs)", b1, a1, b2, a2)
	if b2 >= 2.5*b1 || a2 > 100 {
		t.Fatalf("ListAppendSlice allocation scaling not linear: 100k=%.0f B (%.0f), 200k=%.0f B (%.0f)", b1, a1, b2, a2)
	}

	t1, t2, ratio := minDurationPair(t, 15, func() { _ = buildListAppendTyped(n1) }, func() { _ = buildListAppendTyped(n2) })
	t.Logf("ListAppendSlice: 100k=%v 200k=%v ratio=%.2fx", t1, t2, ratio)
	if ratio >= 2.5 {
		t.Fatalf("ListAppendSlice scaled super-linearly: 100k=%v 200k=%v ratio=%.2fx (want < 2.5x)", t1, t2, ratio)
	}

	// Also verify typed ListConcatSlice and erased ListConcat scale linearly
	// in both allocations and wall time (using a small ring of singleton slices
	// so the test harness itself does not hold 200k live heap slices).
	var typedSingletons [16][]int32
	var erasedSingletons [16][]Value
	for i := int32(0); i < 16; i++ {
		typedSingletons[i] = []int32{i}
		erasedSingletons[i] = []Value{i}
	}

	cb1, ca1 := allocStatsPerRun(3, func() { _ = buildListConcatTyped(n1, typedSingletons) })
	cb2, ca2 := allocStatsPerRun(3, func() { _ = buildListConcatTyped(n2, typedSingletons) })
	t.Logf("ListConcatSlice allocs: 100k=%.0f B (%.0f allocs), 200k=%.0f B (%.0f allocs)", cb1, ca1, cb2, ca2)
	if cb2 >= 2.5*cb1 || ca2 > 100 {
		t.Fatalf("ListConcatSlice allocation scaling not linear: 100k=%.0f B (%.0f), 200k=%.0f B (%.0f)", cb1, ca1, cb2, ca2)
	}

	ct1, ct2, cratio := minDurationPair(t, 15, func() { _ = buildListConcatTyped(n1, typedSingletons) }, func() { _ = buildListConcatTyped(n2, typedSingletons) })
	t.Logf("ListConcatSlice: 100k=%v 200k=%v ratio=%.2fx", ct1, ct2, cratio)
	if cratio >= 2.5 {
		t.Fatalf("ListConcatSlice scaled super-linearly: 100k=%v 200k=%v ratio=%.2fx (want < 2.5x)", ct1, ct2, cratio)
	}

	eb1, ea1 := allocStatsPerRun(3, func() { _ = buildListConcatErased(n1, erasedSingletons) })
	eb2, ea2 := allocStatsPerRun(3, func() { _ = buildListConcatErased(n2, erasedSingletons) })
	t.Logf("ListConcat(erased) allocs: 100k=%.0f B (%.0f allocs), 200k=%.0f B (%.0f allocs)", eb1, ea1, eb2, ea2)
	// Returning `[]Value` as `Value` (`any`) boxes one 24-byte slice header per step,
	// so total allocations are `n + O(log n)` and bytes scale 2.0x linearly.
	if eb2 >= 2.5*eb1 || ea2 >= 2.5*ea1 || ea2 > float64(n2)+100 {
		t.Fatalf("ListConcat allocation scaling not linear: 100k=%.0f B (%.0f), 200k=%.0f B (%.0f)", eb1, ea1, eb2, ea2)
	}

	et1, et2, eratio := minDurationPair(t, 15, func() { _ = buildListConcatErased(n1, erasedSingletons) }, func() { _ = buildListConcatErased(n2, erasedSingletons) })
	t.Logf("ListConcat(erased): 100k=%v 200k=%v ratio=%.2fx", et1, et2, eratio)
	if eratio >= 2.5 {
		t.Fatalf("ListConcat scaled super-linearly: 100k=%v 200k=%v ratio=%.2fx (want < 2.5x)", et1, et2, eratio)
	}
}

func TestListAppendPersistenceAndBranching(t *testing.T) {
	// Build a base list large enough to live in the spare-room table.
	base := buildListAppendTyped(32)
	wantBase := slices.Clone(base)

	// Two branches appending to the exact same base list must keep independent elements.
	left := ListAppendSlice(int32(1000), base)
	right := ListAppendSlice(int32(2000), base)
	concatBranch := ListConcatSlice(base, []int32{3000, 3001, 3002})

	for i := int32(1); i < 64; i++ {
		left = ListAppendSlice(1000+i, left)
		right = ListAppendSlice(2000+i, right)
		concatBranch = ListConcatSlice(concatBranch, []int32{3000 + i + 2})
	}

	if !slices.Equal(base, wantBase) {
		t.Fatalf("base mutated: got %v, want %v", base, wantBase)
	}
	for i := int32(0); i < 32; i++ {
		if left[i] != i || right[i] != i || concatBranch[i] != i {
			t.Fatalf("prefix mismatch at %d", i)
		}
	}
	for i := int32(0); i < 64; i++ {
		if left[32+i] != 1000+i {
			t.Fatalf("left[%d] = %d, want %d", 32+i, left[32+i], 1000+i)
		}
		if right[32+i] != 2000+i {
			t.Fatalf("right[%d] = %d, want %d", 32+i, right[32+i], 2000+i)
		}
	}
	if concatBranch[32] != 3000 || concatBranch[33] != 3001 || concatBranch[34] != 3002 {
		t.Fatalf("concatBranch prefix mismatch: %v", concatBranch[32:35])
	}

	// Prefix/tail slices of a tracked list must never corrupt the original or each other.
	prefix := ListTakeSlice(16, base)
	tail := ListDropSlice(16, base)
	prefixExt := ListAppendSlice(int32(999), prefix)
	tailExt := ListAppendSlice(int32(888), tail)
	if !slices.Equal(base, wantBase) {
		t.Fatalf("base mutated after slicing and appending: %v", base)
	}
	if prefixExt[16] != 999 || len(prefixExt) != 17 {
		t.Fatalf("prefixExt mismatch: %v", prefixExt)
	}
	if tailExt[16] != 888 || len(tailExt) != 17 {
		t.Fatalf("tailExt mismatch: %v", tailExt)
	}

	// Go `append` on returned list must never alias spare room (capacity is capped).
	_ = append(left, int32(-1))
	left2 := ListAppendSlice(int32(7777), left)
	if left2[len(left2)-1] != 7777 {
		t.Fatalf("left2 corrupted after raw Go append: %v", left2[len(left2)-1])
	}

	// Self-concatenation `xs ++ xs` must preserve elements.
	doubled := ListConcatSlice(base, base)
	if len(doubled) != 64 || !slices.Equal(doubled[:32], wantBase) || !slices.Equal(doubled[32:], wantBase) {
		t.Fatalf("self-concat corrupted: len=%d", len(doubled))
	}

	// Erased ListConcat and ArrayAppend branching persistence.
	var ebase Value = []Value{}
	for i := int32(0); i < 32; i++ {
		ebase = ListConcat(ebase, []Value{i})
	}
	ebaseSnap := slices.Clone(List(ebase))
	eLeft := ArrayAppend(int32(111), ebase)
	eRight := ArrayAppend(int32(222), ebase)
	ePrefix := ListTake(10, ebase)
	ePrefixExt := ListConcat(ePrefix, []Value{int32(333)})
	if !Equals(ebase, ebaseSnap) {
		t.Fatalf("erased base mutated")
	}
	if List(eLeft)[32] != int32(111) || List(eRight)[32] != int32(222) {
		t.Fatalf("erased branches mismatch: left=%v right=%v", List(eLeft)[32], List(eRight)[32])
	}
	if List(ePrefixExt)[10] != int32(333) || List(ebase)[10] != int32(10) {
		t.Fatalf("erased prefix append corrupted base")
	}

	// Zero-sized element lists (`[]UnitType`) must never collide on runtime.zerobase.
	units := []UnitType{}
	for range 32 {
		units = ListAppendSlice(UnitType{}, units)
	}
	u1 := ListAppendSlice(UnitType{}, units)
	u2 := ListConcatSlice(units, []UnitType{{}, {}})
	if len(units) != 32 || len(u1) != 33 || len(u2) != 34 {
		t.Fatalf("zero-sized list lengths bad: %d %d %d", len(units), len(u1), len(u2))
	}
}

func TestListAppendConcurrentRaceFree(t *testing.T) {
	// Exercise concurrent goroutines appending to the exact same shared list
	// under `go test -race` for typed ListAppendSlice, ListConcatSlice, and erased ListConcat.
	const rounds = 200
	const workers = 4
	const steps = 64

	for round := range rounds {
		base := buildListAppendTyped(24)
		wantBase := slices.Clone(base)

		var wg sync.WaitGroup
		results := make([][]int32, workers)
		wg.Add(workers)
		for w := range workers {
			go func(id int) {
				defer wg.Done()
				cur := base
				tag := int32((round+1)*10000 + id*1000)
				for s := int32(0); s < steps; s++ {
					if id%2 == 0 {
						cur = ListAppendSlice(tag+s, cur)
					} else {
						cur = ListConcatSlice(cur, []int32{tag + s})
					}
				}
				results[id] = cur
			}(w)
		}
		wg.Wait()

		if !slices.Equal(base, wantBase) {
			t.Fatalf("round %d: base mutated concurrently", round)
		}
		for w := range workers {
			got := results[w]
			if len(got) != 24+steps {
				t.Fatalf("round %d worker %d: len=%d want %d", round, w, len(got), 24+steps)
			}
			if !slices.Equal(got[:24], wantBase) {
				t.Fatalf("round %d worker %d: prefix corrupted", round, w)
			}
			tag := int32((round+1)*10000 + w*1000)
			for s := int32(0); s < steps; s++ {
				if got[24+s] != tag+s {
					t.Fatalf("round %d worker %d idx %d: got %d want %d", round, w, 24+s, got[24+s], tag+s)
				}
			}
		}
	}

	// Same concurrent race test on erased `ListConcat` + real Flick fibers via ParallelPair.
	var ebase Value = []Value{}
	for i := int32(0); i < 24; i++ {
		ebase = ListConcat(ebase, []Value{i})
	}
	ebaseSnap := slices.Clone(List(ebase))

	for round := range 50 {
		tagA := int32((round+1)*70000 + 1000)
		tagB := int32((round+1)*70000 + 2000)
		pair := ParallelPair(
			rootFiber(),
			Eff(func(*Fiber) Value {
				cur := ebase
				for s := int32(0); s < steps; s++ {
					cur = ListConcat(cur, []Value{tagA + s})
				}
				return cur
			}),
			Eff(func(*Fiber) Value {
				cur := ebase
				for s := int32(0); s < steps; s++ {
					cur = ListConcat(cur, []Value{tagB + s})
				}
				return cur
			}),
		).([]Value)
		if !Equals(ebase, ebaseSnap) {
			t.Fatalf("round %d: erased base mutated by parallel fibers", round)
		}
		gotA, gotB := List(pair[0]), List(pair[1])
		if len(gotA) != 24+steps || len(gotB) != 24+steps {
			t.Fatalf("round %d: parallel fiber lens %d, %d want %d", round, len(gotA), len(gotB), 24+steps)
		}
		for s := int32(0); s < steps; s++ {
			if gotA[24+s] != tagA+s {
				t.Fatalf("round %d fiber A idx %d: got %v want %d", round, 24+s, gotA[24+s], tagA+s)
			}
			if gotB[24+s] != tagB+s {
				t.Fatalf("round %d fiber B idx %d: got %v want %d", round, 24+s, gotB[24+s], tagB+s)
			}
		}
	}
}

func TestListAppendBoundedTableEviction(t *testing.T) {
	// Grow far more distinct lists than the 256-entry table capacity; evicted
	// lists must still append cleanly by copying without mutating prior versions.
	const count = 600
	lists := make([][]int32, count)
	snaps := make([][]int32, count)
	for i := range count {
		xs := []int32{}
		for j := int32(0); j < 16; j++ {
			xs = ListAppendSlice(int32(i*100)+j, xs)
		}
		lists[i] = xs
		snaps[i] = slices.Clone(xs)
	}
	// Verify the table holds at most listGrowSets * listGrowWays non-nil slots.
	occupied := 0
	for s := range listGrowSets {
		for w := range listGrowWays {
			if listGrowTable[s][w].Load() != nil {
				occupied++
			}
		}
	}
	if occupied > listGrowSets*listGrowWays {
		t.Fatalf("table exceeded bound: %d > %d", occupied, listGrowSets*listGrowWays)
	}
	// Append to every list (many already evicted) and check persistence.
	for i := range count {
		ext := ListAppendSlice(int32(999999+i), lists[i])
		if !slices.Equal(lists[i], snaps[i]) {
			t.Fatalf("list %d mutated after eviction and append", i)
		}
		if len(ext) != 17 || ext[16] != int32(999999+i) || !slices.Equal(ext[:16], snaps[i]) {
			t.Fatalf("extended list %d mismatch", i)
		}
	}
}

func BenchmarkListAppendTyped10k(b *testing.B) {
	b.ReportAllocs()
	for range b.N {
		_ = buildListAppendTyped(10_000)
	}
}

func BenchmarkListConcatErased10k(b *testing.B) {
	var items [16][]Value
	for i := int32(0); i < 16; i++ {
		items[i] = []Value{i}
	}
	b.ResetTimer()
	b.ReportAllocs()
	for range b.N {
		_ = buildListConcatErased(10_000, items)
	}
}
