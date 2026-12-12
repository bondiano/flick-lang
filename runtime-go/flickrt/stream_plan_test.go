package flickrt

import (
	"math"
	"slices"
	"sync"
	"sync/atomic"
	"testing"
)

func TestStreamPlanSourcesStagesAndSinks(t *testing.T) {
	fb := rootFiber()
	mul3 := Fn(func(_ *Fiber, x Value) Value { return x.(int32) * 3 })
	even := Fn(func(_ *Fiber, x Value) Value { return x.(int32)%2 == 0 })
	add2 := Fn2(func(_ *Fiber, acc, x Value) Value { return acc.(int32) + x.(int32) })

	// range -> map -> filter -> drop -> take -> fold/collect/sum/count/head/drain
	pipe := StreamTake(int32(3),
		StreamDrop(int32(1),
			StreamFilter(even,
				StreamMap(mul3, StreamRange(int32(1), int32(10))))))
	// 1..10 *3 => 3,6,9,12,15,18,21,24,27,30 -> even => 6,12,18,24,30 -> drop 1 => 12,18,24,30 -> take 3 => 12,18,24
	if got := List(StreamRunCollect(fb, pipe)); !slices.Equal(got, ints(12, 18, 24)) {
		t.Fatalf("collect: got %v", got)
	}
	if got := StreamRunFold(fb, int32(100), add2, pipe); got != int32(154) {
		t.Fatalf("fold: got %v, want 154", got)
	}
	toFloat := Fn(func(_ *Fiber, x Value) Value { return float64(x.(int32)) })
	if got := StreamRunSum(fb, StreamMap(toFloat, pipe)); got != float64(54) {
		t.Fatalf("sum: got %v, want 54", got)
	}
	if got := StreamRunCount(fb, pipe); got != int32(3) {
		t.Fatalf("count: got %v, want 3", got)
	}
	if got := StreamRunHead(fb, pipe); !isSome(got) || value(got) != int32(12) {
		t.Fatalf("head: got %v, want Some(12)", got)
	}
	if got := StreamRunDrain(fb, pipe); got != Unit {
		t.Fatalf("drain: got %v", got)
	}

	// Empty range, single element, and MaxInt32 boundary (no int32 overflow)
	if got := List(StreamRunCollect(fb, StreamRange(int32(5), int32(4)))); len(got) != 0 {
		t.Fatalf("empty range: got %v", got)
	}
	maxBoundary := StreamRange(int32(math.MaxInt32-1), int32(math.MaxInt32))
	if got := List(StreamRunCollect(fb, maxBoundary)); !slices.Equal(got, ints(math.MaxInt32-1, math.MaxInt32)) {
		t.Fatalf("MaxInt32 range: got %v", got)
	}

	// from_list + drop > len + take 0
	if got := List(StreamRunCollect(fb, StreamDrop(int32(10), chunkStream(ints(1, 2, 3))))); len(got) != 0 {
		t.Fatalf("drop > len: got %v", got)
	}
	if got := List(StreamRunCollect(fb, StreamTake(int32(0), StreamRange(int32(1), int32(5))))); len(got) != 0 {
		t.Fatalf("take 0: got %v", got)
	}
	if got := StreamRunHead(fb, StreamTake(int32(0), StreamRange(int32(1), int32(5)))); isSome(got) {
		t.Fatalf("head of empty: got %v", got)
	}

	// Infinite iterate + take
	inc := Fn(func(_ *Fiber, x Value) Value { return x.(int32) + 1 })
	iter := StreamTake(int32(4), StreamDrop(int32(2), StreamIterate(int32(10), inc)))
	if got := List(StreamRunCollect(fb, iter)); !slices.Equal(got, ints(12, 13, 14, 15)) {
		t.Fatalf("iterate: got %v", got)
	}

	// Effectful unfold (DirectOp1 and Eff-returning Fn)
	unfoldDirect := DirectOp1(func(_ *Fiber, st Value) Value {
		n := st.(int32)
		if n >= 4 {
			return None
		}
		return Some([]Value{n * 10, n + 1})
	})
	if got := List(StreamRunCollect(fb, StreamUnfold(int32(1), unfoldDirect))); !slices.Equal(got, ints(10, 20, 30)) {
		t.Fatalf("unfold direct: got %v", got)
	}
	unfoldEff := Fn(func(_ *Fiber, st Value) Value {
		return Eff(func(_ *Fiber) Value {
			n := st.(int32)
			if n >= 3 {
				return None
			}
			return Some([]Value{n + 100, n + 1})
		})
	})
	if got := List(StreamRunCollect(fb, StreamUnfold(int32(1), unfoldEff))); !slices.Equal(got, ints(101, 102)) {
		t.Fatalf("unfold eff: got %v", got)
	}
}

func TestStreamPlanTakeStopsUpstreamEffectsAndRespectsOrder(t *testing.T) {
	fb := rootFiber()
	var calls int32
	eff := DirectOp1(func(_ *Fiber, x Value) Value {
		calls++
		return x.(int32) * 2
	})
	// take before filter: takes 4 inputs (2, 4, 6, 8), filters > 4 => [6, 8], calls == 4
	s := StreamFilter(
		Fn(func(_ *Fiber, x Value) Value { return x.(int32) > 4 }),
		StreamTake(int32(4), StreamMapEffect(eff, StreamRange(int32(1), int32(100)))),
	)
	if got := List(StreamRunCollect(fb, s)); !slices.Equal(got, ints(6, 8)) {
		t.Fatalf("take before filter: got %v", got)
	}
	if calls != 4 {
		t.Fatalf("take before filter calls: got %d, want 4", calls)
	}

	// Materialized through StreamOnExit: take still stops map_effect at 3 elements
	calls = 0
	var exitCalled bool
	onExit := StreamOnExit(
		Fn(func(_ *Fiber, _ Value) Value {
			return Eff(func(_ *Fiber) Value {
				exitCalled = true
				return Unit
			})
		}),
		StreamTake(int32(3), StreamMapEffect(eff, StreamRange(int32(1), int32(100)))),
	)
	if got := List(StreamRunCollect(fb, onExit)); !slices.Equal(got, ints(2, 4, 6)) {
		t.Fatalf("materialized take after map_effect: got %v", got)
	}
	if calls != 3 || !exitCalled {
		t.Fatalf("materialized take calls=%d exitCalled=%v, want 3 true", calls, exitCalled)
	}
}

func TestStreamPlanColdReuseConcurrentAndMaterialization(t *testing.T) {
	mul2 := Fn(func(_ *Fiber, x Value) Value { return x.(int32) * 2 })
	odd := Fn(func(_ *Fiber, x Value) Value { return x.(int32)%2 == 1 })
	base := StreamTake(int32(5), StreamDrop(int32(1), StreamMap(mul2, StreamFilter(odd, StreamRange(int32(1), int32(20))))))
	want := ints(6, 10, 14, 18, 22)

	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			fb := rootFiber()
			if id%2 == 0 {
				if got := List(StreamRunCollect(fb, base)); !slices.Equal(got, want) {
					t.Errorf("goroutine %d direct collect: %v", id, got)
				}
			} else {
				// Materialize via StreamZip / StreamRechunk / StreamToChannel
				zipped := StreamZip(StreamRange(int32(1), int32(5)), base)
				got := List(StreamRunCollect(fb, zipped))
				if len(got) != 5 || List(got[0])[0] != int32(6) || List(got[4])[0] != int32(22) {
					t.Errorf("goroutine %d zipped: %v", id, got)
				}
				rechunked := List(StreamRunCollect(fb, StreamChunks(StreamRechunk(int32(2), base))))
				if len(rechunked) != 3 || !slices.Equal(List(rechunked[0]), ints(6, 10)) {
					t.Errorf("goroutine %d rechunked: %v", id, rechunked)
				}
			}
		}(g)
	}
	wg.Wait()

	// StreamMerge materialization
	fb := rootFiber()
	merged := List(StreamRunCollect(fb, StreamMerge(StreamRange(int32(10), int32(12)), StreamRange(int32(1), int32(3)))))
	slices.SortFunc(merged, func(a, b Value) int { return int(a.(int32) - b.(int32)) })
	if !slices.Equal(merged, ints(1, 2, 3, 10, 11, 12)) {
		t.Fatalf("merge materialized plans: got %v", merged)
	}
}

func TestStreamPlanInterruptionAndFinalizers(t *testing.T) {
	fb := rootFiber()

	// 1. Interruption stops infinite StreamIterate plan promptly.
	inc := Fn(func(_ *Fiber, x Value) Value { return x.(int32) + 1 })
	inf := StreamIterate(int32(0), inc)
	c := fork(fb, fb.owner, Eff(func(fb *Fiber) Value {
		return StreamRunDrain(fb, inf)
	}), nil)
	c.state.interrupt(fb.state.id)
	wait(fb, c.done)
	if !causeInterrupted(c.cause) {
		t.Fatalf("expected interrupt cause for iterate, got %v", c.cause)
	}

	// 2. Interruption stops large StreamRange plan and runs scope finalizers in LIFO order.
	var order []string
	var mu sync.Mutex
	record := func(s string) {
		mu.Lock()
		order = append(order, s)
		mu.Unlock()
	}
	base := StreamOnExit(Fn(func(_ *Fiber, _ Value) Value {
		return Eff(func(_ *Fiber) Value { record("outer"); return Unit })
	}), StreamOnExit(Fn(func(_ *Fiber, _ Value) Value {
		return Eff(func(_ *Fiber) Value { record("inner"); return Unit })
	}), StreamRange(int32(1), int32(10_000_000))))
	started := make(chan struct{})
	var once sync.Once
	mapped := StreamMapEffect(DirectOp1(func(_ *Fiber, x Value) Value {
		once.Do(func() { close(started) })
		return x
	}), base)
	f2 := fork(fb, fb.owner, Eff(func(fb *Fiber) Value {
		return StreamRunDrain(fb, mapped)
	}), nil)
	<-started
	f2.state.interrupt(fb.state.id)
	wait(fb, f2.done)
	if !causeInterrupted(f2.cause) {
		t.Fatalf("expected interrupt cause for map_effect, got %v", f2.cause)
	}
	mu.Lock()
	gotOrder := slices.Clone(order)
	mu.Unlock()
	if !slices.Equal(gotOrder, []string{"inner", "outer"}) {
		t.Fatalf("interrupt finalizer order: got %v, want [inner outer]", gotOrder)
	}

	// 3. Error mid-chunk in materialized chunked StreamMapEffect stops subsequent elements & closes finalizers LIFO.
	var log []int32
	var finOrder []string
	guarded := StreamOnExit(Fn(func(_ *Fiber, _ Value) Value {
		return Eff(func(_ *Fiber) Value { finOrder = append(finOrder, "outer"); return Unit })
	}), StreamOnExit(Fn(func(_ *Fiber, _ Value) Value {
		return Eff(func(_ *Fiber) Value { finOrder = append(finOrder, "inner"); return Unit })
	}), chunkStream(ints(1, 2, 3, 4, 5))))
	failing := StreamMapEffect(DirectOp1(func(_ *Fiber, x Value) Value {
		n := x.(int32)
		log = append(log, n)
		if n == 3 {
			Fail("boom")
		}
		return n * 10
	}), guarded)
	// Force materialized channel path via StreamChunks
	_, cause := catch(func() Value { return StreamRunCollect(fb, StreamChunks(failing)) })
	if cause == nil || cause.err != "boom" {
		t.Fatalf("expected boom error, got %v", cause)
	}
	if !slices.Equal(log, []int32{1, 2, 3}) {
		t.Fatalf("error mid-chunk ran extra elements: %v", log)
	}
	if !slices.Equal(finOrder, []string{"inner", "outer"}) {
		t.Fatalf("finalizer order: got %v, want [inner outer]", finOrder)
	}
}

func TestStreamMapEffectChunkedZeroEffAlloc(t *testing.T) {
	fb := rootFiber()
	ref := RefMake(int32(0))
	inc := DirectOp1(func(_ *Fiber, x Value) Value {
		next := RefGetInt(ref) + x.(int32)
		RefSetInt(ref, next)
		return next
	})
	add := Fn2(func(_ *Fiber, acc, x Value) Value { return acc.(int32) + x.(int32) })
	stream := StreamMapEffect(inc, StreamRange(int32(1), int32(256)))

	// Verify exact result first
	got := StreamRunFold(fb, int32(0), add, stream)
	// sum_{k=1..256} k*(k+1)/2 = 256*257*258/6 = 2829056
	if got != int32(2829056) {
		t.Fatalf("got %v, want 2829056", got)
	}

	// Verify DirectOp1 path allocates no per-element Eff closures or 1-element chunks
	// (values 1..255 stay in Go's static small-int interface cache so any per-element
	// closure or chunk wrapper shows up directly in AllocsPerRun).
	smallDirect := DirectOp1(func(_ *Fiber, x Value) Value {
		RefSetInt(ref, RefGetInt(ref)+x.(int32))
		return int32(1)
	})
	smallStream := StreamMapEffect(smallDirect, StreamRange(int32(1), int32(255)))
	allocs := testing.AllocsPerRun(50, func() {
		RefSetInt(ref, 0)
		_ = StreamRunDrain(fb, smallStream)
	})
	if allocs > 8 {
		t.Fatalf("StreamMapEffect DirectOp1 plan allocated %.1f times for 255 elements (expected <= 8)", allocs)
	}

	// Also verify materialized chunked channelMapEffectChunks avoids per-element
	// Eff closures and 1-element []Value chunks (1 chunk of 255 elements).
	chunkedSrc := &Stream{ch: channelSucceed(func() []Value {
		xs := make([]Value, 255)
		for i := range xs {
			xs[i] = int32(i + 1)
		}
		return xs
	}())}
	matStream := StreamToChannel(StreamMapEffect(smallDirect, chunkedSrc))
	matAllocs := testing.AllocsPerRun(50, func() {
		RefSetInt(ref, 0)
		runDrain(fb, matStream.(*Channel))
	})
	if matAllocs > 32 {
		t.Fatalf("chunked channelMapEffectChunks allocated %.1f times for 255 elements (expected <= 32)", matAllocs)
	}
}

func TestRefFastPathAndConcurrency(t *testing.T) {
	fb := rootFiber()
	r := RefMake(int32(0))

	// Typed int read/write + mixed erased read/write
	if got := RefGetInt(r); got != 0 {
		t.Fatalf("initial RefGetInt: %d", got)
	}
	RefSetInt(r, 42)
	if got := RefGetInt(r); got != 42 {
		t.Fatalf("after RefSetInt: %d", got)
	}
	if got := RefGet(r); got != int32(42) {
		t.Fatalf("erased RefGet after RefSetInt: %v", got)
	}
	RefSet(r, int32(7))
	if got := RefGetInt(r); got != 7 {
		t.Fatalf("RefGetInt after erased RefSet: %d", got)
	}
	// Non-int overwrite resets atomic int path safely
	RefSet(r, "hello")
	if got := RefGet(r); got != "hello" {
		t.Fatalf("string RefGet: %v", got)
	}
	RefSet(r, int32(10))
	if got := RefGetInt(r); got != 10 {
		t.Fatalf("restored RefGetInt: %d", got)
	}

	// RefModify panic must still release mutex
	_, cause := catch(func() Value {
		return RefModify(fb, r, Fn(func(_ *Fiber, _ Value) Value {
			Fail("fail-in-modify")
			return Unit
		}))
	})
	if cause == nil || cause.err != "fail-in-modify" {
		t.Fatalf("expected fail-in-modify, got %v", cause)
	}
	// Must not deadlock after panic inside RefModify
	RefSetInt(r, 99)
	if got := RefGetInt(r); got != 99 {
		t.Fatalf("post-panic RefGetInt: %d", got)
	}

	// Concurrent multi-goroutine RefGet/RefGetInt/RefSet/RefSetInt/RefModify under -race
	RefSetInt(r, 0)
	var wg sync.WaitGroup
	var reads atomic.Int64
	for g := 0; g < 6; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			gfb := rootFiber()
			for i := 0; i < 200; i++ {
				switch id % 3 {
				case 0:
					RefModify(gfb, r, Fn(func(_ *Fiber, v Value) Value {
						n := v.(int32)
						return []Value{n, n + 1}
					}))
				case 1:
					_ = RefGetInt(r)
					_ = RefGet(r)
					reads.Add(1)
				case 2:
					if i%2 == 0 {
						RefSetInt(r, int32(i))
					} else {
						RefSet(r, int32(i))
					}
				}
			}
		}(g)
	}
	wg.Wait()
	if reads.Load() == 0 {
		t.Fatalf("expected concurrent reads")
	}
}

func TestQueueOfferAllSliceRangeAndTakeAllChunk(t *testing.T) {
	fb := rootFiber()

	// 1. QueueOfferAllRange half-open [lo, hi) on unbounded queue + StreamFromQueue plan
	q := QueueUnbounded()
	left := QueueOfferAllRange(fb, int32(1), int32(6), q)
	if len(left) != 0 {
		t.Fatalf("unbounded range leftovers: %v", left)
	}
	// Empty half-open range
	if rem := QueueOfferAllRange(fb, int32(5), int32(5), q); len(rem) != 0 {
		t.Fatalf("empty range leftovers: %v", rem)
	}
	// Typed slice offer
	if rem := QueueOfferAllSlice(fb, []int32{6, 7}, q); len(rem) != 0 {
		t.Fatalf("slice leftovers: %v", rem)
	}
	QueueEnd(q)
	if got := List(StreamRunCollect(fb, StreamFromQueue(q))); !slices.Equal(got, ints(1, 2, 3, 4, 5, 6, 7)) {
		t.Fatalf("StreamFromQueue collect: %v", got)
	}

	// 2. Dropping bounded queue returns unaccepted elements in order
	qd := QueueDropping(int32(3))
	remRange := QueueOfferAllRange(fb, int32(10), int32(15), qd)
	if !slices.Equal(remRange, []int32{13, 14}) {
		t.Fatalf("dropping range leftovers: %v, want [13 14]", remRange)
	}
	QueueEnd(qd)
	chunk, ok := QueueTakeAllChunk(fb, qd)
	if !ok || !slices.Equal(chunk, ints(10, 11, 12)) {
		t.Fatalf("dropping takeAllChunk: ok=%v chunk=%v", ok, chunk)
	}
	if _, ok := QueueTakeAllChunk(fb, qd); ok {
		t.Fatalf("expected ended queue ok=false")
	}

	// 3. Sliding bounded queue keeps latest elements and returns empty leftovers
	qs := QueueSliding(int32(2))
	if rem := QueueOfferAllSlice(fb, []int32{1, 2, 3, 4}, qs); len(rem) != 0 {
		t.Fatalf("sliding slice leftovers: %v", rem)
	}
	QueueEnd(qs)
	chunk, ok = QueueTakeAllChunk(fb, qs)
	if !ok || !slices.Equal(chunk, ints(3, 4)) {
		t.Fatalf("sliding takeAllChunk: ok=%v chunk=%v", ok, chunk)
	}

	// 4. Suspend bounded queue with concurrent producer and StreamFromQueue consumer
	qb := QueueBounded(int32(4))
	producer := fork(fb, fb.owner, Eff(func(fb *Fiber) Value {
		QueueOfferAllRange(fb, int32(1), int32(101), qb)
		QueueEnd(qb)
		return Unit
	}), nil)
	toFloat := Fn(func(_ *Fiber, x Value) Value { return float64(x.(int32)) })
	sum := StreamRunSum(fb, StreamMap(toFloat, StreamFromQueue(qb)))
	wait(fb, producer.done)
	producer.result()
	if sum != float64(5050) {
		t.Fatalf("bounded queue stream sum: %v, want 5050", sum)
	}

	// 5. Queue failure propagates through QueueTakeAllChunk / StreamFromQueue
	qf := QueueUnbounded()
	QueueFail("q-boom", qf)
	_, cause := catch(func() Value { return StreamRunCollect(fb, StreamFromQueue(qf)) })
	if cause == nil || cause.err != "q-boom" {
		t.Fatalf("expected q-boom, got %v", cause)
	}

	// 6. Ended queue returns all elements as leftovers without modifying queue
	qe := QueueUnbounded()
	QueueEnd(qe)
	if rem := QueueOfferAllRange(fb, int32(1), int32(4), qe); !slices.Equal(rem, []int32{1, 2, 3}) {
		t.Fatalf("ended range leftovers: %v", rem)
	}
	if rem := QueueOfferAllSlice(fb, []int32{8, 9}, qe); !slices.Equal(rem, []int32{8, 9}) {
		t.Fatalf("ended slice leftovers: %v", rem)
	}
}
