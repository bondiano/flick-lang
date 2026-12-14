package flickrt

import (
	"runtime"
	"sync"
	"testing"
)

func TestLocalStateContextRunsSyncHelpersFromPureCallers(t *testing.T) {
	fb := LocalStateContext(nil)
	var counter int
	increment := Eff(func(active *Fiber) Value {
		if active != fb {
			t.Fatal("local helper lost the region's execution context")
		}
		counter++
		return counter
	})
	Run(fb, increment)
	if got := Run(LocalStateContext(fb), increment); got != 2 {
		t.Fatalf("got %v, want 2", got)
	}
}

func TestRefModifyIsAtomic(t *testing.T) {
	cell := RefMake(float64(0))
	inc := Fn(func(fb *Fiber, n Value) Value { return []Value{Unit, n.(float64) + 1} })
	var wg sync.WaitGroup
	for range 1000 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			RefModify(nil, cell, inc)
		}()
	}
	wg.Wait()
	if got := RefGet(cell); got != float64(1000) {
		t.Fatalf("got %v, want 1000", got)
	}
}

func TestDeferredWakesEveryWaiter(t *testing.T) {
	d := DeferredMake(nil)
	var wg sync.WaitGroup
	for range 10 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if got := DeferredAwait(rootFiber(), d); got != "done" {
				t.Errorf("got %v", got)
			}
		}()
	}
	if DeferredSucceed(nil, "done", d) != true || DeferredSucceed(nil, "again", d) != false {
		t.Fatal("a deferred completes once")
	}
	wg.Wait()
}

func TestSemaphoreNeverExceedsItsPermits(t *testing.T) {
	s := SemaphoreMake(nil, int32(3))
	var mu sync.Mutex
	running, most := 0, 0
	work := Eff(func(*Fiber) Value {
		mu.Lock()
		running++
		most = max(most, running)
		mu.Unlock()
		runtime.Gosched()
		mu.Lock()
		running--
		mu.Unlock()
		return Unit
	})
	var wg sync.WaitGroup
	for range 100 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			SemaphoreWithPermit(rootFiber(), s, work)
		}()
	}
	wg.Wait()
	if most > 3 || most == 0 {
		t.Fatalf("at most %d ran at once, want 1..3", most)
	}
}

func TestSyncRefUpdateEffectSerializes(t *testing.T) {
	r := SyncRefMake(nil, float64(0))
	add := Fn(func(fb *Fiber, n Value) Value {
		return Eff(func(*Fiber) Value {
			runtime.Gosched() // another update would interleave here without the lock
			return n.(float64) + 1
		})
	})
	var wg sync.WaitGroup
	for range 200 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			SyncRefUpdateEffect(rootFiber(), add, r)
		}()
	}
	wg.Wait()
	if got := SyncRefGet(nil, r); got != float64(200) {
		t.Fatalf("got %v, want 200", got)
	}
}

func TestRefLockFreeConcurrentGetSetModify(t *testing.T) {
	// 1. Int typed atomic cell: concurrent modify loses no updates, plus concurrent readers.
	intCell := RefMakeInt(0)
	incInt := Fn(func(fb *Fiber, n Value) Value { return []Value{n, n.(int32) + 1} })
	var wg sync.WaitGroup
	for range 8 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for range 500 {
				RefModify(nil, intCell, incInt)
				_ = RefGetInt(intCell)
				_ = RefGet(intCell)
			}
		}()
	}
	wg.Wait()
	if got := RefGetInt(intCell); got != 4000 {
		t.Fatalf("intCell got %d, want 4000", got)
	}

	// 2. Concurrent get + set + modify on Int, Int64, Float, Bool, and generic Value cells.
	i64Cell := RefMakeInt64(0)
	incI64 := Fn(func(fb *Fiber, n Value) Value { return []Value{Unit, n.(int64) + 1} })
	f64Cell := RefMakeFloat(0)
	incF64 := Fn(func(fb *Fiber, n Value) Value { return []Value{Unit, n.(float64) + 1} })
	boolCell := RefMakeBool(false)
	toggle := Fn(func(fb *Fiber, b Value) Value { return []Value{Unit, !b.(bool)} })
	valCell := RefMake(int32(0))
	incVal := Fn(func(fb *Fiber, n Value) Value { return []Value{Unit, n.(int32) + 1} })
	mixedCell := RefMake(nil)

	for g := range 6 {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := range 200 {
				RefModify(nil, i64Cell, incI64)
				_ = RefGetInt64(i64Cell)
				RefModify(nil, f64Cell, incF64)
				_ = RefGetFloat(f64Cell)
				RefModify(nil, boolCell, toggle)
				_ = RefGetBool(boolCell)
				RefModify(nil, valCell, incVal)
				_ = RefGetInt(valCell) // polymorphic RefMake read via typed RefGetInt
				if (id+i)%3 == 0 {
					RefSet(mixedCell, nil)
				} else if (id+i)%3 == 1 {
					RefSet(mixedCell, "json-str")
				} else {
					RefSet(mixedCell, float64(i))
				}
				_ = RefGet(mixedCell)
			}
		}(g)
	}
	wg.Wait()
	if got := RefGetInt64(i64Cell); got != 1200 {
		t.Fatalf("i64Cell got %d, want 1200", got)
	}
	if got := RefGetFloat(f64Cell); got != 1200 {
		t.Fatalf("f64Cell got %v, want 1200", got)
	}
	if got := RefGetBool(boolCell); got != false {
		t.Fatalf("boolCell after even toggles got %v, want false", got)
	}
	if got := RefGetInt(valCell); got != 1200 {
		t.Fatalf("valCell got %d, want 1200", got)
	}

	// 3. Concurrent RefSet + RefGet + RefModify race check on typed Int cell.
	raceCell := RefMakeInt(0)
	for g := range 4 {
		wg.Add(1)
		go func(id int32) {
			defer wg.Done()
			for i := range int32(500) {
				RefSetInt(raceCell, id*1000+i)
				_ = RefGetInt(raceCell)
				RefSet(raceCell, i)
				_ = RefModify(nil, raceCell, incInt)
			}
		}(int32(g))
	}
	wg.Wait()
}

func TestRefLocalSingleFiberRoundTrip(t *testing.T) {
	incInt := Fn(func(fb *Fiber, n Value) Value { return []Value{n, n.(int32) + 1} })
	ci := RefMakeIntLocal(10)
	RefSetIntLocal(ci, RefGetIntLocal(ci)+5)
	if got := RefGet(ci); got != int32(15) {
		t.Fatalf("ci got %v, want 15", got)
	}
	if prev := RefModify(nil, ci, incInt); prev != int32(15) || RefGetIntLocal(ci) != 16 {
		t.Fatalf("ci modify prev=%v cur=%d", prev, RefGetIntLocal(ci))
	}

	c64 := RefMakeInt64Local(100)
	RefSetInt64Local(c64, RefGetInt64Local(c64)+7)
	if RefGetInt64(c64) != 107 {
		t.Fatalf("c64 got %d", RefGetInt64(c64))
	}

	cf := RefMakeFloatLocal(1.5)
	RefSetFloatLocal(cf, RefGetFloatLocal(cf)+2.25)
	if RefGetFloat(cf) != 3.75 {
		t.Fatalf("cf got %v", RefGetFloat(cf))
	}

	cb := RefMakeBoolLocal(false)
	RefSetBoolLocal(cb, !RefGetBoolLocal(cb))
	if !RefGetBool(cb) {
		t.Fatalf("cb got false")
	}

	cv := RefMakeLocal("a")
	RefSetLocal(cv, "b")
	if RefGetLocal(cv) != "b" || RefGet(cv) != "b" {
		t.Fatalf("cv got %v", RefGetLocal(cv))
	}
}
