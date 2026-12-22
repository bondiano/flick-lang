package flickrt

import (
	"fmt"
	"runtime"
	"sync"
	"testing"
)

func TestAtomicRefABAAndCrossRefIsolation(t *testing.T) {
	ref1 := AtomicRefMake("A")
	ref2 := AtomicRefMake("A")

	s0 := AtomicRefLoad(ref1)
	if AtomicRefValue(s0) != "A" || AtomicRefVersion(s0).(int64) != 0 {
		t.Fatalf("unexpected initial snapshot: val=%v ver=%v", AtomicRefValue(s0), AtomicRefVersion(s0))
	}

	// Cross-ref token must fail even with identical payload and version 0.
	other0 := AtomicRefLoad(ref2)
	if AtomicRefSamePublication(s0, other0).(bool) {
		t.Fatalf("distinct AtomicRef snapshots must not have same publication identity")
	}
	crossRes := AtomicRefCompareExchange(other0, "X", ref1).([]Value)
	if crossRes[0].(bool) {
		t.Fatalf("cross-ref token must not commit")
	}

	// Forced A -> B -> A must reject stale token s0.
	AtomicRefStore("B", ref1)
	s2 := AtomicRefStore("A", ref1)
	if AtomicRefSamePublication(s0, s2).(bool) {
		t.Fatalf("republished A must have fresh publication identity")
	}
	staleRes := AtomicRefCompareExchange(s0, "C", ref1).([]Value)
	if staleRes[0].(bool) {
		t.Fatalf("stale token s0 must not commit after A -> B -> A")
	}
	observed := staleRes[1]
	if !AtomicRefSamePublication(observed, s2).(bool) {
		t.Fatalf("failed CAS must return current publication s2")
	}

	// Reloaded current token commits C while old s0 still reads A.
	okRes := AtomicRefCompareExchange(observed, "C", ref1).([]Value)
	if !okRes[0].(bool) || AtomicRefValue(okRes[1]) != "C" {
		t.Fatalf("current token CAS must commit C, got %v", okRes)
	}
	if AtomicRefValue(s0) != "A" {
		t.Fatalf("retained snapshot s0 must still read A, got %v", AtomicRefValue(s0))
	}
}

func TestAtomicRefConcurrentCoherentPairsRaceFree(t *testing.T) {
	type pair struct{ a, b int }
	ref := AtomicRefMake(pair{0, 0})

	var wg sync.WaitGroup
	// Writers publish coherent (n, n) snapshots concurrently.
	for w := 0; w < 4; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 1; i <= 500; i++ {
				n := id*1000 + i
				AtomicRefStore(pair{n, n}, ref)
			}
		}(w)
	}
	// Readers observe whole snapshots and retain first observed snapshot.
	errCh := make(chan pair, 4)
	for r := 0; r < 4; r++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			retained := AtomicRefLoad(ref)
			retainedPair := AtomicRefValue(retained).(pair)
			for i := 0; i < 1000; i++ {
				p := AtomicRefValue(AtomicRefLoad(ref)).(pair)
				if p.a != p.b {
					errCh <- p
					return
				}
			}
			// Retained snapshot still intact after concurrent writes.
			if AtomicRefValue(retained).(pair) != retainedPair {
				errCh <- pair{-1, -2}
			}
		}()
	}
	wg.Wait()
	close(errCh)
	for bad := range errCh {
		t.Fatalf("observed torn or corrupted snapshot: %+v", bad)
	}
}

func TestAtomicRefPausedReaderChurnAndGC(t *testing.T) {
	ref := AtomicRefMake("v0")
	paused := make(chan struct{})
	churnDone := make(chan struct{})
	readerDone := make(chan error, 1)

	go func() {
		snap0 := AtomicRefLoad(ref)
		close(paused)
		<-churnDone
		if got := AtomicRefValue(snap0); got != "v0" {
			readerDone <- fmt.Errorf("paused reader saw %v, expected v0", got)
			return
		}
		if ver := AtomicRefVersion(snap0).(int64); ver != 0 {
			readerDone <- fmt.Errorf("paused reader version %d, expected 0", ver)
			return
		}
		stale := AtomicRefCompareExchange(snap0, "stale", ref).([]Value)
		if stale[0].(bool) {
			readerDone <- fmt.Errorf("stale snapshot committed after churn")
			return
		}
		readerDone <- nil
	}()

	<-paused
	for i := 1; i <= 2000; i++ {
		AtomicRefStore(fmt.Sprintf("v%d", i), ref)
	}
	runtime.GC()
	close(churnDone)
	if err := <-readerDone; err != nil {
		t.Fatal(err)
	}
	// Quiescence GC pass after reader exits.
	runtime.GC()
	if got := AtomicRefValue(AtomicRefLoad(ref)); got != "v2000" {
		t.Fatalf("expected v2000, got %v", got)
	}
}
