package flickrt

import (
	"strconv"
	"testing"
)

func TestHashMapStringSessionAllocsBelowOnePerInsert(t *testing.T) {
	const n = 10_000
	keys := make([]string, n)
	for i := range n {
		keys[i] = "key-" + strconv.Itoa(i)
	}
	emptyMap := HashMapEmptyString[int32]()

	var built Value
	allocs := testing.AllocsPerRun(5, func() {
		sess := HashMapBeginString[int32](nil, emptyMap)
		defer sess.Abort()
		for i := int32(0); i < n; i++ {
			sess.Set(nil, keys[i], i)
		}
		built = sess.Finish()
	})
	allocsPerInsert := allocs / float64(n)
	t.Logf("HashMapStringSession 10,000 inserts: %.1f total allocs (%.4f allocs/insert)", allocs, allocsPerInsert)
	if allocsPerInsert >= 1.0 {
		t.Fatalf("expected < 1.0 alloc/insert, got %.4f (%.1f total)", allocsPerInsert, allocs)
	}
	if HashMapSize(built) != n {
		t.Fatalf("size = %d, want %d", HashMapSize(built), n)
	}
	for i := int32(0); i < n; i += 97 {
		got := HashMapGetString[int32](nil, keys[i], built)
		if !got.Ok || got.Val != i {
			t.Fatalf("get(%q) = %+v, want %d", keys[i], got, i)
		}
	}
}

func TestHashMapSessionSharedSnapshotAndAbortSafety(t *testing.T) {
	base := HashMapEmptyString[int32]()
	base = HashMapInsertString[int32](nil, "a", 1, base)
	base = HashMapInsertString[int32](nil, "b", 2, base)

	// Mid-chain abort leaves base completely intact and closes token.
	func() {
		sess := HashMapBeginString[int32](nil, base)
		defer sess.Abort()
		sess.Set(nil, "a", 99)
		sess.Set(nil, "c", 3)
		sess.Remove(nil, "b")
		// Abort without Finish (simulating mid-chain failure recovered by try).
	}()

	if HashMapSize(base) != 2 {
		t.Fatalf("base size mutated after abort: %d", HashMapSize(base))
	}
	if g := HashMapGetString[int32](nil, "a", base); !g.Ok || g.Val != 1 {
		t.Fatalf("base[a] mutated after abort: %+v", g)
	}
	if g := HashMapGetString[int32](nil, "b", base); !g.Ok || g.Val != 2 {
		t.Fatalf("base[b] mutated after abort: %+v", g)
	}
	if g := HashMapGetString[int32](nil, "c", base); g.Ok {
		t.Fatalf("base[c] leaked after abort: %+v", g)
	}

	// Normal Finish produces updated map while preserving base.
	sess := HashMapBeginString[int32](nil, base)
	defer sess.Abort()
	sess.Modify(nil, "a", func(_ *Fiber, v int32) int32 { return v * 10 })
	sess.Set(nil, "d", 4)
	sess.Remove(nil, "b")
	next := sess.Finish()

	if HashMapSize(base) != 2 || HashMapSize(next) != 2 {
		t.Fatalf("sizes base=%d next=%d, want 2, 2", HashMapSize(base), HashMapSize(next))
	}
	if g := HashMapGetString[int32](nil, "a", base); !g.Ok || g.Val != 1 {
		t.Fatalf("base[a] mutated after finish: %+v", g)
	}
	if g := HashMapGetString[int32](nil, "a", next); !g.Ok || g.Val != 10 {
		t.Fatalf("next[a] = %+v, want 10", g)
	}
	if g := HashMapGetString[int32](nil, "d", next); !g.Ok || g.Val != 4 {
		t.Fatalf("next[d] = %+v, want 4", g)
	}
	if g := HashMapGetString[int32](nil, "b", next); g.Ok {
		t.Fatalf("next[b] should be removed: %+v", g)
	}
}

func TestHashSetSessionAllocsAndPersistence(t *testing.T) {
	const n = 5_000
	emptySet := HashSetEmptyInt()
	var built Value
	allocs := testing.AllocsPerRun(5, func() {
		sess := HashSetBeginInt(nil, emptySet)
		defer sess.Abort()
		for i := int32(0); i < n; i++ {
			sess.Insert(nil, i)
		}
		built = sess.Finish()
	})
	allocsPerInsert := allocs / float64(n)
	t.Logf("HashSetIntSession 5,000 inserts: %.1f total allocs (%.4f allocs/insert)", allocs, allocsPerInsert)
	if allocsPerInsert >= 1.0 {
		t.Fatalf("expected < 1.0 alloc/insert, got %.4f", allocsPerInsert)
	}
	if HashSetSize(built) != n {
		t.Fatalf("size = %d, want %d", HashSetSize(built), n)
	}
	// Remove half in a second session; built stays intact.
	sess2 := HashSetBeginInt(nil, built)
	defer sess2.Abort()
	for i := int32(0); i < n; i += 2 {
		sess2.Remove(nil, i)
	}
	half := sess2.Finish()
	if HashSetSize(built) != n || HashSetSize(half) != n/2 {
		t.Fatalf("sizes built=%d half=%d", HashSetSize(built), HashSetSize(half))
	}
	if !HashSetMemberInt(nil, 0, built) || HashSetMemberInt(nil, 0, half) {
		t.Fatalf("member(0) built=%v half=%v", HashSetMemberInt(nil, 0, built), HashSetMemberInt(nil, 0, half))
	}
}
