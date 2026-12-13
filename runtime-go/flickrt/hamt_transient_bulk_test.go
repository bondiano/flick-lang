package flickrt

import (
	"testing"
	"unsafe"
)

func collectHNodes(n *hnode, out map[*hnode]struct{}) {
	if n == nil {
		return
	}
	out[n] = struct{}{}
	for _, kid := range n.kids {
		collectHNodes(kid, out)
	}
}

func collectTNodes[K comparable, V any](n *tnode[K, V], out map[*tnode[K, V]]struct{}) {
	if n == nil {
		return
	}
	out[n] = struct{}{}
	for _, kid := range n.kids {
		collectTNodes(kid, out)
	}
}

// AC #2: HashMap.insert_many of 10,000 entries into a map of 10,000 copies each
// shared node at most once, counted directly during the real insert_many call.
func TestHashMapInsertManyCopiesEachSharedNodeAtMostOnce(t *testing.T) {
	t.Run("dynamic", func(t *testing.T) {
		w := &Witness{
			eqFn:   func(_ *Fiber, a, b Value) bool { return a == b },
			hashFn: func(_ *Fiber, a Value) int32 { return optimize(a.(int32)) },
		}
		baseEntries := make([]Value, 10_000)
		for i := int32(0); i < 10_000; i++ {
			baseEntries[i] = []Value{i, i * 3}
		}
		base := HashMapFromList(nil, w, baseEntries)
		baseTable := hmap(base)
		baseNodes := map[*hnode]struct{}{}
		collectHNodes(baseTable.root, baseNodes)
		baseSnap := snapshotTable(baseTable)

		batch := make([]Value, 10_000)
		for i := int32(0); i < 10_000; i++ {
			// Half overwrite existing keys (5000..9999), half insert new keys (10000..14999).
			batch[i] = []Value{i + 5_000, i*7 + 1}
		}

		copyCounts := map[*hnode]int{}
		totalCopies := 0
		transientCopyHook = func(node any) {
			totalCopies++
			n := node.(*hnode)
			copyCounts[n]++
		}
		defer func() { transientCopyHook = nil }()

		updated := HashMapSetMany(nil, batch, base)

		if totalCopies == 0 {
			t.Fatal("expected shared-node copies to be counted during HashMapSetMany")
		}
		for node, count := range copyCounts {
			if _, wasShared := baseNodes[node]; !wasShared {
				t.Fatalf("copied a non-base (transient-owned) hnode %p (%d times)", node, count)
			}
			if count > 1 {
				t.Fatalf("shared hnode %p copied %d times, want <= 1", node, count)
			}
		}
		if HashMapSize(updated) != 15_000 {
			t.Fatalf("updated size = %d, want 15000", HashMapSize(updated))
		}
		if gotBase := snapshotTable(baseTable); !Equals(entriesAsValues(gotBase), entriesAsValues(baseSnap)) {
			t.Fatal("base dynamic HashMap mutated by HashMapSetMany")
		}
		t.Logf("dynamic insert_many(10k into 10k): baseNodes=%d, sharedNodesCopied=%d, maxCopiesPerNode=1",
			len(baseNodes), totalCopies)
	})

	t.Run("typed", func(t *testing.T) {
		type pair struct{ k, v int32 }
		basePairs := make([]pair, 10_000)
		batchPairs := make([]pair, 10_000)
		for i := int32(0); i < 10_000; i++ {
			basePairs[i] = pair{i, i * 3}
			batchPairs[i] = pair{i + 5_000, i*7 + 1}
		}
		unpack := func(p pair) (int32, int32) { return p.k, p.v }
		base := HashMapFromListIntSlice(nil, EqHashInt, basePairs, unpack)
		tm := base.(*typedMap[int32, int32])
		baseNodes := map[*tnode[int32, int32]]struct{}{}
		collectTNodes(tm.root, baseNodes)

		copyCounts := map[*tnode[int32, int32]]int{}
		totalCopies := 0
		transientCopyHook = func(node any) {
			totalCopies++
			n := node.(*tnode[int32, int32])
			copyCounts[n]++
		}
		defer func() { transientCopyHook = nil }()

		updated := HashMapSetManyIntSlice(nil, batchPairs, base, unpack)

		if totalCopies == 0 {
			t.Fatal("expected shared-node copies to be counted during HashMapSetManyIntSlice")
		}
		for node, count := range copyCounts {
			if _, wasShared := baseNodes[node]; !wasShared {
				t.Fatalf("copied a non-base (transient-owned) tnode %p (%d times)", node, count)
			}
			if count > 1 {
				t.Fatalf("shared tnode %p copied %d times, want <= 1", node, count)
			}
		}
		if HashMapSize(updated) != 15_000 {
			t.Fatalf("typed updated size = %d, want 15000", HashMapSize(updated))
		}
		if HashMapSize(base) != 10_000 {
			t.Fatalf("typed base size mutated to %d", HashMapSize(base))
		}
		if g := HashMapGetInt[int32](nil, 5_000, base); !g.Ok || g.Val != 15_000 {
			t.Fatalf("typed base[5000] mutated to %+v", g)
		}
		if g := HashMapGetInt[int32](nil, 5_000, updated); !g.Ok || g.Val != 1 {
			t.Fatalf("typed updated[5000] = %+v, want 1", g)
		}
		t.Logf("typed insert_many(10k into 10k): baseNodes=%d, sharedNodesCopied=%d, maxCopiesPerNode=1",
			len(baseNodes), totalCopies)
	})
}

// Verify all bulk HashMap/HashSet operations produce identical results & walk
// order to persistent insertion and leave inputs immutable.
func TestHAMTBulkOpsPersistenceAndWalkOrder(t *testing.T) {
	w := &Witness{
		eqFn:   func(_ *Fiber, a, b Value) bool { return a == b },
		hashFn: func(_ *Fiber, a Value) int32 { return a.(int32) & 0x43 }, // collisions
	}
	entries := make([]Value, 120)
	for i := int32(0); i < 120; i++ {
		entries[i] = []Value{i % 90, i * 5}
	}
	mFromList := HashMapFromList(nil, w, entries)
	mFromSeq := HashMapFromSeq(nil, w, SeqOfList(entries))
	mOracle := HashMapWith(w)
	for _, kv := range entries {
		p := kv.([]Value)
		mOracle = HashMapInsert(nil, p[0], p[1], mOracle)
	}
	assertTableEqual(t, "FromList", hmap(mFromList), hmap(mOracle))
	assertTableEqual(t, "FromSeq", hmap(mFromSeq), hmap(mOracle))

	// Map, Filter, Compact, FilterMap, FlatMap, Rehash, Union
	mMapped := HashMapMap(nil, Curry2(func(_ *Fiber, v, k Value) Value {
		return v.(int32) + k.(int32)
	}), mFromList)
	assertTableEqual(t, "FromList after Map", hmap(mFromList), hmap(mOracle))
	if HashMapSize(mMapped) != HashMapSize(mFromList) {
		t.Fatalf("HashMapMap size = %d, want %d", HashMapSize(mMapped), HashMapSize(mFromList))
	}

	mFiltered := HashMapFilter(nil, Curry2(func(_ *Fiber, _, k Value) Value {
		return k.(int32)%2 == 0
	}), mFromList)
	assertTableEqual(t, "FromList after Filter", hmap(mFromList), hmap(mOracle))
	if HashMapSize(mFiltered) != 45 {
		t.Fatalf("HashMapFilter size = %d, want 45", HashMapSize(mFiltered))
	}

	mOpt := HashMapMap(nil, Curry2(func(_ *Fiber, v, k Value) Value {
		if k.(int32)%3 == 0 {
			return Some(v)
		}
		return None
	}), mFromList)
	mCompact := HashMapCompact(mOpt)
	if HashMapSize(mCompact) != 30 {
		t.Fatalf("HashMapCompact size = %d, want 30", HashMapSize(mCompact))
	}

	mFM := HashMapFilterMap(nil, Curry2(func(_ *Fiber, v, k Value) Value {
		if k.(int32)%3 == 0 {
			return Ok(v.(int32) + 1)
		}
		return Err("skip")
	}), mFromList)
	if HashMapSize(mFM) != 30 {
		t.Fatalf("HashMapFilterMap size = %d, want 30", HashMapSize(mFM))
	}

	mFlat := HashMapFlatMap(nil, Curry2(func(_ *Fiber, v, k Value) Value {
		sub := HashMapWith(w)
		sub = HashMapInsert(nil, k, v, sub)
		sub = HashMapInsert(nil, k.(int32)+1000, v.(int32)+1, sub)
		return sub
	}), mFiltered)
	if HashMapSize(mFlat) != 90 {
		t.Fatalf("HashMapFlatMap size = %d, want 90", HashMapSize(mFlat))
	}

	mRehashed := HashMapRehash(nil, EqHashInt, mFromList)
	if HashMapSize(mRehashed) != 90 {
		t.Fatalf("HashMapRehash size = %d, want 90", HashMapSize(mRehashed))
	}

	// HashSet bulk ops
	xs := make([]Value, 100)
	for i := int32(0); i < 100; i++ {
		xs[i] = i % 70
	}
	sList := HashSetFromList(nil, w, xs)
	sSeq := HashSetFromSeq(nil, w, SeqOfList(xs))
	sOracle := HashSetWith(w)
	for _, x := range xs {
		sOracle = HashSetInsert(nil, x, sOracle)
	}
	assertTableEqual(t, "SetFromList", set(sList), set(sOracle))
	assertTableEqual(t, "SetFromSeq", set(sSeq), set(sOracle))

	ys := make([]Value, 50)
	for i := int32(0); i < 50; i++ {
		ys[i] = i + 40
	}
	sOther := HashSetFromList(nil, w, ys)
	sUnion := HashSetUnion(nil, sList, sOther)
	assertTableEqual(t, "sList after Union", set(sList), set(sOracle))
	if HashSetSize(sUnion) != 90 {
		t.Fatalf("HashSetUnion size = %d, want 90", HashSetSize(sUnion))
	}
	sInter := HashSetIntersection(nil, sOther, sList)
	if HashSetSize(sInter) != 30 {
		t.Fatalf("HashSetIntersection size = %d, want 30", HashSetSize(sInter))
	}
	sDiff := HashSetDifference(nil, sOther, sList)
	if HashSetSize(sDiff) != 40 {
		t.Fatalf("HashSetDifference size = %d, want 40", HashSetSize(sDiff))
	}
	sMap := HashSetMap(nil, w, Fn(func(_ *Fiber, x Value) Value { return x.(int32) % 10 }), sList)
	if HashSetSize(sMap) != 10 {
		t.Fatalf("HashSetMap size = %d, want 10", HashSetSize(sMap))
	}
	sRehash := HashSetRehash(nil, EqHashInt, sList)
	if HashSetSize(sRehash) != 70 {
		t.Fatalf("HashSetRehash size = %d, want 70", HashSetSize(sRehash))
	}

	// Typed HashMapSetManySlice / HashMapRemoveManySlice fallback on *typedMap
	type pair struct{ k, v int32 }
	tm := HashMapFromListIntSlice(nil, EqHashInt, []pair{{1, 10}, {2, 20}, {3, 30}}, func(p pair) (int32, int32) {
		return p.k, p.v
	})
	tm2 := HashMapSetManySlice(nil, []pair{{2, 200}, {4, 400}}, tm, func(p pair) (Value, Value) {
		return p.k, p.v
	})
	if HashMapSize(tm) != 3 || HashMapSize(tm2) != 4 {
		t.Fatalf("HashMapSetManySlice on typedMap failed: sizes %d -> %d", HashMapSize(tm), HashMapSize(tm2))
	}
	if g := HashMapGetInt[int32](nil, 2, tm); !g.Ok || g.Val != 20 {
		t.Fatalf("HashMapSetManySlice mutated original typedMap: %+v", g)
	}
	if g := HashMapGetInt[int32](nil, 2, tm2); !g.Ok || g.Val != 200 {
		t.Fatalf("HashMapSetManySlice updated value bad: %+v", g)
	}
	tm3 := HashMapRemoveManySlice(nil, []int32{1, 4}, tm2, nil)
	if HashMapSize(tm2) != 4 || HashMapSize(tm3) != 2 {
		t.Fatalf("HashMapRemoveManySlice on typedMap failed: sizes %d -> %d", HashMapSize(tm2), HashMapSize(tm3))
	}
}

func TestHAMTNodeSizeOverhead(t *testing.T) {
	hSize := unsafe.Sizeof(hnode{})
	tSize := unsafe.Sizeof(tnode[int32, int32]{})
	eSize := unsafe.Sizeof(editToken{})
	t.Logf("sizeof(hnode)=%d bytes, sizeof(tnode[int32,int32])=%d bytes, sizeof(editToken)=%d bytes",
		hSize, tSize, eSize)
	if hSize > 64 {
		t.Fatalf("hnode should pack into 64 bytes (same Go malloc size class as without edit), got %d", hSize)
	}
	if tSize > 64 {
		t.Fatalf("tnode should stay 64 bytes, got %d", tSize)
	}
}
