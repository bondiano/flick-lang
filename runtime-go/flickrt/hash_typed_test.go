package flickrt

import (
	"strconv"
	"testing"
)

type testPairKey struct {
	a int32
	b Opt[int32]
}

func testPairHash(k testPairKey) int32 {
	h := HashCombine(HashInt(k.a), int32(0))
	if k.b.Ok {
		h = HashCombine(h, HashCombine(HashString("Some"), HashInt(k.b.Val)))
	} else {
		h = HashCombine(h, HashString("None"))
	}
	return optimize(h)
}

func testPairBox(k testPairKey) Value {
	return []Value{k.a, BoxOptInt(k.b)}
}

func testPairUnbox(v Value) testPairKey {
	s := v.([]Value)
	return testPairKey{a: AsInt(s[0]), b: AsOptInt(s[1])}
}

func testPairCollidingHash(k testPairKey) int32 {
	// Deliberately only 4 hash buckets to stress collision leaves heavily.
	return k.a & 3
}

// Streaming early-exit tests: HashMapFindFirst, HashMapSome, HashMapEvery,
// HashSetIsSubset, HashSetSome, HashSetEvery must stop early without
// allocating an []entry slice of the whole map/set.
func TestHashMapStreamingEarlyExit(t *testing.T) {
	small := HashMapEmptyInt[int32]()
	large := HashMapEmptyInt[int32]()
	for i := int32(0); i < 64; i++ {
		small = HashMapInsertInt(nil, i, i*10, small)
	}
	for i := int32(0); i < 4096; i++ {
		large = HashMapInsertInt(nil, i, i*10, large)
	}
	// Also test dynamic HashMap{*table}.
	dynLarge := mapOf(large.(hashMapAny).mapToTable())

	for _, tc := range []struct {
		name string
		m    Value
	}{
		{"typed-4096", large},
		{"dynamic-4096", dynLarge},
	} {
		t.Run(tc.name, func(t *testing.T) {
			visits := 0
			predTrue := Curry2(func(_ *Fiber, v, k Value) Value {
				visits++
				return true
			})
			if !Bool(HashMapSome(nil, predTrue, tc.m)) {
				t.Fatal("HashMapSome expected true")
			}
			if visits != 1 {
				t.Fatalf("HashMapSome visited %d entries, want 1", visits)
			}

			visits = 0
			predFalse := Curry2(func(_ *Fiber, v, k Value) Value {
				visits++
				return false
			})
			if Bool(HashMapEvery(nil, predFalse, tc.m)) {
				t.Fatal("HashMapEvery expected false")
			}
			if visits != 1 {
				t.Fatalf("HashMapEvery visited %d entries, want 1", visits)
			}

			visits = 0
			found := HashMapFindFirst(nil, predTrue, tc.m)
			if !IsSome(found) {
				t.Fatal("HashMapFindFirst expected Some")
			}
			if visits != 1 {
				t.Fatalf("HashMapFindFirst visited %d entries, want 1", visits)
			}

			// Verify 0-slice-alloc scaling: large must allocate the same constant
			// number of objects as small on immediate early exit.
			smallAllocs := testing.AllocsPerRun(20, func() {
				_ = HashMapSome(nil, predTrue, small)
			})
			largeAllocs := testing.AllocsPerRun(20, func() {
				_ = HashMapSome(nil, predTrue, tc.m)
			})
			if largeAllocs > smallAllocs+2 {
				t.Fatalf("HashMapSome allocs scaled with size: small=%.1f large=%.1f", smallAllocs, largeAllocs)
			}
		})
	}
}

func TestHashSetStreamingEarlyExit(t *testing.T) {
	large := HashSetEmptyInt()
	other := HashSetEmptyInt()
	for i := int32(0); i < 4096; i++ {
		large = HashSetInsertInt(nil, i, large)
		if i > 10 {
			other = HashSetInsertInt(nil, i, other)
		}
	}
	dynLarge := setOf(large.(hashSetAny).setToTable())
	dynOther := setOf(other.(hashSetAny).setToTable())

	for _, tc := range []struct {
		name  string
		s     Value
		other Value
	}{
		{"typed-4096", large, other},
		{"dynamic-4096", dynLarge, dynOther},
	} {
		t.Run(tc.name, func(t *testing.T) {
			visits := 0
			predTrue := Fn(func(_ *Fiber, _ Value) Value {
				visits++
				return true
			})
			if !Bool(HashSetSome(nil, predTrue, tc.s)) {
				t.Fatal("HashSetSome expected true")
			}
			if visits != 1 {
				t.Fatalf("HashSetSome visited %d entries, want 1", visits)
			}

			visits = 0
			predFalse := Fn(func(_ *Fiber, _ Value) Value {
				visits++
				return false
			})
			if Bool(HashSetEvery(nil, predFalse, tc.s)) {
				t.Fatal("HashSetEvery expected false")
			}
			if visits != 1 {
				t.Fatalf("HashSetEvery visited %d entries, want 1", visits)
			}

			if Bool(HashSetIsSubset(nil, tc.other, tc.s)) {
				t.Fatal("HashSetIsSubset expected false")
			}
			if !Bool(HashSetIsSubset(nil, tc.s, tc.other)) {
				t.Fatal("HashSetIsSubset expected true")
			}

			allocs := testing.AllocsPerRun(20, func() {
				_ = HashSetIsSubset(nil, tc.other, tc.s)
			})
			if allocs > 2 {
				t.Fatalf("HashSetIsSubset early exit allocated %.1f objects (expected <=2)", allocs)
			}
		})
	}
}

func TestHashMapReduceApply3ZeroCurrying(t *testing.T) {
	m := HashMapEmptyInt[int32]()
	var want int32
	for i := int32(0); i < 200; i++ {
		m = HashMapInsertInt(nil, i, i*3, m)
		want += i + i*3
	}
	fn3 := Curry3(func(_ *Fiber, acc, v, k Value) Value {
		return AsInt(acc) + AsInt(v) + AsInt(k)
	})
	got := AsInt(HashMapReduce(nil, int32(0), fn3, m))
	if got != want {
		t.Fatalf("HashMapReduce = %d, want %d", got, want)
	}
	// Typed reduce should match and allocate 0 per call.
	gotTyped := HashMapReduceInt[int32, int32](nil, 0, func(_ *Fiber, acc, v, k int32) int32 {
		return acc + v + k
	}, m)
	if gotTyped != want {
		t.Fatalf("HashMapReduceInt = %d, want %d", gotTyped, want)
	}
	allocs := testing.AllocsPerRun(50, func() {
		_ = HashMapReduceInt[int32, int32](nil, 0, func(_ *Fiber, acc, v, k int32) int32 {
			return acc + v + k
		}, m)
	})
	if allocs != 0 {
		t.Fatalf("HashMapReduceInt allocated %.1f objects, want 0", allocs)
	}
}

func TestHashMapFlatMapAndHashSetMapStreaming(t *testing.T) {
	m := HashMapEmptyInt[int32]()
	for i := int32(1); i <= 20; i++ {
		m = HashMapInsertInt(nil, i, i*10, m)
	}
	fm := HashMapFlatMap(nil, Curry2(func(_ *Fiber, v, k Value) Value {
		ki := AsInt(k)
		vi := AsInt(v)
		sub := HashMapEmptyInt[int32]()
		sub = HashMapInsertInt(nil, ki, vi, sub)
		sub = HashMapInsertInt(nil, ki+100, vi+1, sub)
		return sub
	}), m)
	if HashMapSize(fm) != 40 {
		t.Fatalf("HashMapFlatMap size = %d, want 40", HashMapSize(fm))
	}
	for i := int32(1); i <= 20; i++ {
		if g := HashMapGetInt[int32](nil, i, fm); !g.Ok || g.Val != i*10 {
			t.Fatalf("missing %d: %+v", i, g)
		}
		if g := HashMapGetInt[int32](nil, i+100, fm); !g.Ok || g.Val != i*10+1 {
			t.Fatalf("missing %d: %+v", i+100, g)
		}
	}

	s := HashSetEmptyInt()
	for i := int32(0); i < 30; i++ {
		s = HashSetInsertInt(nil, i, s)
	}
	mapped := HashSetMap(nil, EqHashInt, Fn(func(_ *Fiber, v Value) Value {
		return AsInt(v) % 7
	}), s)
	if HashSetSize(mapped) != 7 {
		t.Fatalf("HashSetMap size = %d, want 7", HashSetSize(mapped))
	}
	for i := int32(0); i < 7; i++ {
		if !HashSetMemberInt(nil, i, mapped) {
			t.Fatalf("HashSetMap missing %d", i)
		}
	}
}

// Heavy hash collisions, persistence across transient edits, primary-entry
// collision deletes, branch collapse, and exact walk-order parity with *table.
func TestTypedHAMTCollisionsPersistenceAndWalkOrder(t *testing.T) {
	w := eqHashComparableWitness(testPairCollidingHash, testPairBox, testPairUnbox)
	typed := HashMapEmptyComparable[testPairKey, int32](testPairCollidingHash, testPairBox, testPairUnbox)
	dyn := HashMapWith(w)

	type kv struct {
		k testPairKey
		v int32
	}
	var allKeys []testPairKey
	for i := int32(0); i < 120; i++ {
		var opt Opt[int32]
		if i%2 == 0 {
			opt = Opt[int32]{Val: i / 2, Ok: true}
		}
		k := testPairKey{a: i, b: opt}
		allKeys = append(allKeys, k)
		typed = HashMapInsertComparable(nil, k, i*7, typed, testPairBox)
		dyn = HashMapInsert(nil, testPairBox(k), i*7, dyn)
	}

	// Snapshot before transient bulk mutations (including updates to BOTH primary
	// and overflow collision entries in the same batch!).
	snap := typed
	batch := make([]kv, 0, 80)
	for i := int32(0); i < 40; i++ {
		batch = append(batch, kv{k: allKeys[i], v: i*7 + 1000})
	}
	for i := int32(120); i < 160; i++ {
		k := testPairKey{a: i}
		batch = append(batch, kv{k: k, v: i * 7})
	}
	updated := HashMapSetManyComparableSlice(nil, batch, snap, func(p kv) (testPairKey, int32) {
		return p.k, p.v
	}, testPairBox)
	for _, p := range batch {
		dyn = HashMapInsert(nil, testPairBox(p.k), p.v, dyn)
	}

	// Verify snap was NOT mutated by transient batch (including collision leaves).
	if HashMapSize(snap) != 120 {
		t.Fatalf("snap size mutated to %d, want 120", HashMapSize(snap))
	}
	for i, k := range allKeys {
		g := HashMapGetComparable[testPairKey, int32](nil, k, snap, testPairBox)
		if !g.Ok || g.Val != int32(i)*7 {
			t.Fatalf("snap[%d] = %+v, want %d", i, g, i*7)
		}
	}

	// Single-pass modify on existing and absent keys.
	miss := testPairKey{a: 9999}
	same := HashMapModifyComparable(nil, miss, func(_ *Fiber, v int32) int32 { return v + 1 }, updated, testPairBox)
	if same != updated {
		t.Fatal("HashMapModifyComparable on absent key should return identical map")
	}
	modKey := allKeys[5]
	updated2 := HashMapModifyComparable(nil, modKey, func(_ *Fiber, v int32) int32 { return v + 55 }, updated, testPairBox)
	dyn = HashMapModify(nil, testPairBox(modKey), Fn(func(_ *Fiber, v Value) Value { return AsInt(v) + 55 }), dyn)
	if g := HashMapGetComparable[testPairKey, int32](nil, modKey, updated, testPairBox); !g.Ok || g.Val != 5*7+1000 {
		t.Fatalf("updated mutated by modify: %+v", g)
	}
	if g := HashMapGetComparable[testPairKey, int32](nil, modKey, updated2, testPairBox); !g.Ok || g.Val != 5*7+1055 {
		t.Fatalf("updated2 missing modified value: %+v", g)
	}

	// Transient remove_many deleting both primary and collision entries; verify
	// persistence of updated2 and exact walk-order parity with dynamic table.
	toRemove := make([]testPairKey, 0, 50)
	for i := 0; i < 50; i++ {
		toRemove = append(toRemove, allKeys[i])
		dyn = HashMapRemove(nil, testPairBox(allKeys[i]), dyn)
	}
	afterDel := HashMapRemoveManyComparableSlice[testPairKey, int32](nil, toRemove, updated2, testPairBox)
	if HashMapSize(updated2) != 160 {
		t.Fatalf("updated2 size mutated to %d", HashMapSize(updated2))
	}
	if HashMapSize(afterDel) != HashMapSize(dyn) {
		t.Fatalf("size mismatch: typed=%d dyn=%d", HashMapSize(afterDel), HashMapSize(dyn))
	}
	if !Bool(HashMapEvery(nil, Curry2(func(fb *Fiber, v, k Value) Value {
		got := HashMapGet(fb, k, dyn)
		return IsSome(got) && UnwrapSome(got) == v
	}), afterDel)) {
		t.Fatalf("entry equality mismatch between typedMap and dynamic HashMap")
	}
	typedList := Show(HashMapToList(afterDel))
	dynList := Show(HashMapToList(dyn))
	if typedList != dynList {
		t.Fatalf("walk order mismatch:\ntyped=%s\ndyn  =%s", typedList, dynList)
	}
}

// Verify full interoperability:
// 1) typedMap/typedSet passed to dynamic & Tx operations
// 2) custom-witness dynamic HashMap/HashSet passed to typed operations
// 3) empty polymorphic/HashMapWith(EqHashInt) upgrading cleanly on typed insert
// 4) Opt/OptBool/OptRef/Opt[Value] including nil Value and zero allocs
func TestTypedDynamicInteropAndOptLookups(t *testing.T) {
	// 1. Custom witness map passed to typed string helpers must preserve case-blind semantics.
	cw := caseBlindWitness()
	cm := HashMapWith(cw)
	cm = HashMapInsertString(nil, "Hello", int32(1), cm)
	cm = HashMapInsertString(nil, "HELLO", int32(2), cm)
	if HashMapSize(cm) != 1 {
		t.Fatalf("case-blind insert size = %d, want 1", HashMapSize(cm))
	}
	if g := HashMapGetString[int32](nil, "hello", cm); !g.Ok || g.Val != 2 {
		t.Fatalf("case-blind get = %+v, want Some(2)", g)
	}
	if !HashMapHasString[int32](nil, "HeLLo", cm) {
		t.Fatal("case-blind has expected true")
	}
	cm = HashMapModifyString(nil, "hElLo", func(_ *Fiber, v int32) int32 { return v + 40 }, cm)
	if g := HashMapGetString[int32](nil, "HELLO", cm); !g.Ok || g.Val != 42 {
		t.Fatalf("case-blind modify = %+v, want Some(42)", g)
	}
	cm = HashMapRemoveString[int32](nil, "hello", cm)
	if HashMapSize(cm) != 0 {
		t.Fatalf("case-blind remove size = %d, want 0", HashMapSize(cm))
	}

	// 2. Empty HashMapWith(EqHashInt) and polymorphic empty typedMap[int32, Value]
	// upgrade to *typedMap[int32, int32] on first typed insert.
	m1 := HashMapInsertInt(nil, 7, int32(70), HashMapWith(EqHashInt))
	if _, ok := m1.(*typedMap[int32, int32]); !ok {
		t.Fatalf("expected HashMapWith(EqHashInt) to upgrade to *typedMap[int32, int32], got %T", m1)
	}
	m2 := HashMapInsertInt(nil, 7, int32(70), HashMapEmptyInt[Value]())
	if _, ok := m2.(*typedMap[int32, int32]); !ok {
		t.Fatalf("expected empty typedMap[int32, Value] to upgrade to *typedMap[int32, int32], got %T", m2)
	}

	// 3. OptBool, OptRef, Opt[Value] (including nil), and zero-alloc Opt[int32] hits/misses.
	mb := HashMapEmptyInt[bool]()
	mb = HashMapInsertInt(nil, 1, false, mb)
	mb = HashMapInsertInt(nil, 2, true, mb)
	if g := HashMapGetIntBool(nil, 1, mb); !g.IsSome() || g.Unwrap() != false {
		t.Fatalf("OptBool false = %v", g)
	}
	if g := HashMapGetIntBool(nil, 2, mb); !g.IsSome() || g.Unwrap() != true {
		t.Fatalf("OptBool true = %v", g)
	}
	if g := HashMapGetIntBool(nil, 3, mb); !g.IsNone() {
		t.Fatalf("OptBool none = %v", g)
	}

	mv := HashMapEmptyString[Value]()
	mv = HashMapInsertString[Value](nil, "nilv", nil, mv)
	mv = HashMapInsertString[Value](nil, "refv", Unit, mv)
	if g := HashMapGetString[Value](nil, "nilv", mv); !g.Ok || g.Val != nil {
		t.Fatalf("Opt[Value] nil hit = %+v, want {nil, true}", g)
	}
	if g := HashMapGetStringRef(nil, "refv", mv); !g.IsSome() || g.Unwrap() != Unit {
		t.Fatalf("OptRef hit = %+v", g)
	}
	if g := HashMapGetStringRef(nil, "miss", mv); !g.IsNone() {
		t.Fatalf("OptRef miss = %+v", g)
	}

	// Zero-allocation typed lookup check.
	allocsHit := testing.AllocsPerRun(100, func() {
		g := HashMapGetInt[int32](nil, 7, m1)
		if !g.Ok || g.Val != 70 {
			t.Fatal("bad hit")
		}
	})
	allocsMiss := testing.AllocsPerRun(100, func() {
		g := HashMapGetInt[int32](nil, 99, m1)
		if g.Ok {
			t.Fatal("bad miss")
		}
	})
	if allocsHit != 0 || allocsMiss != 0 {
		t.Fatalf("HashMapGetInt allocs hit=%.1f miss=%.1f, want 0", allocsHit, allocsMiss)
	}

	// 4. Typed HashSet interop with custom witness & dynamic HashSet ops.
	cs := HashSetWith(cw)
	cs = HashSetInsertString(nil, "Alpha", cs)
	if !HashSetMemberString(nil, "alpha", cs) || HashSetSize(cs) != 1 {
		t.Fatal("case-blind HashSet failed")
	}
	ts := HashSetFromListIntSlice(nil, EqHashInt, []int32{1, 2, 3, 2, 1})
	if HashSetSize(ts) != 3 || !HashSetMemberInt(nil, 2, ts) {
		t.Fatalf("HashSetFromListIntSlice bad: size=%d", HashSetSize(ts))
	}
	ts2 := HashSetFromListIntSlice(nil, EqHashInt, []int32{2, 3, 4})
	if HashSetSize(HashSetUnion(nil, ts, ts2)) != 4 {
		t.Fatal("typed HashSetUnion bad")
	}
	if HashSetSize(HashSetIntersection(nil, ts2, ts)) != 2 {
		t.Fatal("typed HashSetIntersection bad")
	}
	if HashSetSize(HashSetDifference(nil, ts2, ts)) != 1 {
		t.Fatal("typed HashSetDifference bad")
	}
}

func BenchmarkHashMapTypedGetInt(b *testing.B) {
	m := HashMapEmptyInt[int32]()
	for i := int32(0); i < 10000; i++ {
		m = HashMapInsertInt(nil, i, i*3, m)
	}
	b.ResetTimer()
	var sink int32
	for n := 0; n < b.N; n++ {
		if g := HashMapGetInt[int32](nil, int32(n%10000), m); g.Ok {
			sink += g.Val
		}
	}
	_ = sink
}

func BenchmarkHashMapTypedSetManyInt(b *testing.B) {
	type pair struct{ a, b int32 }
	base := make([]pair, 10000)
	batch := make([]pair, 10000)
	for i := range base {
		base[i] = pair{int32(i), int32(i)}
		batch[i] = pair{int32(i + 5000), int32(i * 2)}
	}
	unpack := func(p pair) (int32, int32) { return p.a, p.b }
	m0 := HashMapFromListIntSlice(nil, EqHashInt, base, unpack)
	b.ResetTimer()
	for n := 0; n < b.N; n++ {
		_ = HashMapSetManyIntSlice(nil, batch, m0, unpack)
	}
}

func BenchmarkHashMapTypedInsertComparable(b *testing.B) {
	keys := make([]testPairKey, 500)
	for i := range keys {
		var opt Opt[int32]
		if i%2 == 0 {
			opt = Opt[int32]{Val: int32(i), Ok: true}
		}
		keys[i] = testPairKey{a: int32(i), b: opt}
	}
	b.ResetTimer()
	for n := 0; n < b.N; n++ {
		m := HashMapEmptyComparable[testPairKey, int32](testPairHash, testPairBox, testPairUnbox)
		for i, k := range keys {
			m = HashMapInsertComparable(nil, k, int32(i), m, testPairBox)
		}
	}
}

func BenchmarkHashMapStreamingSomeEarlyExit(b *testing.B) {
	m := HashMapEmptyString[int32]()
	for i := int32(0); i < 4096; i++ {
		m = HashMapInsertString(nil, "k"+strconv.Itoa(int(i)), i, m)
	}
	pred := Curry2(func(_ *Fiber, v, k Value) Value { return true })
	b.ResetTimer()
	for n := 0; n < b.N; n++ {
		_ = HashMapSome(nil, pred, m)
	}
}

func BenchmarkHashMapTypedReduceString(b *testing.B) {
	m := HashMapEmptyString[int32]()
	for i := int32(0); i < 4096; i++ {
		m = HashMapInsertString(nil, "k"+strconv.Itoa(int(i)), i, m)
	}
	b.ResetTimer()
	for n := 0; n < b.N; n++ {
		_ = HashMapReduceString[int32, int32](nil, 0, func(_ *Fiber, acc, v int32, _ string) int32 {
			return acc + v
		}, m)
	}
}

func BenchmarkHashMapDynamicReduceApply3(b *testing.B) {
	m := HashMapEmptyString[int32]()
	for i := int32(0); i < 4096; i++ {
		m = HashMapInsertString(nil, "k"+strconv.Itoa(int(i)), i, m)
	}
	fn3 := Curry3(func(_ *Fiber, acc, v, _ Value) Value { return AsInt(acc) + AsInt(v) })
	b.ResetTimer()
	for n := 0; n < b.N; n++ {
		_ = HashMapReduce(nil, int32(0), fn3, m)
	}
}
