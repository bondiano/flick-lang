package flickrt

import (
	"math/rand/v2"
	"testing"
)

func snapshotTable(t *table) []entry {
	return t.all()
}

func assertTableEqual(t *testing.T, label string, got, want *table) {
	t.Helper()
	if got.size != want.size {
		t.Fatalf("%s: size = %d, want %d", label, got.size, want.size)
	}
	gotEntries := got.all()
	wantEntries := want.all()
	if len(gotEntries) != len(wantEntries) {
		t.Fatalf("%s: entry count = %d, want %d", label, len(gotEntries), len(wantEntries))
	}
	for i := range wantEntries {
		if gotEntries[i].hash != wantEntries[i].hash ||
			!Equals(gotEntries[i].key, wantEntries[i].key) ||
			!Equals(gotEntries[i].value, wantEntries[i].value) {
			t.Fatalf("%s: entry %d = %+v, want %+v", label, i, gotEntries[i], wantEntries[i])
		}
	}
	// Verify every key is reachable via lookup.
	for _, e := range wantEntries {
		v, ok := got.get(nil, e.key, e.hash)
		if !ok || !Equals(v, e.value) {
			t.Fatalf("%s: lookup(%v) = (%v, %v), want (%v, true)", label, e.key, v, ok, e.value)
		}
	}
}

func assertTypedMapEqual[K comparable, V comparable](t *testing.T, label string, got, want *typedMap[K, V]) {
	t.Helper()
	if got.size != want.size {
		t.Fatalf("%s: size = %d, want %d", label, got.size, want.size)
	}
	var gotList, wantList []tentry[K, V]
	got.root.each(func(k K, v V, h int32) bool {
		gotList = append(gotList, tentry[K, V]{key: k, value: v, hash: h})
		return true
	})
	want.root.each(func(k K, v V, h int32) bool {
		wantList = append(wantList, tentry[K, V]{key: k, value: v, hash: h})
		return true
	})
	if len(gotList) != len(wantList) {
		t.Fatalf("%s: walked %d entries, want %d", label, len(gotList), len(wantList))
	}
	for i := range wantList {
		if gotList[i] != wantList[i] {
			t.Fatalf("%s: walked entry %d = %+v, want %+v", label, i, gotList[i], wantList[i])
		}
	}
	for _, e := range wantList {
		v, ok := got.root.find(e.key, e.hash)
		if !ok || v != e.value {
			t.Fatalf("%s: find(%v) = (%v, %v), want (%v, true)", label, e.key, v, ok, e.value)
		}
	}
}

// Property test: apply random sequences of set, remove, and modify in a dynamic
// transient session started from a shared persistent map. After EVERY step,
// check that the session's map equals the persistent oracle (including exact
// walk order) and that the starting map and every earlier persistent version
// remain completely unchanged.
func TestHAMTTransientSessionPropertyDynamic(t *testing.T) {
	witnesses := []struct {
		name string
		w    *Witness
	}{
		{
			name: "spread",
			w: &Witness{
				eqFn:   func(_ *Fiber, a, b Value) bool { return a == b },
				hashFn: func(_ *Fiber, a Value) int32 { return optimize(a.(int32)) },
			},
		},
		{
			name: "heavy-collisions",
			w: &Witness{
				eqFn:   func(_ *Fiber, a, b Value) bool { return a == b },
				hashFn: func(_ *Fiber, a Value) int32 { return a.(int32) & 0x21 }, // only 4 distinct hashes!
			},
		},
		{
			name: "deep-shared-prefix",
			w: &Witness{
				eqFn:   func(_ *Fiber, a, b Value) bool { return a == b },
				hashFn: func(_ *Fiber, a Value) int32 { return (a.(int32) & 0x7) << 15 }, // collides in lowest 15 bits
			},
		},
	}

	for _, tc := range witnesses {
		t.Run(tc.name, func(t *testing.T) {
			rng := rand.New(rand.NewPCG(1058, 42))
			for trial := range 8 {
				// Build a shared persistent history of versions before starting the session.
				history := make([]*table, 0, 25)
				historySnaps := make([][]entry, 0, 25)
				oracle := empty(tc.w)
				for i := range 60 {
					k := int32(rng.IntN(80))
					v := int32(i*17 + trial)
					oracle = oracle.set(nil, k, v, tc.w.of(nil, k), false)
					if i%3 == 0 {
						history = append(history, oracle)
						historySnaps = append(historySnaps, snapshotTable(oracle))
					}
				}
				startMap := oracle
				startSnap := snapshotTable(startMap)

				// Start a transient session from the shared map.
				sess := startMap.transient()
				persistent := startMap

				for step := range 250 {
					k := int32(rng.IntN(96))
					h := tc.w.of(nil, k)
					op := rng.IntN(4)
					switch op {
					case 0: // set (overwrite)
						v := int32(step*31 + trial*7 + 1)
						sess.set(nil, k, v, h, false)
						persistent = persistent.set(nil, k, v, h, false)
					case 1: // set (keep existing)
						v := int32(step*37 + 3)
						sess.set(nil, k, v, h, true)
						persistent = persistent.set(nil, k, v, h, true)
					case 2: // remove
						sess.deleteKey(nil, k, h)
						persistent = persistent.deleteKey(nil, k)
					case 3: // modify
						delta := int32(rng.IntN(100) - 50)
						fn := func(_ *Fiber, cur Value) Value { return cur.(int32) + delta }
						sessFound := sess.modify(nil, k, h, fn)
						if cur, ok := persistent.get(nil, k, h); ok {
							if !sessFound {
								t.Fatalf("trial %d step %d: modify missed present key %d", trial, step, k)
							}
							persistent = persistent.set(nil, k, cur.(int32)+delta, h, false)
						} else if sessFound {
							t.Fatalf("trial %d step %d: modify hit absent key %d", trial, step, k)
						}
					}

					// Check after EVERY step: session view equals persistent oracle.
					curView := &table{w: sess.w, root: sess.root, size: sess.size}
					assertTableEqual(t, "session-step", curView, persistent)

					// Check starting map and every earlier persistent version unchanged.
					if gotStart := snapshotTable(startMap); !Equals(entriesAsValues(gotStart), entriesAsValues(startSnap)) {
						t.Fatalf("trial %d step %d: starting map mutated", trial, step)
					}
					for hi, ver := range history {
						if got := snapshotTable(ver); !Equals(entriesAsValues(got), entriesAsValues(historySnaps[hi])) {
							t.Fatalf("trial %d step %d: history version %d mutated", trial, step, hi)
						}
					}

					// Save persistent intermediate versions too.
					if step%25 == 0 {
						history = append(history, persistent)
						historySnaps = append(historySnaps, snapshotTable(persistent))
					}
				}

				// Finish session in O(1) and verify closed-token semantics.
				finished := sess.finish()
				if !sess.token.done {
					t.Fatal("finish() must mark editToken done")
				}
				assertTableEqual(t, "finished", finished, persistent)

				// Using a finished session must panic rather than silently mutate.
				assertPanics(t, "set after finish", func() {
					sess.set(nil, int32(1), int32(999), tc.w.of(nil, int32(1)), false)
				})
				assertPanics(t, "remove after finish", func() {
					sess.deleteKey(nil, int32(1), tc.w.of(nil, int32(1)))
				})
				assertPanics(t, "modify after finish", func() {
					sess.modify(nil, int32(1), tc.w.of(nil, int32(1)), func(_ *Fiber, v Value) Value { return v })
				})

				// Starting a second session from `finished` must treat all nodes of
				// `finished` as shared and never mutate `finished`.
				finishedSnap := snapshotTable(finished)
				sess2 := finished.transient()
				for k := int32(0); k < 96; k++ {
					h := tc.w.of(nil, k)
					if k%2 == 0 {
						sess2.set(nil, k, int32(-k-1), h, false)
					} else {
						sess2.deleteKey(nil, k, h)
					}
				}
				_ = sess2.finish()
				if got := snapshotTable(finished); !Equals(entriesAsValues(got), entriesAsValues(finishedSnap)) {
					t.Fatalf("trial %d: second session mutated first session's finished map", trial)
				}
			}
		})
	}
}

func entriesAsValues(es []entry) Value {
	out := make([]Value, len(es))
	for i, e := range es {
		out[i] = []Value{e.key, e.value, e.hash}
	}
	return out
}

func assertPanics(t *testing.T, label string, fn func()) {
	t.Helper()
	defer func() {
		if recover() == nil {
			t.Fatalf("%s: expected panic, got none", label)
		}
	}()
	fn()
}

// Property test for typed CHAMP HAMT sessions (`typedSession[int32, int32]`):
// random set/remove/modify sequences from a shared persistent map, asserting
// equality with persistent oracle and immutability of all prior versions after
// every step.
func TestHAMTTransientSessionPropertyTyped(t *testing.T) {
	hashers := []struct {
		name string
		hash func(int32) int32
	}{
		{"spread", optimize},
		{"heavy-collisions", func(k int32) int32 { return k & 0x21 }},
		{"deep-shared-prefix", func(k int32) int32 { return (k & 0x7) << 15 }},
	}

	for _, tc := range hashers {
		t.Run(tc.name, func(t *testing.T) {
			meta := &typedMapMeta[int32, int32]{
				kind: witnessComparable,
				hash: tc.hash,
				w: &Witness{
					eqFn:   func(_ *Fiber, a, b Value) bool { return a == b },
					hashFn: func(_ *Fiber, a Value) int32 { return tc.hash(a.(int32)) },
				},
			}
			rng := rand.New(rand.NewPCG(2058, 99))
			for trial := range 8 {
				history := make([]*typedMap[int32, int32], 0, 25)
				historySnaps := make([][]tentry[int32, int32], 0, 25)
				snapOf := func(m *typedMap[int32, int32]) []tentry[int32, int32] {
					var out []tentry[int32, int32]
					m.root.each(func(k, v, h int32) bool {
						out = append(out, tentry[int32, int32]{key: k, value: v, hash: h})
						return true
					})
					return out
				}

				oracle := &typedMap[int32, int32]{meta: meta}
				for i := range 60 {
					k := int32(rng.IntN(80))
					v := int32(i*19 + trial)
					root, added := oracle.root.with(tentry[int32, int32]{key: k, value: v, hash: tc.hash(k)}, 0, false)
					sz := oracle.size
					if added {
						sz++
					}
					oracle = &typedMap[int32, int32]{meta: meta, root: root, size: sz}
					if i%3 == 0 {
						history = append(history, oracle)
						historySnaps = append(historySnaps, snapOf(oracle))
					}
				}
				startMap := oracle
				startSnap := snapOf(startMap)

				sess := newTypedSession(startMap.root, startMap.size)
				persistent := startMap

				for step := range 250 {
					k := int32(rng.IntN(96))
					h := tc.hash(k)
					switch rng.IntN(4) {
					case 0: // set overwrite
						v := int32(step*29 + trial)
						sess.set(k, v, h, false)
						root, added := persistent.root.with(tentry[int32, int32]{key: k, value: v, hash: h}, 0, false)
						sz := persistent.size
						if added {
							sz++
						}
						persistent = &typedMap[int32, int32]{meta: meta, root: root, size: sz}
					case 1: // set keep
						v := int32(step*41 + 5)
						sess.set(k, v, h, true)
						root, added := persistent.root.with(tentry[int32, int32]{key: k, value: v, hash: h}, 0, true)
						sz := persistent.size
						if added {
							sz++
						}
						persistent = &typedMap[int32, int32]{meta: meta, root: root, size: sz}
					case 2: // remove
						sess.deleteKey(k, h)
						root, removed := persistent.root.without(k, h, 0)
						if removed {
							persistent = &typedMap[int32, int32]{meta: meta, root: root, size: persistent.size - 1}
						}
					case 3: // modify
						delta := int32(rng.IntN(100) - 50)
						fn := func(_ *Fiber, v int32) int32 { return v + delta }
						sessFound := sess.modify(nil, k, h, fn)
						root, found := persistent.root.modify(nil, k, h, 0, fn)
						if sessFound != found {
							t.Fatalf("trial %d step %d: modify found=%v, want %v", trial, step, sessFound, found)
						}
						if found {
							persistent = &typedMap[int32, int32]{meta: meta, root: root, size: persistent.size}
						}
					}

					curView := &typedMap[int32, int32]{meta: meta, root: sess.root, size: sess.size}
					assertTypedMapEqual(t, "typed-step", curView, persistent)

					if gotStart := snapOf(startMap); !tentriesEqual(gotStart, startSnap) {
						t.Fatalf("trial %d step %d: typed starting map mutated", trial, step)
					}
					for hi, ver := range history {
						if got := snapOf(ver); !tentriesEqual(got, historySnaps[hi]) {
							t.Fatalf("trial %d step %d: typed history %d mutated", trial, step, hi)
						}
					}
					if step%25 == 0 {
						history = append(history, persistent)
						historySnaps = append(historySnaps, snapOf(persistent))
					}
				}

				root, size, _ := sess.finish()
				if !sess.token.done {
					t.Fatal("typed finish() must mark editToken done")
				}
				finished := &typedMap[int32, int32]{meta: meta, root: root, size: size}
				assertTypedMapEqual(t, "typed-finished", finished, persistent)

				assertPanics(t, "typed set after finish", func() { sess.set(1, 2, tc.hash(1), false) })
				assertPanics(t, "typed remove after finish", func() { sess.deleteKey(1, tc.hash(1)) })
				assertPanics(t, "typed modify after finish", func() {
					sess.modify(nil, 1, tc.hash(1), func(_ *Fiber, v int32) int32 { return v })
				})

				finishedSnap := snapOf(finished)
				sess2 := newTypedSession(finished.root, finished.size)
				for k := int32(0); k < 96; k++ {
					h := tc.hash(k)
					if k%2 == 0 {
						sess2.set(k, -k-1, h, false)
					} else {
						sess2.deleteKey(k, h)
					}
				}
				_, _, _ = sess2.finish()
				if got := snapOf(finished); !tentriesEqual(got, finishedSnap) {
					t.Fatalf("trial %d: second typed session mutated first finished map", trial)
				}
			}
		})
	}
}

func tentriesEqual(a, b []tentry[int32, int32]) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
