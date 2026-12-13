package flickrt

// Typed HAMT-backed HashMap implementations for canonical Go-comparable keys
// (int32, string, and concrete comparable structs/tuples/ADTs/records/options).
// All typedMap values implement hashMapAny so dynamic HashMap operations and
// polymorphic code interoperate transparently without breaking persistence,
// equality, hashing, or walk order.

type typedMapMeta[K comparable, V any] struct {
	kind   witnessKind
	hash   func(K) int32
	boxK   func(K) Value
	unboxK func(Value) K
	w      *Witness
}

func (meta *typedMapMeta[K, V]) toKeyValue(k K) Value {
	if meta.boxK != nil {
		return meta.boxK(k)
	}
	return k
}

func (meta *typedMapMeta[K, V]) fromKeyValue(v Value) (K, bool) {
	if meta.unboxK != nil {
		return meta.unboxK(v), true
	}
	k, ok := v.(K)
	return k, ok
}

type typedMap[K comparable, V any] struct {
	meta *typedMapMeta[K, V]
	root *tnode[K, V]
	size int32
}

func newIntMapMeta[V any]() *typedMapMeta[int32, V] {
	return &typedMapMeta[int32, V]{kind: witnessInt, hash: HashInt, w: eqHashIntWitness}
}

func newStringMapMeta[V any]() *typedMapMeta[string, V] {
	return &typedMapMeta[string, V]{kind: witnessString, hash: HashString, w: eqHashStringWitness}
}

func newComparableMapMeta[K comparable, V any](kc *keyCodec[K], w *Witness) *typedMapMeta[K, V] {
	return &typedMapMeta[K, V]{
		kind:   witnessComparable,
		hash:   kc.hash,
		boxK:   kc.boxK,
		unboxK: kc.unboxK,
		w:      w,
	}
}

func (m *typedMap[K, V]) mapSize() int32       { return m.size }
func (m *typedMap[K, V]) mapWitness() *Witness { return m.meta.w }
func (m *typedMap[K, V]) mapEmptyLike() Value  { return &typedMap[K, V]{meta: m.meta} }

func (m *typedMap[K, V]) mapGet(_ *Fiber, k Value) (Value, bool) {
	tk, ok := m.meta.fromKeyValue(k)
	if !ok {
		return nil, false
	}
	v, found := m.root.find(tk, m.meta.hash(tk))
	if !found {
		return nil, false
	}
	return v, true
}

func (m *typedMap[K, V]) mapGetHash(_ *Fiber, k Value, h int32) (Value, bool) {
	tk, ok := m.meta.fromKeyValue(k)
	if !ok {
		return nil, false
	}
	v, found := m.root.find(tk, h)
	if !found {
		return nil, false
	}
	return v, true
}

func (m *typedMap[K, V]) mapInsert(fb *Fiber, k, v Value) Value {
	tk, okK := m.meta.fromKeyValue(k)
	tv, okV := unboxValAny[V](v)
	if !okK || !okV {
		t := m.mapToTable()
		return mapOf(t.set(fb, k, v, t.w.of(fb, k), false))
	}
	h := m.meta.hash(tk)
	root, added := m.root.with(tentry[K, V]{key: tk, value: tv, hash: h}, 0, false)
	if root == m.root {
		return m
	}
	size := m.size
	if added {
		size++
	}
	return &typedMap[K, V]{meta: m.meta, root: root, size: size}
}

func (m *typedMap[K, V]) mapRemove(_ *Fiber, k Value) Value {
	tk, ok := m.meta.fromKeyValue(k)
	if !ok {
		return m
	}
	root, removed := m.root.without(tk, m.meta.hash(tk), 0)
	if !removed {
		return m
	}
	return &typedMap[K, V]{meta: m.meta, root: root, size: m.size - 1}
}

func (m *typedMap[K, V]) mapUnion(fb *Fiber, other Value) Value {
	if om, ok := other.(*typedMap[K, V]); ok && m.meta.kind == om.meta.kind {
		if om.size == 0 {
			return m
		}
		sess := newTypedSession(m.root, m.size)
		om.root.each(func(k K, v V, h int32) bool {
			sess.set(k, v, h, false)
			return true
		})
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[K, V]{meta: m.meta, root: root, size: size}
	}
	sess := newTypedSession(m.root, m.size)
	fallback := false
	mapEach(other, func(k, v Value, _ int32) bool {
		tk, okK := m.meta.fromKeyValue(k)
		tv, okV := unboxValAny[V](v)
		if !okK || !okV {
			fallback = true
			return false
		}
		sess.set(tk, tv, m.meta.hash(tk), false)
		return true
	})
	root, size, changed := sess.finish()
	if fallback {
		return HashMapUnion(fb, mapOf(m.mapToTable()), other)
	}
	if !changed {
		return m
	}
	return &typedMap[K, V]{meta: m.meta, root: root, size: size}
}

func (m *typedMap[K, V]) mapRemoveMany(fb *Fiber, keys []Value) Value {
	return m.mapRemoveManyIter(fb, len(keys), func(i int) Value { return keys[i] })
}

func (m *typedMap[K, V]) mapRemoveManyIter(_ *Fiber, n int, at func(int) Value) Value {
	sess := newTypedSession(m.root, m.size)
	for i := range n {
		tk, ok := m.meta.fromKeyValue(at(i))
		if !ok {
			continue
		}
		sess.deleteKey(tk, m.meta.hash(tk))
	}
	root, size, changed := sess.finish()
	if !changed {
		return m
	}
	return &typedMap[K, V]{meta: m.meta, root: root, size: size}
}

func (m *typedMap[K, V]) mapSetMany(fb *Fiber, items []Value) Value {
	return m.mapSetManyIter(fb, len(items), func(i int) (Value, Value) {
		pair := items[i].([]Value)
		return pair[0], pair[1]
	})
}

func (m *typedMap[K, V]) mapSetManyIter(fb *Fiber, n int, at func(int) (Value, Value)) Value {
	sess := newTypedSession(m.root, m.size)
	for i := range n {
		k, v := at(i)
		tk, okK := m.meta.fromKeyValue(k)
		tv, okV := unboxValAny[V](v)
		if !okK || !okV {
			sess.finish()
			ts := m.mapToTable().transient()
			for j := range n {
				jk, jv := at(j)
				ts.set(fb, jk, jv, ts.w.of(fb, jk), false)
			}
			return mapOf(ts.finish())
		}
		sess.set(tk, tv, m.meta.hash(tk), false)
	}
	root, size, changed := sess.finish()
	if !changed {
		return m
	}
	return &typedMap[K, V]{meta: m.meta, root: root, size: size}
}

func (m *typedMap[K, V]) mapFilter(fb *Fiber, f Value) Value {
	root, count := m.root.kept(func(k K, v V, _ int32) bool {
		return Bool(Apply2(fb, f, v, m.meta.toKeyValue(k)))
	})
	return &typedMap[K, V]{meta: m.meta, root: root, size: count}
}

func (m *typedMap[K, V]) mapEach(f func(k, v Value, h int32) bool) bool {
	return m.root.each(func(k K, v V, h int32) bool {
		return f(m.meta.toKeyValue(k), v, h)
	})
}

func (m *typedMap[K, V]) mapToTable() *table {
	s := empty(m.meta.w).transient()
	m.root.each(func(k K, v V, h int32) bool {
		s.putUnique(entry{m.meta.toKeyValue(k), v, h})
		return true
	})
	return s.finish()
}

// HashMapEmptyInt creates an empty typed HAMT map with canonical int32 keys.
func HashMapEmptyInt[V any]() Value {
	return &typedMap[int32, V]{meta: newIntMapMeta[V]()}
}

// HashMapEmptyString creates an empty typed HAMT map with canonical string keys.
func HashMapEmptyString[V any]() Value {
	return &typedMap[string, V]{meta: newStringMapMeta[V]()}
}

// HashMapEmptyComparable creates an empty typed HAMT map for a canonical Go-comparable key K.
func HashMapEmptyComparable[K comparable, V any](hashFn func(K) int32, boxK func(K) Value, unboxK func(Value) K) Value {
	w := eqHashComparableWitness(hashFn, boxK, unboxK)
	return &typedMap[K, V]{meta: newComparableMapMeta[K, V](w.codec.(*keyCodec[K]), w)}
}

// HashMapInsertInt inserts an int32 key and typed value V into m without boxing on the fast path.
func HashMapInsertInt[V any](fb *Fiber, k int32, v V, m Value) Value {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		root, added := tm.root.with(tentry[int32, V]{key: k, value: v, hash: optimize(k)}, 0, false)
		if root == tm.root {
			return m
		}
		size := tm.size
		if added {
			size++
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: size}
	}
	if mapSize(m) == 0 && mapWitness(m).kind == witnessInt {
		root, _ := (*tnode[int32, V])(nil).with(tentry[int32, V]{key: k, value: v, hash: optimize(k)}, 0, false)
		return &typedMap[int32, V]{meta: newIntMapMeta[V](), root: root, size: 1}
	}
	return HashMapInsert(fb, k, v, m)
}

// HashMapInsertString inserts a string key and typed value V into m without boxing on the fast path.
func HashMapInsertString[V any](fb *Fiber, k string, v V, m Value) Value {
	if tm, ok := m.(*typedMap[string, V]); ok {
		root, added := tm.root.with(tentry[string, V]{key: k, value: v, hash: hashString(k)}, 0, false)
		if root == tm.root {
			return m
		}
		size := tm.size
		if added {
			size++
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: size}
	}
	if mapSize(m) == 0 && mapWitness(m).kind == witnessString {
		root, _ := (*tnode[string, V])(nil).with(tentry[string, V]{key: k, value: v, hash: hashString(k)}, 0, false)
		return &typedMap[string, V]{meta: newStringMapMeta[V](), root: root, size: 1}
	}
	return HashMapInsert(fb, k, v, m)
}

// HashMapInsertComparable inserts a comparable key K and typed value V into m without boxing on the fast path.
func HashMapInsertComparable[K comparable, V any](fb *Fiber, k K, v V, m Value, boxK func(K) Value) Value {
	if tm, ok := m.(*typedMap[K, V]); ok {
		root, added := tm.root.with(tentry[K, V]{key: k, value: v, hash: tm.meta.hash(k)}, 0, false)
		if root == tm.root {
			return m
		}
		size := tm.size
		if added {
			size++
		}
		return &typedMap[K, V]{meta: tm.meta, root: root, size: size}
	}
	if mapSize(m) == 0 {
		if w := mapWitness(m); w.kind == witnessComparable {
			if kc, ok := w.codec.(*keyCodec[K]); ok {
				root, _ := (*tnode[K, V])(nil).with(tentry[K, V]{key: k, value: v, hash: kc.hash(k)}, 0, false)
				return &typedMap[K, V]{meta: newComparableMapMeta[K, V](kc, w), root: root, size: 1}
			}
		}
	}
	return HashMapInsert(fb, boxKeyWith(k, boxK), v, m)
}

// HashMapRemoveInt removes an int32 key from m without boxing on the fast path.
func HashMapRemoveInt[V any](fb *Fiber, k int32, m Value) Value {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		root, removed := tm.root.without(k, optimize(k), 0)
		if !removed {
			return m
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: tm.size - 1}
	}
	return HashMapRemove(fb, k, m)
}

// HashMapRemoveString removes a string key from m without boxing on the fast path.
func HashMapRemoveString[V any](fb *Fiber, k string, m Value) Value {
	if tm, ok := m.(*typedMap[string, V]); ok {
		root, removed := tm.root.without(k, hashString(k), 0)
		if !removed {
			return m
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: tm.size - 1}
	}
	return HashMapRemove(fb, k, m)
}

// HashMapRemoveComparable removes a comparable key K from m without boxing on the fast path.
func HashMapRemoveComparable[K comparable, V any](fb *Fiber, k K, m Value, boxK func(K) Value) Value {
	if tm, ok := m.(*typedMap[K, V]); ok {
		root, removed := tm.root.without(k, tm.meta.hash(k), 0)
		if !removed {
			return m
		}
		return &typedMap[K, V]{meta: tm.meta, root: root, size: tm.size - 1}
	}
	return HashMapRemove(fb, boxKeyWith(k, boxK), m)
}

func hashMapModifyTypedFallback[V any](fb *Fiber, k Value, f func(*Fiber, V) V, m Value) Value {
	v, found := hashMapLookup(fb, k, m)
	if !found {
		return m
	}
	var tv V
	if v != nil {
		tv = v.(V)
	}
	return HashMapInsert(fb, k, f(fb, tv), m)
}

// HashMapModifyInt modifies the value at int32 key k in a single HAMT pass when present.
func HashMapModifyInt[V any](fb *Fiber, k int32, f func(*Fiber, V) V, m Value) Value {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		root, found := tm.root.modify(fb, k, optimize(k), 0, f)
		if !found {
			return m
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: tm.size}
	}
	return hashMapModifyTypedFallback(fb, k, f, m)
}

// HashMapModifyString modifies the value at string key k in a single HAMT pass when present.
func HashMapModifyString[V any](fb *Fiber, k string, f func(*Fiber, V) V, m Value) Value {
	if tm, ok := m.(*typedMap[string, V]); ok {
		root, found := tm.root.modify(fb, k, hashString(k), 0, f)
		if !found {
			return m
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: tm.size}
	}
	return hashMapModifyTypedFallback(fb, k, f, m)
}

// HashMapModifyComparable modifies the value at comparable key K in a single HAMT pass when present.
func HashMapModifyComparable[K comparable, V any](fb *Fiber, k K, f func(*Fiber, V) V, m Value, boxK func(K) Value) Value {
	if tm, ok := m.(*typedMap[K, V]); ok {
		root, found := tm.root.modify(fb, k, tm.meta.hash(k), 0, f)
		if !found {
			return m
		}
		return &typedMap[K, V]{meta: tm.meta, root: root, size: tm.size}
	}
	return hashMapModifyTypedFallback(fb, boxKeyWith(k, boxK), f, m)
}

// HashMapHasBool reports whether m contains k as an unboxed Go bool.
func HashMapHasBool(fb *Fiber, k, m Value) bool {
	_, ok := hashMapLookup(fb, k, m)
	return ok
}

// HashMapHasHashBool reports whether m contains k at precomputed hash h as an unboxed Go bool.
func HashMapHasHashBool(fb *Fiber, k Value, h int32, m Value) bool {
	_, ok := hashMapLookupHash(fb, k, h, m)
	return ok
}

// HashMapHasInt reports whether m contains int32 key k without boxing on the fast path.
func HashMapHasInt[V any](fb *Fiber, k int32, m Value) bool {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		_, found := tm.root.find(k, optimize(k))
		return found
	}
	_, ok := hashMapLookup(fb, k, m)
	return ok
}

// HashMapHasString reports whether m contains string key k without boxing on the fast path.
func HashMapHasString[V any](fb *Fiber, k string, m Value) bool {
	if tm, ok := m.(*typedMap[string, V]); ok {
		_, found := tm.root.find(k, hashString(k))
		return found
	}
	_, ok := hashMapLookup(fb, k, m)
	return ok
}

// HashMapHasComparable reports whether m contains comparable key K without boxing on the fast path.
func HashMapHasComparable[K comparable, V any](fb *Fiber, k K, m Value, boxK func(K) Value) bool {
	if tm, ok := m.(*typedMap[K, V]); ok {
		_, found := tm.root.find(k, tm.meta.hash(k))
		return found
	}
	_, ok := hashMapLookup(fb, boxKeyWith(k, boxK), m)
	return ok
}
