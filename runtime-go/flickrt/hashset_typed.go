package flickrt

// Typed HAMT-backed HashSet implementations for canonical Go-comparable keys
// using tnode[K, struct{}] (zero-byte value slot).

type typedSetMeta[K comparable] struct {
	kind   witnessKind
	hash   func(K) int32
	boxK   func(K) Value
	unboxK func(Value) K
	w      *Witness
}

func (meta *typedSetMeta[K]) toKeyValue(k K) Value {
	if meta.boxK != nil {
		return meta.boxK(k)
	}
	return k
}

func (meta *typedSetMeta[K]) fromKeyValue(v Value) (K, bool) {
	if meta.unboxK != nil {
		return meta.unboxK(v), true
	}
	k, ok := v.(K)
	return k, ok
}

type typedSet[K comparable] struct {
	meta *typedSetMeta[K]
	root *tnode[K, struct{}]
	size int32
}

var (
	intSetMeta    = &typedSetMeta[int32]{kind: witnessInt, hash: HashInt, w: eqHashIntWitness}
	stringSetMeta = &typedSetMeta[string]{kind: witnessString, hash: HashString, w: eqHashStringWitness}
)

func newComparableSetMeta[K comparable](kc *keyCodec[K], w *Witness) *typedSetMeta[K] {
	return &typedSetMeta[K]{
		kind:   witnessComparable,
		hash:   kc.hash,
		boxK:   kc.boxK,
		unboxK: kc.unboxK,
		w:      w,
	}
}

func (s *typedSet[K]) setSize() int32       { return s.size }
func (s *typedSet[K]) setWitness() *Witness { return s.meta.w }
func (s *typedSet[K]) setEmptyLike() Value  { return &typedSet[K]{meta: s.meta} }

func (s *typedSet[K]) setMember(_ *Fiber, x Value) bool {
	tk, ok := s.meta.fromKeyValue(x)
	if !ok {
		return false
	}
	_, found := s.root.find(tk, s.meta.hash(tk))
	return found
}

func (s *typedSet[K]) setInsert(fb *Fiber, x Value) Value {
	tk, ok := s.meta.fromKeyValue(x)
	if !ok {
		t := s.setToTable()
		return setOf(t.set(fb, x, Unit, t.w.of(fb, x), true))
	}
	root, added := s.root.with(tentry[K, struct{}]{key: tk, hash: s.meta.hash(tk)}, 0, true)
	if !added {
		return s
	}
	return &typedSet[K]{meta: s.meta, root: root, size: s.size + 1}
}

func (s *typedSet[K]) setRemove(_ *Fiber, x Value) Value {
	tk, ok := s.meta.fromKeyValue(x)
	if !ok {
		return s
	}
	root, removed := s.root.without(tk, s.meta.hash(tk), 0)
	if !removed {
		return s
	}
	return &typedSet[K]{meta: s.meta, root: root, size: s.size - 1}
}

func (s *typedSet[K]) setUnion(fb *Fiber, other Value) Value {
	if os, ok := other.(*typedSet[K]); ok && s.meta.kind == os.meta.kind {
		if os.size == 0 {
			return s
		}
		token := new(editToken)
		root, size := s.root, s.size
		os.root.each(func(k K, _ struct{}, h int32) bool {
			var added bool
			root, added = root.withTransient(tentry[K, struct{}]{key: k, hash: h}, 0, true, token)
			if added {
				size++
			}
			return true
		})
		if root == s.root && size == s.size {
			return s
		}
		return &typedSet[K]{meta: s.meta, root: root, size: size}
	}
	token := new(editToken)
	root, size := s.root, s.size
	fallback := false
	setEach(other, func(k Value, _ int32) bool {
		tk, ok := s.meta.fromKeyValue(k)
		if !ok {
			fallback = true
			return false
		}
		var added bool
		root, added = root.withTransient(tentry[K, struct{}]{key: tk, hash: s.meta.hash(tk)}, 0, true, token)
		if added {
			size++
		}
		return true
	})
	if fallback {
		return HashSetUnion(fb, setOf(s.setToTable()), other)
	}
	if root == s.root && size == s.size {
		return s
	}
	return &typedSet[K]{meta: s.meta, root: root, size: size}
}

func (s *typedSet[K]) setFilter(keep func(Value) bool) Value {
	root, count := s.root.kept(func(k K, _ struct{}, _ int32) bool {
		return keep(s.meta.toKeyValue(k))
	})
	return &typedSet[K]{meta: s.meta, root: root, size: count}
}

func (s *typedSet[K]) setEach(f func(k Value, h int32) bool) bool {
	return s.root.each(func(k K, _ struct{}, h int32) bool {
		return f(s.meta.toKeyValue(k), h)
	})
}

func (s *typedSet[K]) setToTable() *table {
	out := &table{w: s.meta.w}
	s.root.each(func(k K, _ struct{}, h int32) bool {
		out.root, _ = out.root.withMut(nil, nil, entry{s.meta.toKeyValue(k), Unit, h}, 0, false)
		out.size++
		return true
	})
	return out
}

// HashSetEmptyInt creates an empty typed int32 HashSet.
func HashSetEmptyInt() Value { return &typedSet[int32]{meta: intSetMeta} }

// HashSetEmptyString creates an empty typed string HashSet.
func HashSetEmptyString() Value { return &typedSet[string]{meta: stringSetMeta} }

// HashSetEmptyComparable creates an empty typed HashSet for comparable key K.
func HashSetEmptyComparable[K comparable](hashFn func(K) int32, boxK func(K) Value, unboxK func(Value) K) Value {
	w := eqHashComparableWitness(hashFn, boxK, unboxK)
	return &typedSet[K]{meta: newComparableSetMeta[K](w.codec.(*keyCodec[K]), w)}
}

// HashSetInsertInt inserts an int32 element without boxing on the fast path.
func HashSetInsertInt(fb *Fiber, x int32, s Value) Value {
	if ts, ok := s.(*typedSet[int32]); ok {
		root, added := ts.root.with(tentry[int32, struct{}]{key: x, hash: optimize(x)}, 0, true)
		if !added {
			return s
		}
		return &typedSet[int32]{meta: ts.meta, root: root, size: ts.size + 1}
	}
	if hs, ok := s.(HashSet); ok && hs.size == 0 && hs.w.kind == witnessInt {
		root, _ := (*tnode[int32, struct{}])(nil).with(tentry[int32, struct{}]{key: x, hash: optimize(x)}, 0, true)
		return &typedSet[int32]{meta: intSetMeta, root: root, size: 1}
	}
	return HashSetInsert(fb, x, s)
}

// HashSetInsertString inserts a string element without boxing on the fast path.
func HashSetInsertString(fb *Fiber, x string, s Value) Value {
	if ts, ok := s.(*typedSet[string]); ok {
		root, added := ts.root.with(tentry[string, struct{}]{key: x, hash: hashString(x)}, 0, true)
		if !added {
			return s
		}
		return &typedSet[string]{meta: ts.meta, root: root, size: ts.size + 1}
	}
	if hs, ok := s.(HashSet); ok && hs.size == 0 && hs.w.kind == witnessString {
		root, _ := (*tnode[string, struct{}])(nil).with(tentry[string, struct{}]{key: x, hash: hashString(x)}, 0, true)
		return &typedSet[string]{meta: stringSetMeta, root: root, size: 1}
	}
	return HashSetInsert(fb, x, s)
}

// HashSetInsertComparable inserts a comparable element K without boxing on the fast path.
func HashSetInsertComparable[K comparable](fb *Fiber, x K, s Value, boxK func(K) Value) Value {
	if ts, ok := s.(*typedSet[K]); ok {
		root, added := ts.root.with(tentry[K, struct{}]{key: x, hash: ts.meta.hash(x)}, 0, true)
		if !added {
			return s
		}
		return &typedSet[K]{meta: ts.meta, root: root, size: ts.size + 1}
	}
	if hs, ok := s.(HashSet); ok && hs.size == 0 && hs.w.kind == witnessComparable {
		if kc, ok := hs.w.codec.(*keyCodec[K]); ok {
			root, _ := (*tnode[K, struct{}])(nil).with(tentry[K, struct{}]{key: x, hash: kc.hash(x)}, 0, true)
			return &typedSet[K]{meta: newComparableSetMeta[K](kc, hs.w), root: root, size: 1}
		}
	}
	return HashSetInsert(fb, boxKeyWith(x, boxK), s)
}

// HashSetRemoveInt removes an int32 element without boxing on the fast path.
func HashSetRemoveInt(fb *Fiber, x int32, s Value) Value {
	if ts, ok := s.(*typedSet[int32]); ok {
		root, removed := ts.root.without(x, optimize(x), 0)
		if !removed {
			return s
		}
		return &typedSet[int32]{meta: ts.meta, root: root, size: ts.size - 1}
	}
	return HashSetRemove(fb, x, s)
}

// HashSetRemoveString removes a string element without boxing on the fast path.
func HashSetRemoveString(fb *Fiber, x string, s Value) Value {
	if ts, ok := s.(*typedSet[string]); ok {
		root, removed := ts.root.without(x, hashString(x), 0)
		if !removed {
			return s
		}
		return &typedSet[string]{meta: ts.meta, root: root, size: ts.size - 1}
	}
	return HashSetRemove(fb, x, s)
}

// HashSetRemoveComparable removes a comparable element K without boxing on the fast path.
func HashSetRemoveComparable[K comparable](fb *Fiber, x K, s Value, boxK func(K) Value) Value {
	if ts, ok := s.(*typedSet[K]); ok {
		root, removed := ts.root.without(x, ts.meta.hash(x), 0)
		if !removed {
			return s
		}
		return &typedSet[K]{meta: ts.meta, root: root, size: ts.size - 1}
	}
	return HashSetRemove(fb, boxKeyWith(x, boxK), s)
}

// HashSetMemberBool tests set membership returning an unboxed Go bool.
func HashSetMemberBool(fb *Fiber, x, s Value) bool { return setMemberBool(fb, x, s) }

// HashSetMemberInt tests int32 membership without boxing on the fast path.
func HashSetMemberInt(fb *Fiber, x int32, s Value) bool {
	if ts, ok := s.(*typedSet[int32]); ok {
		_, found := ts.root.find(x, optimize(x))
		return found
	}
	return setMemberBool(fb, x, s)
}

// HashSetMemberString tests string membership without boxing on the fast path.
func HashSetMemberString(fb *Fiber, x string, s Value) bool {
	if ts, ok := s.(*typedSet[string]); ok {
		_, found := ts.root.find(x, hashString(x))
		return found
	}
	return setMemberBool(fb, x, s)
}

// HashSetMemberComparable tests comparable K membership without boxing on the fast path.
func HashSetMemberComparable[K comparable](fb *Fiber, x K, s Value, boxK func(K) Value) bool {
	if ts, ok := s.(*typedSet[K]); ok {
		_, found := ts.root.find(x, ts.meta.hash(x))
		return found
	}
	return setMemberBool(fb, boxKeyWith(x, boxK), s)
}

// HashSetFromListSlice builds a HashSet directly from a typed Go slice.
func HashSetFromListSlice[K any](fb *Fiber, w Value, xs []K, boxK func(K) Value) Value {
	t := empty(w)
	for _, x := range xs {
		var bx Value = x
		if boxK != nil {
			bx = boxK(x)
		}
		t.putMut(fb, bx, Unit, t.w.of(fb, bx), true)
	}
	return setOf(t)
}

// HashSetFromListIntSlice builds a typed int32 HashSet when `w` is canonical `EqHashInt`.
func HashSetFromListIntSlice(fb *Fiber, w Value, xs []int32) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessInt {
		var root *tnode[int32, struct{}]
		var size int32
		for _, x := range xs {
			var added bool
			root, added = root.withMut(tentry[int32, struct{}]{key: x, hash: optimize(x)}, 0, true)
			if added {
				size++
			}
		}
		return &typedSet[int32]{meta: intSetMeta, root: root, size: size}
	}
	return HashSetFromListSlice(fb, w, xs, nil)
}

// HashSetFromListStringSlice builds a typed string HashSet when `w` is canonical `EqHashString`.
func HashSetFromListStringSlice(fb *Fiber, w Value, xs []string) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessString {
		var root *tnode[string, struct{}]
		var size int32
		for _, x := range xs {
			var added bool
			root, added = root.withMut(tentry[string, struct{}]{key: x, hash: hashString(x)}, 0, true)
			if added {
				size++
			}
		}
		return &typedSet[string]{meta: stringSetMeta, root: root, size: size}
	}
	return HashSetFromListSlice(fb, w, xs, nil)
}

// HashSetFromListComparableSlice builds a typed K HashSet when `w` matches `EqHashComparable[K]`.
func HashSetFromListComparableSlice[K comparable](fb *Fiber, w Value, xs []K, boxK func(K) Value) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessComparable {
		if kc, ok := wi.codec.(*keyCodec[K]); ok {
			var root *tnode[K, struct{}]
			var size int32
			for _, x := range xs {
				var added bool
				root, added = root.withMut(tentry[K, struct{}]{key: x, hash: kc.hash(x)}, 0, true)
				if added {
					size++
				}
			}
			return &typedSet[K]{meta: newComparableSetMeta[K](kc, wi), root: root, size: size}
		}
	}
	return HashSetFromListSlice(fb, w, xs, boxK)
}
