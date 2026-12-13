package flickrt

// Typed bulk slice (`from_list`, `insert_many`, `remove_many`) and typed
// streaming `reduce` helpers for HashMap.

// HashMapFromListSlice builds a HashMap directly from a typed pair slice
// without materializing an intermediate `[]Value` list of `[k, v]` slices.
func HashMapFromListSlice[P any](fb *Fiber, w Value, entries []P, unpack func(P) (Value, Value)) Value {
	s := empty(w).transient()
	for _, p := range entries {
		k, v := unpack(p)
		s.set(fb, k, v, s.w.of(fb, k), false)
	}
	return mapOf(s.finish())
}

// HashMapFromListIntSlice builds a typed int32-keyed HashMap directly from a
// pair slice when `w` is canonical `EqHashInt`, or a dynamic table otherwise.
func HashMapFromListIntSlice[P any, V any](fb *Fiber, w Value, entries []P, unpack func(P) (int32, V)) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessInt {
		sess := newTypedSession[int32, V](nil, 0)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, optimize(k), false)
		}
		root, size, _ := sess.finish()
		return &typedMap[int32, V]{meta: newIntMapMeta[V](), root: root, size: size}
	}
	s := empty(w).transient()
	for _, p := range entries {
		k, v := unpack(p)
		s.set(fb, k, v, s.w.of(fb, k), false)
	}
	return mapOf(s.finish())
}

// HashMapFromListStringSlice builds a typed string-keyed HashMap directly from
// a pair slice when `w` is canonical `EqHashString`, or a dynamic table otherwise.
func HashMapFromListStringSlice[P any, V any](fb *Fiber, w Value, entries []P, unpack func(P) (string, V)) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessString {
		sess := newTypedSession[string, V](nil, 0)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, hashString(k), false)
		}
		root, size, _ := sess.finish()
		return &typedMap[string, V]{meta: newStringMapMeta[V](), root: root, size: size}
	}
	s := empty(w).transient()
	for _, p := range entries {
		k, v := unpack(p)
		s.set(fb, k, v, s.w.of(fb, k), false)
	}
	return mapOf(s.finish())
}

// HashMapFromListComparableSlice builds a typed comparable-keyed HashMap
// directly from a pair slice when `w` matches `EqHashComparable[K]`.
func HashMapFromListComparableSlice[P any, K comparable, V any](fb *Fiber, w Value, entries []P, unpack func(P) (K, V), boxK func(K) Value) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessComparable {
		if kc, ok := wi.codec.(*keyCodec[K]); ok {
			sess := newTypedSession[K, V](nil, 0)
			for _, p := range entries {
				k, v := unpack(p)
				sess.set(k, v, kc.hash(k), false)
			}
			root, size, _ := sess.finish()
			return &typedMap[K, V]{meta: newComparableMapMeta[K, V](kc, wi), root: root, size: size}
		}
	}
	s := empty(w).transient()
	for _, p := range entries {
		k, v := unpack(p)
		bk := boxKeyWith(k, boxK)
		s.set(fb, bk, v, s.w.of(fb, bk), false)
	}
	return mapOf(s.finish())
}

// HashMapSetManySlice inserts a typed pair slice into `m` using a single
// transient session without boxing the slice through `ListFromGo`.
func HashMapSetManySlice[P any](fb *Fiber, entries []P, m Value, unpack func(P) (Value, Value)) Value {
	if len(entries) == 0 {
		return m
	}
	if hm, ok := m.(HashMap); ok {
		s := hm.table.transient()
		for _, p := range entries {
			k, v := unpack(p)
			s.set(fb, k, v, s.w.of(fb, k), false)
		}
		out := s.finish()
		if out == hm.table {
			return m
		}
		return mapOf(out)
	}
	return m.(hashMapAny).mapSetManyIter(fb, len(entries), func(i int) (Value, Value) {
		return unpack(entries[i])
	})
}

// HashMapSetManyIntSlice inserts a typed `(int32, V)` pair slice into `m`
// using a single transient session on the fast path.
func HashMapSetManyIntSlice[P any, V any](fb *Fiber, entries []P, m Value, unpack func(P) (int32, V)) Value {
	if len(entries) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[int32, V]); ok {
		sess := newTypedSession(tm.root, tm.size)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, optimize(k), false)
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: size}
	}
	if tm, ok := m.(*typedMap[int32, Value]); ok {
		if tm.size == 0 {
			return HashMapFromListIntSlice[P, V](fb, tm.meta.w, entries, unpack)
		}
		sess := newTypedSession(tm.root, tm.size)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, optimize(k), false)
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[int32, Value]{meta: tm.meta, root: root, size: size}
	}
	if hm, ok := m.(HashMap); ok {
		if hm.size == 0 && hm.w.kind == witnessInt {
			return HashMapFromListIntSlice(fb, hm.w, entries, unpack)
		}
		s := hm.table.transient()
		for _, p := range entries {
			k, v := unpack(p)
			s.set(fb, k, v, s.w.of(fb, k), false)
		}
		out := s.finish()
		if out == hm.table {
			return m
		}
		return mapOf(out)
	}
	return m.(hashMapAny).mapSetManyIter(fb, len(entries), func(i int) (Value, Value) {
		k, v := unpack(entries[i])
		return k, v
	})
}

// HashMapSetManyStringSlice inserts a typed `(string, V)` pair slice into `m`
// using a single transient session on the fast path.
func HashMapSetManyStringSlice[P any, V any](fb *Fiber, entries []P, m Value, unpack func(P) (string, V)) Value {
	if len(entries) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[string, V]); ok {
		sess := newTypedSession(tm.root, tm.size)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, hashString(k), false)
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: size}
	}
	if tm, ok := m.(*typedMap[string, Value]); ok {
		if tm.size == 0 {
			return HashMapFromListStringSlice[P, V](fb, tm.meta.w, entries, unpack)
		}
		sess := newTypedSession(tm.root, tm.size)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, hashString(k), false)
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[string, Value]{meta: tm.meta, root: root, size: size}
	}
	if hm, ok := m.(HashMap); ok {
		if hm.size == 0 && hm.w.kind == witnessString {
			return HashMapFromListStringSlice(fb, hm.w, entries, unpack)
		}
		s := hm.table.transient()
		for _, p := range entries {
			k, v := unpack(p)
			s.set(fb, k, v, s.w.of(fb, k), false)
		}
		out := s.finish()
		if out == hm.table {
			return m
		}
		return mapOf(out)
	}
	return m.(hashMapAny).mapSetManyIter(fb, len(entries), func(i int) (Value, Value) {
		k, v := unpack(entries[i])
		return k, v
	})
}

// HashMapSetManyComparableSlice inserts a typed `(K, V)` pair slice into `m`
// using a single transient session on the fast path.
func HashMapSetManyComparableSlice[P any, K comparable, V any](fb *Fiber, entries []P, m Value, unpack func(P) (K, V), boxK func(K) Value) Value {
	if len(entries) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[K, V]); ok {
		sess := newTypedSession(tm.root, tm.size)
		for _, p := range entries {
			k, v := unpack(p)
			sess.set(k, v, tm.meta.hash(k), false)
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[K, V]{meta: tm.meta, root: root, size: size}
	}
	if mapSize(m) == 0 {
		if w := mapWitness(m); w.kind == witnessComparable {
			if _, ok := w.codec.(*keyCodec[K]); ok {
				return HashMapFromListComparableSlice(fb, w, entries, unpack, boxK)
			}
		}
	}
	if hm, ok := m.(HashMap); ok {
		s := hm.table.transient()
		for _, p := range entries {
			k, v := unpack(p)
			bk := boxKeyWith(k, boxK)
			s.set(fb, bk, v, s.w.of(fb, bk), false)
		}
		out := s.finish()
		if out == hm.table {
			return m
		}
		return mapOf(out)
	}
	return m.(hashMapAny).mapSetManyIter(fb, len(entries), func(i int) (Value, Value) {
		k, v := unpack(entries[i])
		return boxKeyWith(k, boxK), v
	})
}

// HashMapRemoveManyIntSlice removes a typed `[]int32` key slice in one transient session.
func HashMapRemoveManyIntSlice[V any](fb *Fiber, keys []int32, m Value) Value {
	if len(keys) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[int32, V]); ok {
		sess := newTypedSession(tm.root, tm.size)
		for _, k := range keys {
			sess.deleteKey(k, optimize(k))
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: size}
	}
	return hashMapRemoveManySliceFallback(fb, keys, m, nil)
}

// HashMapRemoveManyStringSlice removes a typed `[]string` key slice in one transient session.
func HashMapRemoveManyStringSlice[V any](fb *Fiber, keys []string, m Value) Value {
	if len(keys) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[string, V]); ok {
		sess := newTypedSession(tm.root, tm.size)
		for _, k := range keys {
			sess.deleteKey(k, hashString(k))
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: size}
	}
	return hashMapRemoveManySliceFallback(fb, keys, m, nil)
}

// HashMapRemoveManyComparableSlice removes a typed `[]K` key slice in one transient session.
func HashMapRemoveManyComparableSlice[K comparable, V any](fb *Fiber, keys []K, m Value, boxK func(K) Value) Value {
	if len(keys) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[K, V]); ok {
		sess := newTypedSession(tm.root, tm.size)
		for _, k := range keys {
			sess.deleteKey(k, tm.meta.hash(k))
		}
		root, size, changed := sess.finish()
		if !changed {
			return m
		}
		return &typedMap[K, V]{meta: tm.meta, root: root, size: size}
	}
	return hashMapRemoveManySliceFallback(fb, keys, m, boxK)
}

// HashMapRemoveManySlice removes a typed `[]K` key slice without boxing through `ListFromGo`.
func HashMapRemoveManySlice[K any](fb *Fiber, keys []K, m Value, boxK func(K) Value) Value {
	if len(keys) == 0 {
		return m
	}
	return hashMapRemoveManySliceFallback(fb, keys, m, boxK)
}

func hashMapRemoveManySliceFallback[K any](fb *Fiber, keys []K, m Value, boxK func(K) Value) Value {
	if hm, ok := m.(HashMap); ok {
		s := hm.table.transient()
		for _, k := range keys {
			var bk Value = k
			if boxK != nil {
				bk = boxK(k)
			}
			s.deleteKey(fb, bk, s.w.of(fb, bk))
		}
		out := s.finish()
		if out == hm.table {
			return m
		}
		return mapOf(out)
	}
	return m.(hashMapAny).mapRemoveManyIter(fb, len(keys), func(i int) Value {
		if boxK != nil {
			return boxK(keys[i])
		}
		return keys[i]
	})
}

// HashMapReduceInt streams `m` in HAMT walk order with an unboxed callback.
func HashMapReduceInt[V any, A any](fb *Fiber, zero A, f func(*Fiber, A, V, int32) A, m Value) A {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		return tnodeReduce(tm.root, fb, zero, f)
	}
	acc := zero
	mapEach(m, func(k, v Value, _ int32) bool {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		acc = f(fb, acc, tv, k.(int32))
		return true
	})
	return acc
}

// HashMapReduceString streams `m` in HAMT walk order with an unboxed callback.
func HashMapReduceString[V any, A any](fb *Fiber, zero A, f func(*Fiber, A, V, string) A, m Value) A {
	if tm, ok := m.(*typedMap[string, V]); ok {
		return tnodeReduce(tm.root, fb, zero, f)
	}
	acc := zero
	mapEach(m, func(k, v Value, _ int32) bool {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		acc = f(fb, acc, tv, k.(string))
		return true
	})
	return acc
}

// HashMapReduceComparable streams `m` in HAMT walk order with an unboxed callback.
func HashMapReduceComparable[K comparable, V any, A any](fb *Fiber, zero A, f func(*Fiber, A, V, K) A, m Value, unboxK func(Value) K) A {
	if tm, ok := m.(*typedMap[K, V]); ok {
		return tnodeReduce(tm.root, fb, zero, f)
	}
	acc := zero
	mapEach(m, func(k, v Value, _ int32) bool {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		var tk K
		if unboxK != nil {
			tk = unboxK(k)
		} else {
			tk = k.(K)
		}
		acc = f(fb, acc, tv, tk)
		return true
	})
	return acc
}
