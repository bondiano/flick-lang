package flickrt

// Typed bulk slice (`from_list`, `insert_many`, `remove_many`) and typed
// streaming `reduce` helpers for HashMap.

// HashMapFromListSlice builds a HashMap directly from a typed pair slice
// without materializing an intermediate `[]Value` list of `[k, v]` slices.
func HashMapFromListSlice[P any](fb *Fiber, w Value, entries []P, unpack func(P) (Value, Value)) Value {
	out := empty(w)
	for _, p := range entries {
		k, v := unpack(p)
		out.putMut(fb, k, v, out.w.of(fb, k), false)
	}
	return mapOf(out)
}

// HashMapFromListIntSlice builds a typed int32-keyed HashMap directly from a
// pair slice when `w` is canonical `EqHashInt`, or a dynamic table otherwise.
func HashMapFromListIntSlice[P any, V any](fb *Fiber, w Value, entries []P, unpack func(P) (int32, V)) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessInt {
		var root *tnode[int32, V]
		var size int32
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withMut(tentry[int32, V]{key: k, value: v, hash: optimize(k)}, 0, false)
			if added {
				size++
			}
		}
		return &typedMap[int32, V]{meta: newIntMapMeta[V](), root: root, size: size}
	}
	out := empty(w)
	for _, p := range entries {
		k, v := unpack(p)
		out.putMut(fb, k, v, out.w.of(fb, k), false)
	}
	return mapOf(out)
}

// HashMapFromListStringSlice builds a typed string-keyed HashMap directly from
// a pair slice when `w` is canonical `EqHashString`, or a dynamic table otherwise.
func HashMapFromListStringSlice[P any, V any](fb *Fiber, w Value, entries []P, unpack func(P) (string, V)) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessString {
		var root *tnode[string, V]
		var size int32
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withMut(tentry[string, V]{key: k, value: v, hash: hashString(k)}, 0, false)
			if added {
				size++
			}
		}
		return &typedMap[string, V]{meta: newStringMapMeta[V](), root: root, size: size}
	}
	out := empty(w)
	for _, p := range entries {
		k, v := unpack(p)
		out.putMut(fb, k, v, out.w.of(fb, k), false)
	}
	return mapOf(out)
}

// HashMapFromListComparableSlice builds a typed comparable-keyed HashMap
// directly from a pair slice when `w` matches `EqHashComparable[K]`.
func HashMapFromListComparableSlice[P any, K comparable, V any](fb *Fiber, w Value, entries []P, unpack func(P) (K, V), boxK func(K) Value) Value {
	if wi, ok := w.(*Witness); ok && wi.kind == witnessComparable {
		if kc, ok := wi.codec.(*keyCodec[K]); ok {
			var root *tnode[K, V]
			var size int32
			for _, p := range entries {
				k, v := unpack(p)
				var added bool
				root, added = root.withMut(tentry[K, V]{key: k, value: v, hash: kc.hash(k)}, 0, false)
				if added {
					size++
				}
			}
			return &typedMap[K, V]{meta: newComparableMapMeta[K, V](kc, wi), root: root, size: size}
		}
	}
	out := empty(w)
	for _, p := range entries {
		k, v := unpack(p)
		bk := boxKeyWith(k, boxK)
		out.putMut(fb, bk, v, out.w.of(fb, bk), false)
	}
	return mapOf(out)
}

// HashMapSetManySlice inserts a typed pair slice into `m` using transient
// copy-on-write without boxing the slice through `ListFromGo`.
func HashMapSetManySlice[P any](fb *Fiber, entries []P, m Value, unpack func(P) (Value, Value)) Value {
	if len(entries) == 0 {
		return m
	}
	if hm, ok := m.(HashMap); ok {
		t := hm.table
		token := new(editToken)
		root, size := t.root, t.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(fb, t.w, entry{k, v, t.w.of(fb, k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == t.root && size == t.size {
			return m
		}
		return mapOf(&table{t.w, root, size})
	}
	cur := m
	for _, p := range entries {
		k, v := unpack(p)
		cur = cur.(hashMapAny).mapInsert(fb, k, v)
	}
	return cur
}

// HashMapSetManyIntSlice inserts a typed `(int32, V)` pair slice into `m`
// using the transient `editToken` HAMT pass on the fast path.
func HashMapSetManyIntSlice[P any, V any](fb *Fiber, entries []P, m Value, unpack func(P) (int32, V)) Value {
	if len(entries) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[int32, V]); ok {
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(tentry[int32, V]{key: k, value: v, hash: optimize(k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == tm.root && size == tm.size {
			return m
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: size}
	}
	if tm, ok := m.(*typedMap[int32, Value]); ok {
		if tm.size == 0 {
			return HashMapFromListIntSlice[P, V](fb, tm.meta.w, entries, unpack)
		}
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(tentry[int32, Value]{key: k, value: v, hash: optimize(k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == tm.root && size == tm.size {
			return m
		}
		return &typedMap[int32, Value]{meta: tm.meta, root: root, size: size}
	}
	if hm, ok := m.(HashMap); ok {
		if hm.size == 0 && hm.w.kind == witnessInt {
			return HashMapFromListIntSlice(fb, hm.w, entries, unpack)
		}
		t := hm.table
		token := new(editToken)
		root, size := t.root, t.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(fb, t.w, entry{k, v, t.w.of(fb, k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == t.root && size == t.size {
			return m
		}
		return mapOf(&table{t.w, root, size})
	}
	cur := m
	for _, p := range entries {
		k, v := unpack(p)
		cur = HashMapInsert(fb, k, v, cur)
	}
	return cur
}

// HashMapSetManyStringSlice inserts a typed `(string, V)` pair slice into `m`
// using the transient `editToken` HAMT pass on the fast path.
func HashMapSetManyStringSlice[P any, V any](fb *Fiber, entries []P, m Value, unpack func(P) (string, V)) Value {
	if len(entries) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[string, V]); ok {
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(tentry[string, V]{key: k, value: v, hash: hashString(k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == tm.root && size == tm.size {
			return m
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: size}
	}
	if tm, ok := m.(*typedMap[string, Value]); ok {
		if tm.size == 0 {
			return HashMapFromListStringSlice[P, V](fb, tm.meta.w, entries, unpack)
		}
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(tentry[string, Value]{key: k, value: v, hash: hashString(k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == tm.root && size == tm.size {
			return m
		}
		return &typedMap[string, Value]{meta: tm.meta, root: root, size: size}
	}
	if hm, ok := m.(HashMap); ok {
		if hm.size == 0 && hm.w.kind == witnessString {
			return HashMapFromListStringSlice(fb, hm.w, entries, unpack)
		}
		t := hm.table
		token := new(editToken)
		root, size := t.root, t.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(fb, t.w, entry{k, v, t.w.of(fb, k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == t.root && size == t.size {
			return m
		}
		return mapOf(&table{t.w, root, size})
	}
	cur := m
	for _, p := range entries {
		k, v := unpack(p)
		cur = HashMapInsert(fb, k, v, cur)
	}
	return cur
}

// HashMapSetManyComparableSlice inserts a typed `(K, V)` pair slice into `m`
// using the transient `editToken` HAMT pass on the fast path.
func HashMapSetManyComparableSlice[P any, K comparable, V any](fb *Fiber, entries []P, m Value, unpack func(P) (K, V), boxK func(K) Value) Value {
	if len(entries) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[K, V]); ok {
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, p := range entries {
			k, v := unpack(p)
			var added bool
			root, added = root.withTransient(tentry[K, V]{key: k, value: v, hash: tm.meta.hash(k)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == tm.root && size == tm.size {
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
		t := hm.table
		token := new(editToken)
		root, size := t.root, t.size
		for _, p := range entries {
			k, v := unpack(p)
			bk := boxKeyWith(k, boxK)
			var added bool
			root, added = root.withTransient(fb, t.w, entry{bk, v, t.w.of(fb, bk)}, 0, false, token)
			if added {
				size++
			}
		}
		if root == t.root && size == t.size {
			return m
		}
		return mapOf(&table{t.w, root, size})
	}
	cur := m
	for _, p := range entries {
		k, v := unpack(p)
		cur = HashMapInsert(fb, boxKeyWith(k, boxK), v, cur)
	}
	return cur
}

// HashMapRemoveManyIntSlice removes a typed `[]int32` key slice using `withoutTransient`.
func HashMapRemoveManyIntSlice[V any](fb *Fiber, keys []int32, m Value) Value {
	if len(keys) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[int32, V]); ok {
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, k := range keys {
			var removed bool
			root, removed = root.withoutTransient(k, optimize(k), 0, token)
			if removed {
				size--
			}
		}
		if root == tm.root && size == tm.size {
			return m
		}
		return &typedMap[int32, V]{meta: tm.meta, root: root, size: size}
	}
	return hashMapRemoveManySliceFallback(fb, keys, m, nil)
}

// HashMapRemoveManyStringSlice removes a typed `[]string` key slice using `withoutTransient`.
func HashMapRemoveManyStringSlice[V any](fb *Fiber, keys []string, m Value) Value {
	if len(keys) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[string, V]); ok {
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, k := range keys {
			var removed bool
			root, removed = root.withoutTransient(k, hashString(k), 0, token)
			if removed {
				size--
			}
		}
		if root == tm.root && size == tm.size {
			return m
		}
		return &typedMap[string, V]{meta: tm.meta, root: root, size: size}
	}
	return hashMapRemoveManySliceFallback(fb, keys, m, nil)
}

// HashMapRemoveManyComparableSlice removes a typed `[]K` key slice using `withoutTransient`.
func HashMapRemoveManyComparableSlice[K comparable, V any](fb *Fiber, keys []K, m Value, boxK func(K) Value) Value {
	if len(keys) == 0 {
		return m
	}
	if tm, ok := m.(*typedMap[K, V]); ok {
		token := new(editToken)
		root, size := tm.root, tm.size
		for _, k := range keys {
			var removed bool
			root, removed = root.withoutTransient(k, tm.meta.hash(k), 0, token)
			if removed {
				size--
			}
		}
		if root == tm.root && size == tm.size {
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
		t := hm.table
		token := new(editToken)
		root, size := t.root, t.size
		for _, k := range keys {
			var bk Value = k
			if boxK != nil {
				bk = boxK(k)
			}
			var removed bool
			root, removed = root.withoutTransient(fb, t.w, bk, t.w.of(fb, bk), 0, token)
			if removed {
				size--
			}
		}
		if root == t.root && size == t.size {
			return m
		}
		return mapOf(&table{t.w, root, size})
	}
	cur := m
	for _, k := range keys {
		var bk Value = k
		if boxK != nil {
			bk = boxK(k)
		}
		cur = HashMapRemove(fb, bk, cur)
	}
	return cur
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
