package flickrt

// The functions of `HashMap`: `set` and `union` take the new key and
// value, and callbacks get the value first, then the key.

func HashMapWith(w Value) Value             { return mapOf(empty(w)) }
func HashMapEmpty(fb *Fiber, d Value) Value { return HashMapWith(EqHashCanonical(fb, d)) }

func HashMapEmptyDirect(eqFn func(*Fiber, Value, Value) bool, hashFn func(*Fiber, Value) int32) Value {
	return HashMapWith(EqHashDirect(eqFn, hashFn))
}

func HashMapInsert(fb *Fiber, k, v, m Value) Value {
	if hm, ok := m.(HashMap); ok {
		return mapOf(hm.set(fb, k, v, hm.w.of(fb, k), false))
	}
	return m.(hashMapAny).mapInsert(fb, k, v)
}

func HashMapRemove(fb *Fiber, k, m Value) Value {
	if hm, ok := m.(HashMap); ok {
		return mapOf(hm.deleteKey(fb, k))
	}
	return m.(hashMapAny).mapRemove(fb, k)
}

func HashMapGet(fb *Fiber, k, m Value) Value {
	if v, ok := hashMapLookup(fb, k, m); ok {
		return Some(v)
	}
	return None
}

func HashMapSize(m Value) int32   { return mapSize(m) }
func HashMapIsEmpty(m Value) bool { return mapSize(m) == 0 }

func HashMapToList(m Value) Value {
	out := make([]Value, 0, mapSize(m))
	mapEach(m, func(k, v Value, _ int32) bool {
		out = append(out, []Value{k, v})
		return true
	})
	return out
}

// HashMapToSeq returns a lazy, restartable sequence of `[key, value]` pairs in HAMT walk order.
func HashMapToSeq(m Value) Value {
	return seq(func(_ *Fiber, yield func(Value) bool) {
		mapEach(m, func(k, v Value, _ int32) bool {
			return yield([]Value{k, v})
		})
	})
}

func fromEntries(fb *Fiber, t *table, entries Value) *table {
	items := List(entries)
	if len(items) == 0 {
		return t
	}
	token := new(editToken)
	root, size := t.root, t.size
	for _, kv := range items {
		pair := kv.([]Value)
		var added bool
		root, added = root.withTransient(fb, t.w, entry{pair[0], pair[1], t.w.of(fb, pair[0])}, 0, false, token)
		if added {
			size++
		}
	}
	if root == t.root && size == t.size {
		return t
	}
	return &table{t.w, root, size}
}

// HashMapUnion is `a` with the entries of `b`, which win.
func HashMapUnion(fb *Fiber, a, b Value) Value {
	hm, ok := a.(HashMap)
	if !ok {
		return a.(hashMapAny).mapUnion(fb, b)
	}
	t := hm.table
	token := new(editToken)
	root, size := t.root, t.size
	mapEach(b, func(k, v Value, _ int32) bool {
		var added bool
		root, added = root.withTransient(fb, t.w, entry{k, v, t.w.of(fb, k)}, 0, false, token)
		if added {
			size++
		}
		return true
	})
	if root == t.root && size == t.size {
		return a
	}
	return mapOf(&table{t.w, root, size})
}

func HashMapRehash(fb *Fiber, w, m Value) Value {
	out := empty(w)
	mapEach(m, func(k, v Value, _ int32) bool {
		out.putMut(fb, k, v, out.w.of(fb, k), false)
		return true
	})
	return mapOf(out)
}

func HashMapFromList(fb *Fiber, w, entries Value) Value {
	out := empty(w)
	for _, kv := range List(entries) {
		pair := kv.([]Value)
		out.putMut(fb, pair[0], pair[1], out.w.of(fb, pair[0]), false)
	}
	return mapOf(out)
}

// HashMapFromSeq consumes a finite sequence of `[key, value]` pairs once in order without a temporary list.
func HashMapFromSeq(fb *Fiber, w, entries Value) Value {
	out := empty(w)
	for kv := range Iter(fb, entries) {
		pair := kv.([]Value)
		out.putMut(fb, pair[0], pair[1], out.w.of(fb, pair[0]), false)
	}
	return mapOf(out)
}

func HashMapHas(fb *Fiber, k, m Value) Value {
	_, ok := hashMapLookup(fb, k, m)
	return ok
}

// HashMapGetHash and HashMapHasHash look `k` up by the hash given.
func HashMapGetHash(fb *Fiber, k, h, m Value) Value {
	if v, ok := hashMapLookupHash(fb, k, h.(int32), m); ok {
		return Some(v)
	}
	return None
}

func HashMapHasHash(fb *Fiber, k, h, m Value) Value {
	_, ok := hashMapLookupHash(fb, k, h.(int32), m)
	return ok
}

func HashMapHasBy(fb *Fiber, f, m Value) Value { return HashMapSome(fb, f, m) }

func HashMapKeys(m Value) Value {
	out := make([]Value, 0, mapSize(m))
	mapEach(m, func(k, _ Value, _ int32) bool {
		out = append(out, k)
		return true
	})
	return out
}

func HashMapValues(m Value) Value {
	out := make([]Value, 0, mapSize(m))
	mapEach(m, func(_, v Value, _ int32) bool {
		out = append(out, v)
		return true
	})
	return out
}

func modifyAt(fb *Fiber, t *table, k Value, h int32, f Value) *table {
	before := None
	if v, ok := t.get(fb, k, h); ok {
		before = Some(v)
	}
	after := Apply(fb, f, before)
	switch {
	case IsSome(after):
		return t.set(fb, k, UnwrapSome(after), h, false)
	case !IsNone(before):
		root, removed := t.root.without(fb, t.w, k, h, 0)
		if !removed {
			return t
		}
		return &table{t.w, root, t.size - 1}
	}
	return t
}

// HashMapModifyAt sets or removes `k` by what `f` makes of its value.
func HashMapModifyAt(fb *Fiber, k, f, m Value) Value {
	if hm, ok := m.(HashMap); ok {
		return mapOf(modifyAt(fb, hm.table, k, hm.w.of(fb, k), f))
	}
	tm := m.(hashMapAny)
	before := None
	v, had := tm.mapGet(fb, k)
	if had {
		before = Some(v)
	}
	after := Apply(fb, f, before)
	switch {
	case IsSome(after):
		return tm.mapInsert(fb, k, UnwrapSome(after))
	case had:
		return tm.mapRemove(fb, k)
	}
	return m
}

func HashMapModifyHash(fb *Fiber, k, h, f, m Value) Value {
	return mapOf(modifyAt(fb, hmap(m), k, h.(int32), f))
}

func HashMapModify(fb *Fiber, k, f, m Value) Value {
	if hm, ok := m.(HashMap); ok {
		h := hm.w.of(fb, k)
		if v, ok := hm.get(fb, k, h); ok {
			return mapOf(hm.set(fb, k, Apply(fb, f, v), h, false))
		}
		return m
	}
	tm := m.(hashMapAny)
	if v, ok := tm.mapGet(fb, k); ok {
		return tm.mapInsert(fb, k, Apply(fb, f, v))
	}
	return m
}

func HashMapRemoveMany(fb *Fiber, ks, m Value) Value {
	keys := List(ks)
	if len(keys) == 0 {
		return m
	}
	hm, ok := m.(HashMap)
	if !ok {
		return m.(hashMapAny).mapRemoveMany(fb, keys)
	}
	t := hm.table
	token := new(editToken)
	root, size := t.root, t.size
	for _, k := range keys {
		var removed bool
		root, removed = root.withoutTransient(fb, t.w, k, t.w.of(fb, k), 0, token)
		if removed {
			size--
		}
	}
	if root == t.root && size == t.size {
		return m
	}
	return mapOf(&table{t.w, root, size})
}

func HashMapSetMany(fb *Fiber, entries, m Value) Value {
	if hm, ok := m.(HashMap); ok {
		return mapOf(fromEntries(fb, hm.table, entries))
	}
	items := List(entries)
	if len(items) == 0 {
		return m
	}
	return m.(hashMapAny).mapSetMany(fb, items)
}

// mappedValues builds a new dynamic table by transforming each entry of `m` in walk order.
func mappedValues(m Value, f func(k, v Value) (Value, bool)) *table {
	out := empty(mapWitness(m))
	mapEach(m, func(k, v Value, h int32) bool {
		if nv, ok := f(k, v); ok {
			out.root, _ = out.root.withMut(nil, nil, entry{k, nv, h}, 0, false)
			out.size++
		}
		return true
	})
	return out
}

func HashMapMap(fb *Fiber, f, m Value) Value {
	return mapOf(mappedValues(m, func(k, v Value) (Value, bool) { return Apply2(fb, f, v, k), true }))
}

// HashMapFlatMap is the union of what `f` makes of each entry, in order.
func HashMapFlatMap(fb *Fiber, f, m Value) Value {
	out := empty(mapWitness(m))
	mapEach(m, func(k, v Value, _ int32) bool {
		inner := Apply2(fb, f, v, k)
		mapEach(inner, func(ik, iv Value, _ int32) bool {
			out.putMut(fb, ik, iv, out.w.of(fb, ik), false)
			return true
		})
		return true
	})
	return mapOf(out)
}

func HashMapReduce(fb *Fiber, zero, f, m Value) Value {
	acc := zero
	mapEach(m, func(k, v Value, _ int32) bool {
		acc = Apply3(fb, f, acc, v, k)
		return true
	})
	return acc
}

func HashMapFilter(fb *Fiber, f, m Value) Value {
	if hm, ok := m.(HashMap); ok {
		return mapOf(hm.kept(func(e entry) (entry, bool) {
			return e, Bool(Apply2(fb, f, e.value, e.key))
		}))
	}
	return m.(hashMapAny).mapFilter(fb, f)
}

func HashMapCompact(m Value) Value {
	return mapOf(mappedValues(m, func(_, v Value) (Value, bool) {
		if IsSome(v) {
			return UnwrapSome(v), true
		}
		return nil, false
	}))
}

func HashMapFilterMap(fb *Fiber, f, m Value) Value {
	return mapOf(mappedValues(m, func(k, v Value) (Value, bool) {
		r := Apply2(fb, f, v, k).(*Data)
		if r.Tag == "Success" {
			return r.Fields()[0], true
		}
		return nil, false
	}))
}

func HashMapFindFirst(fb *Fiber, f, m Value) Value {
	var found Value = None
	mapEach(m, func(k, v Value, _ int32) bool {
		if Bool(Apply2(fb, f, v, k)) {
			found = Some([]Value{k, v})
			return false
		}
		return true
	})
	return found
}

func HashMapSome(fb *Fiber, f, m Value) Value {
	found := false
	mapEach(m, func(k, v Value, _ int32) bool {
		if Bool(Apply2(fb, f, v, k)) {
			found = true
			return false
		}
		return true
	})
	return found
}

func HashMapEvery(fb *Fiber, f, m Value) Value {
	all := true
	mapEach(m, func(k, v Value, _ int32) bool {
		if !Bool(Apply2(fb, f, v, k)) {
			all = false
			return false
		}
		return true
	})
	return all
}
