package flickrt

// Exported dynamic and typed operations for Go-native `Trie` (`packages/std/src/Trie.fl`).

func (t *typedTrie[V]) trieSize() int32 { return t.count }

func (t *typedTrie[V]) trieGet(key string) (Value, bool) {
	v, ok := t.find(key)
	if !ok {
		return nil, false
	}
	return v, true
}

func (t *typedTrie[V]) trieInsert(key string, val Value) Value {
	tv, ok := unboxValAny[V](val)
	if !ok {
		return t.trieToDynamic().with(key, val)
	}
	return t.with(key, tv)
}

func (t *typedTrie[V]) trieRemove(key string) Value { return t.without(key) }

func (t *typedTrie[V]) trieModify(fb *Fiber, key string, f Value) Value {
	v, ok := t.find(key)
	if !ok {
		return t
	}
	nv := Apply(fb, f, v)
	tv, okV := unboxValAny[V](nv)
	if !okV {
		return t.trieToDynamic().with(key, nv)
	}
	return t.with(key, tv)
}

func (t *typedTrie[V]) trieLongestPrefix(key string) (string, Value, bool) {
	k, v, ok := t.longestPrefix(key)
	if !ok {
		return "", nil, false
	}
	return k, v, true
}

func (t *typedTrie[V]) trieKeys() []string {
	out := make([]string, 0, t.count)
	if t.hasBlank {
		out = append(out, "")
	}
	t.root.collectKeys(&out)
	return out
}

func (t *typedTrie[V]) trieKeysWithPrefix(prefix string) []string {
	if len(prefix) == 0 {
		return t.trieKeys()
	}
	n := t.under(prefix)
	if n == nil {
		return []string{}
	}
	var out []string
	if n.hasEntry {
		out = append(out, n.key)
	}
	n.mid.collectKeys(&out)
	if out == nil {
		return []string{}
	}
	return out
}

func (t *typedTrie[V]) trieValues() []Value {
	out := make([]Value, 0, t.count)
	if t.hasBlank {
		out = append(out, t.blank)
	}
	t.root.collectValues(&out)
	return out
}

func (t *typedTrie[V]) trieValuesWithPrefix(prefix string) []Value {
	if len(prefix) == 0 {
		return t.trieValues()
	}
	n := t.under(prefix)
	if n == nil {
		return []Value{}
	}
	var out []Value
	if n.hasEntry {
		out = append(out, n.val)
	}
	n.mid.collectValues(&out)
	if out == nil {
		return []Value{}
	}
	return out
}

func (t *typedTrie[V]) trieEntries() []Value {
	out := make([]Value, 0, t.count)
	if t.hasBlank {
		out = append(out, []Value{"", t.blank})
	}
	t.root.collectEntries(&out)
	return out
}

func (t *typedTrie[V]) trieEntriesWithPrefix(prefix string) []Value {
	if len(prefix) == 0 {
		return t.trieEntries()
	}
	n := t.under(prefix)
	if n == nil {
		return []Value{}
	}
	var out []Value
	if n.hasEntry {
		out = append(out, []Value{n.key, n.val})
	}
	n.mid.collectEntries(&out)
	if out == nil {
		return []Value{}
	}
	return out
}

func (t *typedTrie[V]) trieEach(f func(k string, v Value) bool) bool {
	if t.hasBlank && !f("", t.blank) {
		return false
	}
	return t.root.each(func(k string, v V) bool { return f(k, v) })
}

func (t *typedTrie[V]) trieReduce(fb *Fiber, init, f Value) Value {
	acc := init
	if t.hasBlank {
		acc = Apply3(fb, f, acc, t.blank, "")
	}
	t.root.each(func(k string, v V) bool {
		acc = Apply3(fb, f, acc, v, k)
		return true
	})
	return acc
}

func tstMapNode[V any, B any](s *tstSession[B], n *tstNode[V], fb *Fiber, f func(*Fiber, V, string) B) *tstNode[B] {
	if n == nil {
		return nil
	}
	left := tstMapNode(s, n.left, fb, f)
	out := s.alloc(n.code)
	out.left = left
	if n.hasEntry {
		out.hasEntry = true
		out.key = n.key
		out.val = f(fb, n.val, n.key)
	}
	out.mid = tstMapNode(s, n.mid, fb, f)
	out.right = tstMapNode(s, n.right, fb, f)
	return out
}

func (t *typedTrie[V]) trieMap(fb *Fiber, f Value) Value {
	sess := newTstSession[Value](nil)
	sess.changed = true
	if t.hasBlank {
		sess.hasBlank = true
		sess.blank = Apply2(fb, f, t.blank, "")
	}
	sess.root = tstMapNode(&sess, t.root, fb, func(fb *Fiber, v V, k string) Value {
		return Apply2(fb, f, v, k)
	})
	sess.count = t.count
	return sess.finish()
}

func tstFilterNode[V any](s *tstSession[V], n *tstNode[V], fb *Fiber, f func(*Fiber, V, string) bool) (*tstNode[V], int32) {
	if n == nil {
		return nil, 0
	}
	left, lc := tstFilterNode(s, n.left, fb, f)
	keep := n.hasEntry && f(fb, n.val, n.key)
	mid, mc := tstFilterNode(s, n.mid, fb, f)
	right, rc := tstFilterNode(s, n.right, fb, f)
	if !keep && left == nil && mid == nil && right == nil {
		return nil, 0
	}
	out := s.alloc(n.code)
	out.left = left
	out.mid = mid
	out.right = right
	var sc int32
	if keep {
		out.hasEntry = true
		out.key = n.key
		out.val = n.val
		sc = 1
	}
	return out, lc + sc + mc + rc
}

func (t *typedTrie[V]) trieFilter(fb *Fiber, f Value) Value {
	sess := newTstSession[V](nil)
	sess.changed = true
	var bc int32
	if t.hasBlank && Bool(Apply2(fb, f, t.blank, "")) {
		sess.hasBlank = true
		sess.blank = t.blank
		bc = 1
	}
	var rc int32
	sess.root, rc = tstFilterNode(&sess, t.root, fb, func(fb *Fiber, v V, k string) bool {
		return Bool(Apply2(fb, f, v, k))
	})
	sess.count = bc + rc
	return sess.finish()
}

func (t *typedTrie[V]) trieFilterMap(fb *Fiber, f Value) Value {
	sess := newTstSession[Value](nil)
	t.trieEach(func(k string, v Value) bool {
		r := Apply2(fb, f, v, k).(*Data)
		if r.Tag == "Success" {
			sess.set(k, r.Fields()[0])
		}
		return true
	})
	return sess.finish()
}

func (t *typedTrie[V]) trieCompact() Value {
	sess := newTstSession[Value](nil)
	t.trieEach(func(k string, v Value) bool {
		if IsSome(v) {
			sess.set(k, UnwrapSome(v))
		}
		return true
	})
	return sess.finish()
}

func (t *typedTrie[V]) trieToDynamic() *typedTrie[Value] {
	if dt, ok := any(t).(*typedTrie[Value]); ok {
		return dt
	}
	sess := newTstSession[Value](nil)
	if t.hasBlank {
		sess.hasBlank = true
		sess.blank = t.blank
	}
	sess.changed = true
	sess.root = tstMapNode(&sess, t.root, nil, func(_ *Fiber, v V, _ string) Value { return v })
	sess.count = t.count
	return sess.finish()
}

// Exported functions wired in `packages/std/src/go/runtime.txt` and Go codegen.

var TrieEmpty Value = emptyTrie

func TrieEmptyTyped[V any]() Value     { return &typedTrie[V]{} }
func TrieSize(t Value) int32           { return t.(trieAny).trieSize() }
func TrieIsEmpty(t Value) bool         { return t.(trieAny).trieSize() == 0 }
func TrieHas(key string, t Value) bool { _, ok := t.(trieAny).trieGet(key); return ok }

func TrieGet(key string, t Value) Value {
	if v, ok := t.(trieAny).trieGet(key); ok {
		return Some(v)
	}
	return None
}

func TrieGetTyped[V any](key string, t Value) Opt[V] {
	if tt, ok := t.(*typedTrie[V]); ok {
		if v, found := tt.find(key); found {
			return Opt[V]{Val: v, Ok: true}
		}
		return Opt[V]{}
	}
	return optFromLookup[V](t.(trieAny).trieGet(key))
}

func TrieGetUnbox[V any](key string, t Value, unbox func(Value) V) Opt[V] {
	v, ok := t.(trieAny).trieGet(key)
	return optUnboxFromLookup(v, ok, unbox)
}

func TrieGetBool(key string, t Value) OptBool {
	if tt, ok := t.(*typedTrie[bool]); ok {
		if v, found := tt.find(key); found {
			return SomeBool(v)
		}
		return OptBoolNone
	}
	if v, ok := t.(trieAny).trieGet(key); ok {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func TrieGetRef(key string, t Value) OptRef {
	if v, ok := t.(trieAny).trieGet(key); ok {
		return SomeRef(v)
	}
	return NoneRef
}

func TrieInsert(key string, val, t Value) Value { return t.(trieAny).trieInsert(key, val) }

func TrieInsertTyped[V any](key string, val V, t Value) Value {
	if tt, ok := t.(*typedTrie[V]); ok {
		return tt.with(key, val)
	}
	if tr, ok := t.(trieAny); ok && tr.trieSize() == 0 {
		return (&typedTrie[V]{}).with(key, val)
	}
	return t.(trieAny).trieInsert(key, val)
}

func TrieInsertMany(pairs, t Value) Value {
	items := List(pairs)
	if len(items) == 0 {
		return t
	}
	sess := TrieBeginDyn(t)
	for _, item := range items {
		p := item.([]Value)
		sess.Set(AsString(p[0]), p[1])
	}
	return sess.Finish()
}

func TrieInsertManySlice[P any, V any](pairs []P, t Value, unpack func(P) (string, V)) Value {
	if len(pairs) == 0 {
		return t
	}
	sess := TrieBegin[V](t)
	for _, p := range pairs {
		k, v := unpack(p)
		sess.Set(k, v)
	}
	return sess.Finish()
}

func TrieFromList(pairs Value) Value { return TrieInsertMany(pairs, emptyTrie) }

func TrieFromListSlice[P any, V any](pairs []P, unpack func(P) (string, V)) Value {
	sess := newTstSession[V](nil)
	for _, p := range pairs {
		k, v := unpack(p)
		sess.set(k, v)
	}
	return sess.finish()
}

func TrieRemove(key string, t Value) Value { return t.(trieAny).trieRemove(key) }

func TrieRemoveTyped[V any](key string, t Value) Value {
	if tt, ok := t.(*typedTrie[V]); ok {
		return tt.without(key)
	}
	return t.(trieAny).trieRemove(key)
}

func TrieRemoveMany(keys, t Value) Value {
	items := List(keys)
	if len(items) == 0 {
		return t
	}
	sess := TrieBeginDyn(t)
	for _, item := range items {
		sess.Remove(AsString(item))
	}
	return sess.Finish()
}

func TrieRemoveManySlice[V any](keys []string, t Value) Value {
	if len(keys) == 0 {
		return t
	}
	sess := TrieBegin[V](t)
	for _, k := range keys {
		sess.Remove(k)
	}
	return sess.Finish()
}

func TrieModify(fb *Fiber, key string, f, t Value) Value {
	return t.(trieAny).trieModify(fb, key, f)
}

func TrieModifyTyped[V any](fb *Fiber, key string, f func(*Fiber, V) V, t Value) Value {
	if tt, ok := t.(*typedTrie[V]); ok {
		v, found := tt.find(key)
		if !found {
			return t
		}
		return tt.with(key, f(fb, v))
	}
	v, found := t.(trieAny).trieGet(key)
	if !found {
		return t
	}
	var tv V
	if v != nil {
		tv = v.(V)
	}
	return t.(trieAny).trieInsert(key, f(fb, tv))
}

func TrieKeysSlice(t Value) []string { return t.(trieAny).trieKeys() }

func TrieKeys(t Value) Value {
	ks := t.(trieAny).trieKeys()
	out := make([]Value, len(ks))
	for i, k := range ks {
		out[i] = k
	}
	return out
}

func TrieValues(t Value) Value  { return t.(trieAny).trieValues() }
func TrieEntries(t Value) Value { return t.(trieAny).trieEntries() }

func TrieKeysWithPrefixSlice(prefix string, t Value) []string {
	return t.(trieAny).trieKeysWithPrefix(prefix)
}

func TrieKeysWithPrefix(prefix string, t Value) Value {
	ks := t.(trieAny).trieKeysWithPrefix(prefix)
	out := make([]Value, len(ks))
	for i, k := range ks {
		out[i] = k
	}
	return out
}

func TrieValuesWithPrefix(prefix string, t Value) Value {
	return t.(trieAny).trieValuesWithPrefix(prefix)
}

func TrieEntriesWithPrefix(prefix string, t Value) Value {
	return t.(trieAny).trieEntriesWithPrefix(prefix)
}

func TrieLongestPrefixOf(key string, t Value) Value {
	k, v, ok := t.(trieAny).trieLongestPrefix(key)
	if !ok {
		return None
	}
	return Some([]Value{k, v})
}

func TrieLongestPrefixOfTyped[P any, V any](key string, t Value, pack func(string, V) P, unbox func(Value) V) Opt[P] {
	if tt, ok := t.(*typedTrie[V]); ok {
		if k, v, found := tt.longestPrefix(key); found {
			return Opt[P]{Val: pack(k, v), Ok: true}
		}
		return Opt[P]{}
	}
	k, v, found := t.(trieAny).trieLongestPrefix(key)
	if !found {
		return Opt[P]{}
	}
	if unbox != nil {
		return Opt[P]{Val: pack(k, unbox(v)), Ok: true}
	}
	var tv V
	if v != nil {
		tv = v.(V)
	}
	return Opt[P]{Val: pack(k, tv), Ok: true}
}

func TrieReduce(fb *Fiber, init, f, t Value) Value { return t.(trieAny).trieReduce(fb, init, f) }

func TrieReduceTyped[V any, A any](fb *Fiber, init A, f func(*Fiber, A, V, string) A, t Value, unbox func(Value) V) A {
	acc := init
	if tt, ok := t.(*typedTrie[V]); ok {
		if tt.hasBlank {
			acc = f(fb, acc, tt.blank, "")
		}
		tt.root.each(func(k string, v V) bool {
			acc = f(fb, acc, v, k)
			return true
		})
		return acc
	}
	t.(trieAny).trieEach(func(k string, v Value) bool {
		var tv V
		if unbox != nil {
			tv = unbox(v)
		} else if v != nil {
			tv = v.(V)
		}
		acc = f(fb, acc, tv, k)
		return true
	})
	return acc
}

func TrieMap(fb *Fiber, f, t Value) Value { return t.(trieAny).trieMap(fb, f) }

func TrieMapValues(fb *Fiber, f, t Value) Value {
	return t.(trieAny).trieMap(fb, Curry2(func(fb *Fiber, v, _ Value) Value {
		return Apply(fb, f, v)
	}))
}

func TrieMapTyped[V any, B any](fb *Fiber, f func(*Fiber, V, string) B, t Value, unbox func(Value) V) Value {
	if tt, ok := t.(*typedTrie[V]); ok {
		sess := newTstSession[B](nil)
		sess.changed = true
		if tt.hasBlank {
			sess.hasBlank = true
			sess.blank = f(fb, tt.blank, "")
		}
		sess.root = tstMapNode(&sess, tt.root, fb, f)
		sess.count = tt.count
		return sess.finish()
	}
	sess := newTstSession[B](nil)
	t.(trieAny).trieEach(func(k string, v Value) bool {
		var tv V
		if unbox != nil {
			tv = unbox(v)
		} else if v != nil {
			tv = v.(V)
		}
		sess.set(k, f(fb, tv, k))
		return true
	})
	return sess.finish()
}

func TrieFilter(fb *Fiber, f, t Value) Value { return t.(trieAny).trieFilter(fb, f) }

func TrieFilterTyped[V any](fb *Fiber, f func(*Fiber, V, string) bool, t Value, unbox func(Value) V) Value {
	if tt, ok := t.(*typedTrie[V]); ok {
		sess := newTstSession[V](nil)
		sess.changed = true
		var bc int32
		if tt.hasBlank && f(fb, tt.blank, "") {
			sess.hasBlank = true
			sess.blank = tt.blank
			bc = 1
		}
		var rc int32
		sess.root, rc = tstFilterNode(&sess, tt.root, fb, f)
		sess.count = bc + rc
		return sess.finish()
	}
	sess := newTstSession[Value](nil)
	t.(trieAny).trieEach(func(k string, v Value) bool {
		var tv V
		if unbox != nil {
			tv = unbox(v)
		} else if v != nil {
			tv = v.(V)
		}
		if f(fb, tv, k) {
			sess.set(k, v)
		}
		return true
	})
	return sess.finish()
}

func TrieFilterMap(fb *Fiber, f, t Value) Value { return t.(trieAny).trieFilterMap(fb, f) }
func TrieCompact(t Value) Value                 { return t.(trieAny).trieCompact() }

func TrieForEach(fb *Fiber, f, t Value) Value {
	t.(trieAny).trieEach(func(k string, v Value) bool {
		Apply2(fb, f, v, k)
		return true
	})
	return Unit
}

func TrieToSeq(t Value) Value {
	return seq(func(_ *Fiber, yield func(Value) bool) {
		t.(trieAny).trieEach(func(k string, v Value) bool {
			return yield([]Value{k, v})
		})
	})
}
