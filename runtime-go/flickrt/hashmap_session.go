package flickrt

// Exported compiler-driven transient sessions for HashMap and HashSet (#1055).
//
// Each session value lives on the Go stack, carries an editToken scoped to its
// update chain, and transparently falls back to a dynamic tableSession when
// started from a custom-witness HashMap/HashSet. Finish and Abort close the
// token in O(1); Abort is idempotent and safe in defer so mid-chain failures
// leave every pre-existing persistent map/set untouched.

type hashSessMode uint8

const (
	hashSessTyped hashSessMode = iota
	hashSessDyn
)

// HashMapIntSession drives a transient session over an int32-keyed HashMap.
type HashMapIntSession[V any] struct {
	mode    hashSessMode
	ts      typedSession[int32, V]
	meta    *typedMapMeta[int32, V]
	orig    Value
	ds      tableSession
	dynOrig *table
}

// HashMapBeginInt opens a transient session starting from persistent map `m`.
func HashMapBeginInt[V any](_ *Fiber, m Value) HashMapIntSession[V] {
	if tm, ok := m.(*typedMap[int32, V]); ok {
		return HashMapIntSession[V]{
			mode: hashSessTyped,
			ts:   newTypedSession(tm.root, tm.size),
			meta: tm.meta,
			orig: m,
		}
	}
	if mapSize(m) == 0 && mapWitness(m).kind == witnessInt {
		return HashMapIntSession[V]{
			mode: hashSessTyped,
			ts:   newTypedSession[int32, V](nil, 0),
			meta: newIntMapMeta[V](),
			orig: m,
		}
	}
	t := hmap(m)
	return HashMapIntSession[V]{
		mode:    hashSessDyn,
		ds:      t.transient(),
		dynOrig: t,
		orig:    m,
	}
}

func (s *HashMapIntSession[V]) Set(fb *Fiber, k int32, v V) {
	if s.mode == hashSessTyped {
		s.ts.set(k, v, optimize(k), false)
		return
	}
	s.ds.set(fb, k, v, s.ds.w.of(fb, k), false)
}

func (s *HashMapIntSession[V]) Remove(fb *Fiber, k int32) {
	if s.mode == hashSessTyped {
		s.ts.deleteKey(k, optimize(k))
		return
	}
	s.ds.deleteKey(fb, k, s.ds.w.of(fb, k))
}

func (s *HashMapIntSession[V]) Modify(fb *Fiber, k int32, f func(*Fiber, V) V) {
	if s.mode == hashSessTyped {
		s.ts.modify(fb, k, optimize(k), f)
		return
	}
	s.ds.modify(fb, k, s.ds.w.of(fb, k), func(fb *Fiber, v Value) Value {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		return f(fb, tv)
	})
}

func (s *HashMapIntSession[V]) Finish() Value {
	if s.mode == hashSessTyped {
		root, size, changed := s.ts.finish()
		if !changed {
			return s.orig
		}
		return &typedMap[int32, V]{meta: s.meta, root: root, size: size}
	}
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return mapOf(out)
}

func (s *HashMapIntSession[V]) Abort() {
	if s.mode == hashSessTyped {
		s.ts.abort()
		return
	}
	s.ds.token.finish()
}

// HashMapStringSession drives a transient session over a string-keyed HashMap.
type HashMapStringSession[V any] struct {
	mode    hashSessMode
	ts      typedSession[string, V]
	meta    *typedMapMeta[string, V]
	orig    Value
	ds      tableSession
	dynOrig *table
}

// HashMapBeginString opens a transient session starting from persistent map `m`.
func HashMapBeginString[V any](_ *Fiber, m Value) HashMapStringSession[V] {
	if tm, ok := m.(*typedMap[string, V]); ok {
		return HashMapStringSession[V]{
			mode: hashSessTyped,
			ts:   newTypedSession(tm.root, tm.size),
			meta: tm.meta,
			orig: m,
		}
	}
	if mapSize(m) == 0 && mapWitness(m).kind == witnessString {
		return HashMapStringSession[V]{
			mode: hashSessTyped,
			ts:   newTypedSession[string, V](nil, 0),
			meta: newStringMapMeta[V](),
			orig: m,
		}
	}
	t := hmap(m)
	return HashMapStringSession[V]{
		mode:    hashSessDyn,
		ds:      t.transient(),
		dynOrig: t,
		orig:    m,
	}
}

func (s *HashMapStringSession[V]) Set(fb *Fiber, k string, v V) {
	if s.mode == hashSessTyped {
		s.ts.set(k, v, hashString(k), false)
		return
	}
	s.ds.set(fb, k, v, s.ds.w.of(fb, k), false)
}

func (s *HashMapStringSession[V]) Remove(fb *Fiber, k string) {
	if s.mode == hashSessTyped {
		s.ts.deleteKey(k, hashString(k))
		return
	}
	s.ds.deleteKey(fb, k, s.ds.w.of(fb, k))
}

func (s *HashMapStringSession[V]) Modify(fb *Fiber, k string, f func(*Fiber, V) V) {
	if s.mode == hashSessTyped {
		s.ts.modify(fb, k, hashString(k), f)
		return
	}
	s.ds.modify(fb, k, s.ds.w.of(fb, k), func(fb *Fiber, v Value) Value {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		return f(fb, tv)
	})
}

func (s *HashMapStringSession[V]) Finish() Value {
	if s.mode == hashSessTyped {
		root, size, changed := s.ts.finish()
		if !changed {
			return s.orig
		}
		return &typedMap[string, V]{meta: s.meta, root: root, size: size}
	}
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return mapOf(out)
}

func (s *HashMapStringSession[V]) Abort() {
	if s.mode == hashSessTyped {
		s.ts.abort()
		return
	}
	s.ds.token.finish()
}

// HashMapComparableSession drives a transient session over a comparable-keyed HashMap.
type HashMapComparableSession[K comparable, V any] struct {
	mode    hashSessMode
	ts      typedSession[K, V]
	meta    *typedMapMeta[K, V]
	boxK    func(K) Value
	orig    Value
	ds      tableSession
	dynOrig *table
}

// HashMapBeginComparable opens a transient session starting from persistent map `m`.
func HashMapBeginComparable[K comparable, V any](_ *Fiber, m Value, boxK func(K) Value) HashMapComparableSession[K, V] {
	if tm, ok := m.(*typedMap[K, V]); ok {
		return HashMapComparableSession[K, V]{
			mode: hashSessTyped,
			ts:   newTypedSession(tm.root, tm.size),
			meta: tm.meta,
			boxK: boxK,
			orig: m,
		}
	}
	if mapSize(m) == 0 {
		if w := mapWitness(m); w.kind == witnessComparable {
			if kc, ok := w.codec.(*keyCodec[K]); ok {
				return HashMapComparableSession[K, V]{
					mode: hashSessTyped,
					ts:   newTypedSession[K, V](nil, 0),
					meta: newComparableMapMeta[K, V](kc, w),
					boxK: boxK,
					orig: m,
				}
			}
		}
	}
	t := hmap(m)
	return HashMapComparableSession[K, V]{
		mode:    hashSessDyn,
		ds:      t.transient(),
		dynOrig: t,
		boxK:    boxK,
		orig:    m,
	}
}

func (s *HashMapComparableSession[K, V]) Set(fb *Fiber, k K, v V) {
	if s.mode == hashSessTyped {
		s.ts.set(k, v, s.meta.hash(k), false)
		return
	}
	bk := boxKeyWith(k, s.boxK)
	s.ds.set(fb, bk, v, s.ds.w.of(fb, bk), false)
}

func (s *HashMapComparableSession[K, V]) Remove(fb *Fiber, k K) {
	if s.mode == hashSessTyped {
		s.ts.deleteKey(k, s.meta.hash(k))
		return
	}
	bk := boxKeyWith(k, s.boxK)
	s.ds.deleteKey(fb, bk, s.ds.w.of(fb, bk))
}

func (s *HashMapComparableSession[K, V]) Modify(fb *Fiber, k K, f func(*Fiber, V) V) {
	if s.mode == hashSessTyped {
		s.ts.modify(fb, k, s.meta.hash(k), f)
		return
	}
	bk := boxKeyWith(k, s.boxK)
	s.ds.modify(fb, bk, s.ds.w.of(fb, bk), func(fb *Fiber, v Value) Value {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		return f(fb, tv)
	})
}

func (s *HashMapComparableSession[K, V]) Finish() Value {
	if s.mode == hashSessTyped {
		root, size, changed := s.ts.finish()
		if !changed {
			return s.orig
		}
		return &typedMap[K, V]{meta: s.meta, root: root, size: size}
	}
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return mapOf(out)
}

func (s *HashMapComparableSession[K, V]) Abort() {
	if s.mode == hashSessTyped {
		s.ts.abort()
		return
	}
	s.ds.token.finish()
}

// HashMapDynSession drives a transient session over any dynamic/polymorphic HashMap.
type HashMapDynSession struct {
	ds      tableSession
	dynOrig *table
	orig    Value
}

func HashMapBeginDyn(_ *Fiber, m Value) HashMapDynSession {
	t := hmap(m)
	return HashMapDynSession{ds: t.transient(), dynOrig: t, orig: m}
}

func (s *HashMapDynSession) Set(fb *Fiber, k, v Value) {
	s.ds.set(fb, k, v, s.ds.w.of(fb, k), false)
}

func (s *HashMapDynSession) Remove(fb *Fiber, k Value) {
	s.ds.deleteKey(fb, k, s.ds.w.of(fb, k))
}

func (s *HashMapDynSession) Modify(fb *Fiber, k, f Value) {
	s.ds.modify(fb, k, s.ds.w.of(fb, k), func(fb *Fiber, v Value) Value {
		return Apply(fb, f, v)
	})
}

func (s *HashMapDynSession) Finish() Value {
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return mapOf(out)
}

func (s *HashMapDynSession) Abort() {
	s.ds.token.finish()
}
