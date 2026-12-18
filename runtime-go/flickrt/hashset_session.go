package flickrt

// Exported compiler-driven transient sessions for HashSet (#1055).

// HashSetIntSession drives a transient session over an int32 HashSet.
type HashSetIntSession struct {
	mode    hashSessMode
	ts      typedSession[int32, struct{}]
	meta    *typedSetMeta[int32]
	orig    Value
	ds      tableSession
	dynOrig *table
}

func HashSetBeginInt(_ *Fiber, s Value) HashSetIntSession {
	if ts, ok := s.(*typedSet[int32]); ok {
		return HashSetIntSession{
			mode: hashSessTyped,
			ts:   newTypedSession(ts.root, ts.size),
			meta: ts.meta,
			orig: s,
		}
	}
	if hs, ok := s.(HashSet); ok && hs.size == 0 && hs.w.kind == witnessInt {
		return HashSetIntSession{
			mode: hashSessTyped,
			ts:   newTypedSession[int32, struct{}](nil, 0),
			meta: intSetMeta,
			orig: s,
		}
	}
	t := set(s)
	return HashSetIntSession{mode: hashSessDyn, ds: t.transient(), dynOrig: t, orig: s}
}

func (s *HashSetIntSession) Insert(fb *Fiber, x int32) {
	if s.mode == hashSessTyped {
		s.ts.set(x, struct{}{}, optimize(x), true)
		return
	}
	s.ds.set(fb, x, Unit, s.ds.w.of(fb, x), true)
}

func (s *HashSetIntSession) Remove(fb *Fiber, x int32) {
	if s.mode == hashSessTyped {
		s.ts.deleteKey(x, optimize(x))
		return
	}
	s.ds.deleteKey(fb, x, s.ds.w.of(fb, x))
}

func (s *HashSetIntSession) Finish() Value {
	if s.mode == hashSessTyped {
		root, size, changed := s.ts.finish()
		if !changed {
			return s.orig
		}
		return &typedSet[int32]{meta: s.meta, root: root, size: size}
	}
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return setOf(out)
}

func (s *HashSetIntSession) Abort() {
	if s.mode == hashSessTyped {
		s.ts.abort()
		return
	}
	s.ds.token.finish()
}

// HashSetStringSession drives a transient session over a string HashSet.
type HashSetStringSession struct {
	mode    hashSessMode
	ts      typedSession[string, struct{}]
	meta    *typedSetMeta[string]
	orig    Value
	ds      tableSession
	dynOrig *table
}

func HashSetBeginString(_ *Fiber, s Value) HashSetStringSession {
	if ts, ok := s.(*typedSet[string]); ok {
		return HashSetStringSession{
			mode: hashSessTyped,
			ts:   newTypedSession(ts.root, ts.size),
			meta: ts.meta,
			orig: s,
		}
	}
	if hs, ok := s.(HashSet); ok && hs.size == 0 && hs.w.kind == witnessString {
		return HashSetStringSession{
			mode: hashSessTyped,
			ts:   newTypedSession[string, struct{}](nil, 0),
			meta: stringSetMeta,
			orig: s,
		}
	}
	t := set(s)
	return HashSetStringSession{mode: hashSessDyn, ds: t.transient(), dynOrig: t, orig: s}
}

func (s *HashSetStringSession) Insert(fb *Fiber, x string) {
	if s.mode == hashSessTyped {
		s.ts.set(x, struct{}{}, hashString(x), true)
		return
	}
	s.ds.set(fb, x, Unit, s.ds.w.of(fb, x), true)
}

func (s *HashSetStringSession) Remove(fb *Fiber, x string) {
	if s.mode == hashSessTyped {
		s.ts.deleteKey(x, hashString(x))
		return
	}
	s.ds.deleteKey(fb, x, s.ds.w.of(fb, x))
}

func (s *HashSetStringSession) Finish() Value {
	if s.mode == hashSessTyped {
		root, size, changed := s.ts.finish()
		if !changed {
			return s.orig
		}
		return &typedSet[string]{meta: s.meta, root: root, size: size}
	}
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return setOf(out)
}

func (s *HashSetStringSession) Abort() {
	if s.mode == hashSessTyped {
		s.ts.abort()
		return
	}
	s.ds.token.finish()
}

// HashSetComparableSession drives a transient session over a comparable-keyed HashSet.
type HashSetComparableSession[K comparable] struct {
	mode    hashSessMode
	ts      typedSession[K, struct{}]
	meta    *typedSetMeta[K]
	boxK    func(K) Value
	orig    Value
	ds      tableSession
	dynOrig *table
}

func HashSetBeginComparable[K comparable](_ *Fiber, s Value, boxK func(K) Value) HashSetComparableSession[K] {
	if ts, ok := s.(*typedSet[K]); ok {
		return HashSetComparableSession[K]{
			mode: hashSessTyped,
			ts:   newTypedSession(ts.root, ts.size),
			meta: ts.meta,
			boxK: boxK,
			orig: s,
		}
	}
	if hs, ok := s.(HashSet); ok && hs.size == 0 && hs.w.kind == witnessComparable {
		if kc, ok := hs.w.codec.(*keyCodec[K]); ok {
			return HashSetComparableSession[K]{
				mode: hashSessTyped,
				ts:   newTypedSession[K, struct{}](nil, 0),
				meta: newComparableSetMeta[K](kc, hs.w),
				boxK: boxK,
				orig: s,
			}
		}
	}
	t := set(s)
	return HashSetComparableSession[K]{mode: hashSessDyn, ds: t.transient(), dynOrig: t, boxK: boxK, orig: s}
}

func (s *HashSetComparableSession[K]) Insert(fb *Fiber, x K) {
	if s.mode == hashSessTyped {
		s.ts.set(x, struct{}{}, s.meta.hash(x), true)
		return
	}
	bx := boxKeyWith(x, s.boxK)
	s.ds.set(fb, bx, Unit, s.ds.w.of(fb, bx), true)
}

func (s *HashSetComparableSession[K]) Remove(fb *Fiber, x K) {
	if s.mode == hashSessTyped {
		s.ts.deleteKey(x, s.meta.hash(x))
		return
	}
	bx := boxKeyWith(x, s.boxK)
	s.ds.deleteKey(fb, bx, s.ds.w.of(fb, bx))
}

func (s *HashSetComparableSession[K]) Finish() Value {
	if s.mode == hashSessTyped {
		root, size, changed := s.ts.finish()
		if !changed {
			return s.orig
		}
		return &typedSet[K]{meta: s.meta, root: root, size: size}
	}
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return setOf(out)
}

func (s *HashSetComparableSession[K]) Abort() {
	if s.mode == hashSessTyped {
		s.ts.abort()
		return
	}
	s.ds.token.finish()
}

// HashSetDynSession drives a transient session over any dynamic/polymorphic HashSet.
type HashSetDynSession struct {
	ds      tableSession
	dynOrig *table
	orig    Value
}

func HashSetBeginDyn(_ *Fiber, s Value) HashSetDynSession {
	t := set(s)
	return HashSetDynSession{ds: t.transient(), dynOrig: t, orig: s}
}

func (s *HashSetDynSession) Insert(fb *Fiber, x Value) {
	s.ds.set(fb, x, Unit, s.ds.w.of(fb, x), true)
}

func (s *HashSetDynSession) Remove(fb *Fiber, x Value) {
	s.ds.deleteKey(fb, x, s.ds.w.of(fb, x))
}

func (s *HashSetDynSession) Finish() Value {
	out := s.ds.finish()
	if out == s.dynOrig {
		return s.orig
	}
	return setOf(out)
}

func (s *HashSetDynSession) Abort() {
	s.ds.token.finish()
}
