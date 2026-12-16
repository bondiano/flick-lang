package flickrt

// editToken-scoped transient session with chunked node slab allocation for Trie[V].

const (
	tstSlabInit = 128
	tstSlabMax  = 4096
)

type tstSession[V any] struct {
	root     *tstNode[V]
	blank    V
	count    int32
	hasBlank bool
	orig     *typedTrie[V]
	changed  bool
	token    *editToken
	slab     []tstNode[V]
	chunk    int
}

func newTstSession[V any](t *typedTrie[V]) tstSession[V] {
	if t == nil {
		return tstSession[V]{token: newEditToken()}
	}
	return tstSession[V]{
		root:     t.root,
		blank:    t.blank,
		count:    t.count,
		hasBlank: t.hasBlank,
		orig:     t,
		token:    newEditToken(),
	}
}

func (s *tstSession[V]) checkOpen() {
	if s.token == nil || s.token.done {
		panic(Defect{"transient session already finished"})
	}
}

func (s *tstSession[V]) alloc(code uint16) *tstNode[V] {
	if len(s.slab) == 0 {
		sz := s.chunk
		if sz == 0 {
			sz = tstSlabInit
		} else if sz < tstSlabMax {
			sz <<= 1
			if sz > tstSlabMax {
				sz = tstSlabMax
			}
		}
		s.chunk = sz
		s.slab = make([]tstNode[V], sz)
	}
	n := &s.slab[0]
	s.slab = s.slab[1:]
	n.edit = s.token.stamp()
	n.code = code
	return n
}

func (s *tstSession[V]) clone(src *tstNode[V]) *tstNode[V] {
	s.token.recordCopy(src)
	n := s.alloc(src.code)
	n.left = src.left
	n.mid = src.mid
	n.right = src.right
	n.key = src.key
	n.val = src.val
	n.hasEntry = src.hasEntry
	return n
}

func (s *tstSession[V]) putNewASCII(key string, at int, val V) *tstNode[V] {
	first := s.alloc(uint16(key[at]))
	cur := first
	for i := at + 1; i < len(key); i++ {
		next := s.alloc(uint16(key[i]))
		cur.mid = next
		cur = next
	}
	cur.key = key
	cur.val = val
	cur.hasEntry = true
	return first
}

func (s *tstSession[V]) putASCII(n *tstNode[V], key string, at int, val V) (*tstNode[V], bool) {
	if n == nil {
		return s.putNewASCII(key, at, val), true
	}
	c := uint16(key[at])
	if c < n.code {
		left, added := s.putASCII(n.left, key, at, val)
		if s.token.owns(n.edit) {
			n.left = left
			return n, added
		}
		cp := s.clone(n)
		cp.left = left
		return cp, added
	}
	if c > n.code {
		right, added := s.putASCII(n.right, key, at, val)
		if s.token.owns(n.edit) {
			n.right = right
			return n, added
		}
		cp := s.clone(n)
		cp.right = right
		return cp, added
	}
	if at+1 == len(key) {
		added := !n.hasEntry
		if s.token.owns(n.edit) {
			n.key = key
			n.val = val
			n.hasEntry = true
			return n, added
		}
		cp := s.clone(n)
		cp.key = key
		cp.val = val
		cp.hasEntry = true
		return cp, added
	}
	mid, added := s.putASCII(n.mid, key, at+1, val)
	if s.token.owns(n.edit) {
		n.mid = mid
		return n, added
	}
	cp := s.clone(n)
	cp.mid = mid
	return cp, added
}

func (s *tstSession[V]) putNewUnits(key string, units []uint16, at int, val V) *tstNode[V] {
	first := s.alloc(units[at])
	cur := first
	for i := at + 1; i < len(units); i++ {
		next := s.alloc(units[i])
		cur.mid = next
		cur = next
	}
	cur.key = key
	cur.val = val
	cur.hasEntry = true
	return first
}

func (s *tstSession[V]) putUnits(n *tstNode[V], key string, units []uint16, at int, val V) (*tstNode[V], bool) {
	if n == nil {
		return s.putNewUnits(key, units, at, val), true
	}
	c := units[at]
	if c < n.code {
		left, added := s.putUnits(n.left, key, units, at, val)
		if s.token.owns(n.edit) {
			n.left = left
			return n, added
		}
		cp := s.clone(n)
		cp.left = left
		return cp, added
	}
	if c > n.code {
		right, added := s.putUnits(n.right, key, units, at, val)
		if s.token.owns(n.edit) {
			n.right = right
			return n, added
		}
		cp := s.clone(n)
		cp.right = right
		return cp, added
	}
	if at+1 == len(units) {
		added := !n.hasEntry
		if s.token.owns(n.edit) {
			n.key = key
			n.val = val
			n.hasEntry = true
			return n, added
		}
		cp := s.clone(n)
		cp.key = key
		cp.val = val
		cp.hasEntry = true
		return cp, added
	}
	mid, added := s.putUnits(n.mid, key, units, at+1, val)
	if s.token.owns(n.edit) {
		n.mid = mid
		return n, added
	}
	cp := s.clone(n)
	cp.mid = mid
	return cp, added
}

func (s *tstSession[V]) set(key string, val V) {
	s.checkOpen()
	s.changed = true
	if len(key) == 0 {
		if !s.hasBlank {
			s.count++
		}
		s.blank = val
		s.hasBlank = true
		return
	}
	var added bool
	if isASCIIString(key) {
		s.root, added = s.putASCII(s.root, key, 0, val)
	} else {
		var buf [32]uint16
		s.root, added = s.putUnits(s.root, key, stringUTF16Units(key, &buf), 0, val)
	}
	if added {
		s.count++
	}
}

func (s *tstSession[V]) dropASCII(n *tstNode[V], key string, at int) (*tstNode[V], bool) {
	if n == nil {
		return nil, false
	}
	c := uint16(key[at])
	if c < n.code {
		left, removed := s.dropASCII(n.left, key, at)
		if !removed {
			return n, false
		}
		if s.token.owns(n.edit) {
			n.left = left
			return n.pruned(), true
		}
		cp := s.clone(n)
		cp.left = left
		return cp.pruned(), true
	}
	if c > n.code {
		right, removed := s.dropASCII(n.right, key, at)
		if !removed {
			return n, false
		}
		if s.token.owns(n.edit) {
			n.right = right
			return n.pruned(), true
		}
		cp := s.clone(n)
		cp.right = right
		return cp.pruned(), true
	}
	if at+1 == len(key) {
		if !n.hasEntry {
			return n, false
		}
		if s.token.owns(n.edit) {
			n.hasEntry = false
			n.key = ""
			var zero V
			n.val = zero
			return n.pruned(), true
		}
		cp := s.clone(n)
		cp.hasEntry = false
		cp.key = ""
		var zero V
		cp.val = zero
		return cp.pruned(), true
	}
	mid, removed := s.dropASCII(n.mid, key, at+1)
	if !removed {
		return n, false
	}
	if s.token.owns(n.edit) {
		n.mid = mid
		return n.pruned(), true
	}
	cp := s.clone(n)
	cp.mid = mid
	return cp.pruned(), true
}

func (s *tstSession[V]) dropUnits(n *tstNode[V], units []uint16, at int) (*tstNode[V], bool) {
	if n == nil {
		return nil, false
	}
	c := units[at]
	if c < n.code {
		left, removed := s.dropUnits(n.left, units, at)
		if !removed {
			return n, false
		}
		if s.token.owns(n.edit) {
			n.left = left
			return n.pruned(), true
		}
		cp := s.clone(n)
		cp.left = left
		return cp.pruned(), true
	}
	if c > n.code {
		right, removed := s.dropUnits(n.right, units, at)
		if !removed {
			return n, false
		}
		if s.token.owns(n.edit) {
			n.right = right
			return n.pruned(), true
		}
		cp := s.clone(n)
		cp.right = right
		return cp.pruned(), true
	}
	if at+1 == len(units) {
		if !n.hasEntry {
			return n, false
		}
		if s.token.owns(n.edit) {
			n.hasEntry = false
			n.key = ""
			var zero V
			n.val = zero
			return n.pruned(), true
		}
		cp := s.clone(n)
		cp.hasEntry = false
		cp.key = ""
		var zero V
		cp.val = zero
		return cp.pruned(), true
	}
	mid, removed := s.dropUnits(n.mid, units, at+1)
	if !removed {
		return n, false
	}
	if s.token.owns(n.edit) {
		n.mid = mid
		return n.pruned(), true
	}
	cp := s.clone(n)
	cp.mid = mid
	return cp.pruned(), true
}

func (s *tstSession[V]) remove(key string) {
	s.checkOpen()
	if len(key) == 0 {
		if !s.hasBlank {
			return
		}
		s.hasBlank = false
		var zero V
		s.blank = zero
		s.count--
		s.changed = true
		return
	}
	var removed bool
	if isASCIIString(key) {
		s.root, removed = s.dropASCII(s.root, key, 0)
	} else {
		var buf [32]uint16
		s.root, removed = s.dropUnits(s.root, stringUTF16Units(key, &buf), 0)
	}
	if removed {
		s.count--
		s.changed = true
	}
}

func (s *tstSession[V]) modify(fb *Fiber, key string, f func(*Fiber, V) V) {
	s.checkOpen()
	if len(key) == 0 {
		if !s.hasBlank {
			return
		}
		s.blank = f(fb, s.blank)
		s.changed = true
		return
	}
	var n *tstNode[V]
	if isASCIIString(key) {
		n = s.root.underASCII(key)
	} else {
		var buf [32]uint16
		n = s.root.underUnits(stringUTF16Units(key, &buf))
	}
	if n == nil || !n.hasEntry {
		return
	}
	nv := f(fb, n.val)
	s.set(key, nv)
}

func (s *tstSession[V]) finish() *typedTrie[V] {
	s.token.finish()
	s.slab = nil
	if !s.changed && s.orig != nil {
		return s.orig
	}
	return &typedTrie[V]{
		root:     s.root,
		blank:    s.blank,
		count:    s.count,
		hasBlank: s.hasBlank,
	}
}

func (s *tstSession[V]) abort() {
	s.token.finish()
	s.slab = nil
}

// TrieSession drives a compiler-inserted transient session over a typed Trie[V].
type TrieSession[V any] struct {
	typed bool
	ts    tstSession[V]
	ds    tstSession[Value]
	orig  Value
}

func TrieBegin[V any](t Value) TrieSession[V] {
	if tt, ok := t.(*typedTrie[V]); ok {
		return TrieSession[V]{typed: true, ts: newTstSession(tt), orig: t}
	}
	if tr, ok := t.(trieAny); ok && tr.trieSize() == 0 {
		return TrieSession[V]{typed: true, ts: newTstSession[V](nil), orig: t}
	}
	return TrieSession[V]{typed: false, ds: newTstSession(t.(trieAny).trieToDynamic()), orig: t}
}

func (s *TrieSession[V]) Set(key string, val V) {
	if s.typed {
		s.ts.set(key, val)
		return
	}
	s.ds.set(key, val)
}

func (s *TrieSession[V]) Remove(key string) {
	if s.typed {
		s.ts.remove(key)
		return
	}
	s.ds.remove(key)
}

func (s *TrieSession[V]) Modify(fb *Fiber, key string, f func(*Fiber, V) V) {
	if s.typed {
		s.ts.modify(fb, key, f)
		return
	}
	s.ds.modify(fb, key, func(fb *Fiber, v Value) Value {
		var tv V
		if v != nil {
			tv = v.(V)
		}
		return f(fb, tv)
	})
}

func (s *TrieSession[V]) Finish() Value {
	if s.typed {
		out := s.ts.finish()
		if !s.ts.changed && s.orig != nil {
			return s.orig
		}
		return out
	}
	out := s.ds.finish()
	if !s.ds.changed && s.orig != nil {
		return s.orig
	}
	return out
}

func (s *TrieSession[V]) Abort() {
	if s.typed {
		s.ts.abort()
		return
	}
	s.ds.abort()
}

// TrieDynSession drives a transient session over an erased/polymorphic Trie.
type TrieDynSession struct {
	ds   tstSession[Value]
	orig Value
}

func TrieBeginDyn(t Value) TrieDynSession {
	if dt, ok := t.(*typedTrie[Value]); ok {
		return TrieDynSession{ds: newTstSession(dt), orig: t}
	}
	return TrieDynSession{ds: newTstSession(t.(trieAny).trieToDynamic()), orig: t}
}

func (s *TrieDynSession) Set(key string, val Value) { s.ds.set(key, val) }
func (s *TrieDynSession) Remove(key string)         { s.ds.remove(key) }
func (s *TrieDynSession) Modify(fb *Fiber, key string, f Value) {
	s.ds.modify(fb, key, func(fb *Fiber, v Value) Value { return Apply(fb, f, v) })
}
func (s *TrieDynSession) Finish() Value {
	out := s.ds.finish()
	if !s.ds.changed && s.orig != nil {
		return s.orig
	}
	return out
}
func (s *TrieDynSession) Abort() { s.ds.abort() }
