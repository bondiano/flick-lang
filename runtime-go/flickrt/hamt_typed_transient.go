package flickrt

type hashSessMode uint8

const (
	hashSessTyped hashSessMode = iota
	hashSessDyn
)

// typedSession runs a sequence of updates over a typed CHAMP HAMT using a
// single editToken and chunked slab buffers. Nodes created in this session
// mutate in place; shared nodes are copied at most once. Calling finish or
// abort closes the token in O(1) so all nodes become shared and immutable.
type typedSession[K comparable, V any] struct {
	root       *tnode[K, V]
	size       int32
	orig       *tnode[K, V]
	origN      int32
	token      *editToken
	nodeSlab   []tnode[K, V]
	entrySlab  []tentry[K, V]
	kidSlab    []*tnode[K, V]
	nodeChunk  int
	entryChunk int
	kidChunk   int
}

type tpathFrame[K comparable, V any] struct {
	node *tnode[K, V]
	bit  uint32
	idx  int
}

func newTypedSession[K comparable, V any](root *tnode[K, V], size int32) typedSession[K, V] {
	return typedSession[K, V]{
		root:  root,
		size:  size,
		orig:  root,
		origN: size,
		token: newEditToken(),
	}
}

func (s *typedSession[K, V]) checkOpen() {
	if s.token == nil || s.token.done {
		panic(Defect{"transient session already finished"})
	}
}

// unwind replaces the child at each ancestor frame along path[0:depth] up to
// the first token-owned ancestor (mutated in place) or updates s.root.
// Invariant: whenever a node n reachable from s.root has n.edit == token,
// every ancestor of n on the path from s.root also has edit == token.
func (s *typedSession[K, V]) unwind(path *[8]tpathFrame[K, V], depth int, cur *tnode[K, V], exact bool) {
	token := s.token
	for d := depth - 1; d >= 0; d-- {
		anc := path[d].node
		ni := path[d].idx
		if anc.edit == token {
			anc.kids[ni] = cur
			return
		}
		token.recordCopy(anc)
		var kids []*tnode[K, V]
		var entries []tentry[K, V]
		if exact {
			kids = s.cloneKidsExact(anc.kids)
			entries = s.cloneEntriesExact(anc.entries)
		} else {
			kids = s.cloneKids(anc.kids)
			entries = s.cloneEntries(anc.entries)
		}
		kids[ni] = cur
		cur = s.allocNode(anc.dataMap, anc.nodeMap, entries, kids)
	}
	s.root = cur
}

func (s *typedSession[K, V]) set(k K, v V, h int32, keep bool) {
	s.checkOpen()
	token := s.token
	e := tentry[K, V]{key: k, value: v, hash: h}
	n := s.root
	if n == nil {
		s.root = s.allocNode(uint32(1)<<frag(h, 0), 0, s.singleEntry(e), nil)
		s.size++
		return
	}
	var path [8]tpathFrame[K, V]
	depth := 0
	var shift uint
	for {
		if n.isCollision() {
			if n.entries[0].hash == h {
				for i := range n.entries {
					if n.entries[i].key != k {
						continue
					}
					if keep {
						return
					}
					if n.edit == token {
						n.entries[i] = e
						return
					}
					token.recordCopy(n)
					entries := s.cloneEntries(n.entries)
					entries[i] = e
					s.unwind(&path, depth, s.allocNode(0, 0, entries, nil), false)
					return
				}
				s.size++
				if n.edit == token {
					s.appendEntryAt(n, len(n.entries), e)
					return
				}
				token.recordCopy(n)
				entries := s.cloneInsertEntry(n.entries, len(n.entries), e)
				s.unwind(&path, depth, s.allocNode(0, 0, entries, nil), false)
				return
			}
			s.size++
			s.unwind(&path, depth, s.splitCollision(n, e, shift), false)
			return
		}
		bit := uint32(1) << frag(h, shift)
		if n.dataMap&bit != 0 {
			i := n.dataSlot(bit)
			old := n.entries[i]
			if old.hash == h && old.key == k {
				if keep {
					return
				}
				if n.edit == token {
					n.entries[i] = e
					return
				}
				token.recordCopy(n)
				entries := s.cloneEntries(n.entries)
				entries[i] = e
				s.unwind(&path, depth, s.allocNode(n.dataMap, n.nodeMap, entries, s.cloneKids(n.kids)), false)
				return
			}
			s.size++
			sub := s.mergeTwoSlab(old, e, shift+5)
			if n.edit == token {
				copy(n.entries[i:], n.entries[i+1:])
				var zero tentry[K, V]
				n.entries[len(n.entries)-1] = zero
				n.entries = n.entries[:len(n.entries)-1]
				s.appendKidAt(n, n.nodeSlot(bit), sub)
				n.dataMap &^= bit
				n.nodeMap |= bit
				return
			}
			token.recordCopy(n)
			entries := s.cloneRemoveEntry(n.entries, i)
			kids := s.cloneInsertKid(n.kids, n.nodeSlot(bit), sub)
			s.unwind(&path, depth, s.allocNode(n.dataMap&^bit, n.nodeMap|bit, entries, kids), false)
			return
		}
		if n.nodeMap&bit != 0 {
			ni := n.nodeSlot(bit)
			path[depth] = tpathFrame[K, V]{node: n, bit: bit, idx: ni}
			depth++
			n = n.kids[ni]
			shift += 5
			continue
		}
		s.size++
		i := n.dataSlot(bit)
		if n.edit == token {
			s.appendEntryAt(n, i, e)
			n.dataMap |= bit
			return
		}
		token.recordCopy(n)
		entries := s.cloneInsertEntry(n.entries, i, e)
		s.unwind(&path, depth, s.allocNode(n.dataMap|bit, n.nodeMap, entries, s.cloneKids(n.kids)), false)
		return
	}
}

func (s *typedSession[K, V]) modify(fb *Fiber, k K, h int32, f func(*Fiber, V) V) bool {
	s.checkOpen()
	n := s.root
	if n == nil {
		return false
	}
	token := s.token
	var path [8]tpathFrame[K, V]
	depth := 0
	var shift uint
	for {
		if n.isCollision() {
			if n.entries[0].hash != h {
				return false
			}
			for i := range n.entries {
				if n.entries[i].key != k {
					continue
				}
				nv := f(fb, n.entries[i].value)
				if n.edit == token {
					n.entries[i].value = nv
					return true
				}
				token.recordCopy(n)
				entries := s.cloneEntriesExact(n.entries)
				entries[i].value = nv
				s.unwind(&path, depth, s.allocNode(0, 0, entries, nil), true)
				return true
			}
			return false
		}
		bit := uint32(1) << frag(h, shift)
		if n.dataMap&bit != 0 {
			i := n.dataSlot(bit)
			old := n.entries[i]
			if old.hash != h || old.key != k {
				return false
			}
			nv := f(fb, old.value)
			if n.edit == token {
				n.entries[i].value = nv
				return true
			}
			token.recordCopy(n)
			entries := s.cloneEntriesExact(n.entries)
			entries[i].value = nv
			kids := s.cloneKidsExact(n.kids)
			s.unwind(&path, depth, s.allocNode(n.dataMap, n.nodeMap, entries, kids), true)
			return true
		}
		if n.nodeMap&bit == 0 {
			return false
		}
		ni := n.nodeSlot(bit)
		path[depth] = tpathFrame[K, V]{node: n, bit: bit, idx: ni}
		depth++
		n = n.kids[ni]
		shift += 5
	}
}

func (s *typedSession[K, V]) deleteKey(k K, h int32) {
	s.checkOpen()
	n := s.root
	if n == nil {
		return
	}
	token := s.token
	var path [8]tpathFrame[K, V]
	depth := 0
	var shift uint
	var cur *tnode[K, V]
	for {
		if n.isCollision() {
			if n.entries[0].hash != h {
				return
			}
			found := -1
			for i := range n.entries {
				if n.entries[i].key == k {
					found = i
					break
				}
			}
			if found < 0 {
				return
			}
			s.size--
			if n.edit == token {
				copy(n.entries[found:], n.entries[found+1:])
				var zero tentry[K, V]
				n.entries[len(n.entries)-1] = zero
				n.entries = n.entries[:len(n.entries)-1]
				if len(n.entries) == 1 {
					n.dataMap = uint32(1) << frag(n.entries[0].hash, shift)
				}
				cur = n
			} else {
				token.recordCopy(n)
				entries := s.cloneRemoveEntry(n.entries, found)
				if len(entries) == 1 {
					cur = s.allocNode(uint32(1)<<frag(entries[0].hash, shift), 0, entries, nil)
				} else {
					cur = s.allocNode(0, 0, entries, nil)
				}
			}
			break
		}
		bit := uint32(1) << frag(h, shift)
		if n.dataMap&bit != 0 {
			i := n.dataSlot(bit)
			old := n.entries[i]
			if old.hash != h || old.key != k {
				return
			}
			s.size--
			if len(n.entries) == 1 && len(n.kids) == 0 {
				cur = nil
			} else if n.edit == token {
				copy(n.entries[i:], n.entries[i+1:])
				var zero tentry[K, V]
				n.entries[len(n.entries)-1] = zero
				n.entries = n.entries[:len(n.entries)-1]
				n.dataMap &^= bit
				cur = n
			} else {
				token.recordCopy(n)
				entries := s.cloneRemoveEntry(n.entries, i)
				cur = s.allocNode(n.dataMap&^bit, n.nodeMap, entries, s.cloneKidsExact(n.kids))
			}
			break
		}
		if n.nodeMap&bit == 0 {
			return
		}
		ni := n.nodeSlot(bit)
		path[depth] = tpathFrame[K, V]{node: n, bit: bit, idx: ni}
		depth++
		n = n.kids[ni]
		shift += 5
	}
	// Unwind deletions, collapsing empty or single-entry subtrees as needed.
	for d := depth - 1; d >= 0; d-- {
		anc := path[d].node
		bit := path[d].bit
		ni := path[d].idx
		if cur == nil {
			if len(anc.entries) == 0 && len(anc.kids) == 1 {
				cur = nil
				continue
			}
			if anc.edit == token {
				copy(anc.kids[ni:], anc.kids[ni+1:])
				anc.kids[len(anc.kids)-1] = nil
				anc.kids = anc.kids[:len(anc.kids)-1]
				anc.nodeMap &^= bit
				cur = anc
				continue
			}
			token.recordCopy(anc)
			cur = s.allocNode(anc.dataMap, anc.nodeMap&^bit, s.cloneEntriesExact(anc.entries), s.cloneRemoveKid(anc.kids, ni))
			continue
		}
		if cur.isSingleEntry() {
			promoted := cur.entries[0]
			if len(anc.entries) == 0 && len(anc.kids) == 1 {
				if anc.edit == token {
					anc.dataMap = bit
					anc.nodeMap = 0
					anc.kids[0] = nil
					anc.kids = anc.kids[:0]
					if cap(anc.entries) >= 1 {
						anc.entries = anc.entries[:1]
						anc.entries[0] = promoted
					} else {
						anc.entries = s.singleEntry(promoted)
					}
					cur = anc
					continue
				}
				token.recordCopy(anc)
				cur = s.allocNode(bit, 0, s.singleEntry(promoted), nil)
				continue
			}
			if anc.edit == token {
				copy(anc.kids[ni:], anc.kids[ni+1:])
				anc.kids[len(anc.kids)-1] = nil
				anc.kids = anc.kids[:len(anc.kids)-1]
				anc.nodeMap &^= bit
				s.appendEntryAt(anc, anc.dataSlot(bit), promoted)
				anc.dataMap |= bit
				return
			}
			token.recordCopy(anc)
			entries := s.cloneInsertEntry(anc.entries, anc.dataSlot(bit), promoted)
			kids := s.cloneRemoveKid(anc.kids, ni)
			cur = s.allocNode(anc.dataMap|bit, anc.nodeMap&^bit, entries, kids)
			continue
		}
		if cur == anc.kids[ni] {
			return
		}
		if anc.edit == token {
			anc.kids[ni] = cur
			return
		}
		token.recordCopy(anc)
		kids := s.cloneKidsExact(anc.kids)
		kids[ni] = cur
		cur = s.allocNode(anc.dataMap, anc.nodeMap, s.cloneEntriesExact(anc.entries), kids)
	}
	s.root = cur
}

// finish closes the session in O(1) and returns the resulting root, size, and
// whether the trie changed relative to the starting root/size.
func (s *typedSession[K, V]) finish() (*tnode[K, V], int32, bool) {
	s.token.finish()
	s.nodeSlab = nil
	s.entrySlab = nil
	s.kidSlab = nil
	return s.root, s.size, s.root != s.orig || s.size != s.origN
}

// abort closes the session token in O(1) without publishing the transient root.
// It is idempotent and safe to invoke from defer after finish.
func (s *typedSession[K, V]) abort() {
	s.token.finish()
	s.nodeSlab = nil
	s.entrySlab = nil
	s.kidSlab = nil
}

// splitCollision separates an existing collision node from an entry with a
// distinct hash starting at `shift`.
func (s *typedSession[K, V]) splitCollision(n *tnode[K, V], e tentry[K, V], shift uint) *tnode[K, V] {
	nf := frag(n.entries[0].hash, shift)
	ef := frag(e.hash, shift)
	if nf == ef {
		sub := s.splitCollision(n, e, shift+5)
		return s.allocNode(0, uint32(1)<<nf, nil, s.singleKid(sub))
	}
	return s.allocNode(uint32(1)<<ef, uint32(1)<<nf, s.singleEntry(e), s.singleKid(n))
}

// kept builds a new persistent trie with the entries `keep` retains, in walk order.
func (n *tnode[K, V]) kept(keep func(K, V, int32) bool) (*tnode[K, V], int32) {
	sess := newTypedSession[K, V](nil, 0)
	n.each(func(k K, v V, h int32) bool {
		if keep(k, v, h) {
			sess.set(k, v, h, false)
		}
		return true
	})
	root, count, _ := sess.finish()
	return root, count
}
