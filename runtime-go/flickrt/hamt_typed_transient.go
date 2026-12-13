package flickrt

// typedSession runs a sequence of updates over a typed CHAMP HAMT using a
// single editToken. Nodes created in this session mutate in place; shared nodes
// are copied at most once. Calling finish closes the token in O(1) so all nodes
// become shared and immutable.
type typedSession[K comparable, V any] struct {
	root  *tnode[K, V]
	size  int32
	orig  *tnode[K, V]
	origN int32
	token *editToken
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
	if s.token.done {
		panic(Defect{"transient session already finished"})
	}
}

func (s *typedSession[K, V]) set(k K, v V, h int32, keep bool) {
	s.checkOpen()
	var added bool
	s.root, added = s.root.withTransient(tentry[K, V]{key: k, value: v, hash: h}, 0, keep, s.token)
	if added {
		s.size++
	}
}

func (s *typedSession[K, V]) deleteKey(k K, h int32) {
	s.checkOpen()
	var removed bool
	s.root, removed = s.root.withoutTransient(k, h, 0, s.token)
	if removed {
		s.size--
	}
}

func (s *typedSession[K, V]) modify(fb *Fiber, k K, h int32, f func(*Fiber, V) V) bool {
	s.checkOpen()
	var found bool
	s.root, found = s.root.modifyTransient(fb, k, h, 0, f, s.token)
	return found
}

// finish closes the session in O(1) and returns the resulting root, size, and
// whether the trie changed relative to the starting root/size.
func (s *typedSession[K, V]) finish() (*tnode[K, V], int32, bool) {
	s.token.finish()
	return s.root, s.size, s.root != s.orig || s.size != s.origN
}

// withTransient inserts `e` with copy-on-write scoped to `token`.
// Every node owned by `token` (`token.owns(n.edit)`) owns its `entries` and
// `kids` slices exclusively and mutates in place; shared nodes are copied at
// most once.
func (n *tnode[K, V]) withTransient(e tentry[K, V], shift uint, keep bool, token *editToken) (*tnode[K, V], bool) {
	if n == nil {
		return &tnode[K, V]{dataMap: uint32(1) << frag(e.hash, shift), entries: []tentry[K, V]{e}, edit: token.stamp()}, true
	}
	if n.isCollision() {
		if n.entries[0].hash == e.hash {
			for i := range n.entries {
				if n.entries[i].key != e.key {
					continue
				}
				if keep {
					return n, false
				}
				if token.owns(n.edit) {
					n.entries[i] = e
					return n, false
				}
				token.recordCopy(n)
				entries := tcloneEntries(n.entries)
				entries[i] = e
				return &tnode[K, V]{entries: entries, edit: token.stamp()}, false
			}
			if token.owns(n.edit) {
				n.entries = append(n.entries, e)
				return n, true
			}
			token.recordCopy(n)
			entries := make([]tentry[K, V], len(n.entries)+1)
			copy(entries, n.entries)
			entries[len(n.entries)] = e
			return &tnode[K, V]{entries: entries, edit: token.stamp()}, true
		}
		branch := &tnode[K, V]{nodeMap: uint32(1) << frag(n.entries[0].hash, shift), kids: []*tnode[K, V]{n}, edit: token.stamp()}
		return branch.withTransient(e, shift, keep, token)
	}
	bit := uint32(1) << frag(e.hash, shift)
	if n.dataMap&bit != 0 {
		i := n.dataSlot(bit)
		old := n.entries[i]
		if old.hash == e.hash && old.key == e.key {
			if keep {
				return n, false
			}
			if token.owns(n.edit) {
				n.entries[i] = e
				return n, false
			}
			token.recordCopy(n)
			entries := tcloneEntries(n.entries)
			entries[i] = e
			return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: entries, kids: tcloneKids(n.kids), edit: token.stamp()}, false
		}
		sub := mergeTwo(old, e, shift+5, token.stamp())
		if token.owns(n.edit) {
			copy(n.entries[i:], n.entries[i+1:])
			var zero tentry[K, V]
			n.entries[len(n.entries)-1] = zero
			n.entries = n.entries[:len(n.entries)-1]
			ni := n.nodeSlot(bit)
			n.kids = append(n.kids, nil)
			copy(n.kids[ni+1:], n.kids[ni:])
			n.kids[ni] = sub
			n.dataMap &^= bit
			n.nodeMap |= bit
			return n, true
		}
		token.recordCopy(n)
		entries := tremoveEntry(n.entries, i)
		kids := tinsertKid(n.kids, n.nodeSlot(bit), sub)
		return &tnode[K, V]{dataMap: n.dataMap &^ bit, nodeMap: n.nodeMap | bit, entries: entries, kids: kids, edit: token.stamp()}, true
	}
	if n.nodeMap&bit != 0 {
		ni := n.nodeSlot(bit)
		kid, added := n.kids[ni].withTransient(e, shift+5, keep, token)
		if kid == n.kids[ni] {
			return n, added
		}
		if token.owns(n.edit) {
			n.kids[ni] = kid
			return n, added
		}
		token.recordCopy(n)
		kids := tcloneKids(n.kids)
		kids[ni] = kid
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: tcloneEntries(n.entries), kids: kids, edit: token.stamp()}, added
	}
	i := n.dataSlot(bit)
	if token.owns(n.edit) {
		var zero tentry[K, V]
		n.entries = append(n.entries, zero)
		copy(n.entries[i+1:], n.entries[i:])
		n.entries[i] = e
		n.dataMap |= bit
		return n, true
	}
	token.recordCopy(n)
	entries := tinsertEntry(n.entries, i, e)
	return &tnode[K, V]{dataMap: n.dataMap | bit, nodeMap: n.nodeMap, entries: entries, kids: tcloneKids(n.kids), edit: token.stamp()}, true
}

// modifyTransient updates `k`'s value in a single pass with copy-on-write
// scoped to `token`, returning `(n, false)` with zero allocations when `k` is absent.
func (n *tnode[K, V]) modifyTransient(fb *Fiber, k K, h int32, shift uint, f func(*Fiber, V) V, token *editToken) (*tnode[K, V], bool) {
	if n == nil {
		return nil, false
	}
	if n.isCollision() {
		if n.entries[0].hash != h {
			return n, false
		}
		for i := range n.entries {
			if n.entries[i].key != k {
				continue
			}
			nv := f(fb, n.entries[i].value)
			if token.owns(n.edit) {
				n.entries[i].value = nv
				return n, true
			}
			token.recordCopy(n)
			entries := tcloneEntries(n.entries)
			entries[i].value = nv
			return &tnode[K, V]{entries: entries, edit: token.stamp()}, true
		}
		return n, false
	}
	bit := uint32(1) << frag(h, shift)
	if n.dataMap&bit != 0 {
		i := n.dataSlot(bit)
		old := n.entries[i]
		if old.hash != h || old.key != k {
			return n, false
		}
		nv := f(fb, old.value)
		if token.owns(n.edit) {
			n.entries[i].value = nv
			return n, true
		}
		token.recordCopy(n)
		entries := tcloneEntries(n.entries)
		entries[i].value = nv
		kids := n.kids
		if tok := token.stamp(); tok != nil {
			kids = tcloneKids(n.kids)
		}
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: entries, kids: kids, edit: token.stamp()}, true
	}
	if n.nodeMap&bit == 0 {
		return n, false
	}
	ni := n.nodeSlot(bit)
	kid, found := n.kids[ni].modifyTransient(fb, k, h, shift+5, f, token)
	if !found {
		return n, false
	}
	if kid == n.kids[ni] {
		return n, true
	}
	if token.owns(n.edit) {
		n.kids[ni] = kid
		return n, true
	}
	token.recordCopy(n)
	kids := tcloneKids(n.kids)
	kids[ni] = kid
	entries := n.entries
	if tok := token.stamp(); tok != nil {
		entries = tcloneEntries(n.entries)
	}
	return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: entries, kids: kids, edit: token.stamp()}, true
}

// withoutTransient removes `k` with copy-on-write scoped to `token`.
func (n *tnode[K, V]) withoutTransient(k K, h int32, shift uint, token *editToken) (*tnode[K, V], bool) {
	if n == nil {
		return nil, false
	}
	if n.isCollision() {
		if n.entries[0].hash != h {
			return n, false
		}
		for i := range n.entries {
			if n.entries[i].key != k {
				continue
			}
			if token.owns(n.edit) {
				copy(n.entries[i:], n.entries[i+1:])
				var zero tentry[K, V]
				n.entries[len(n.entries)-1] = zero
				n.entries = n.entries[:len(n.entries)-1]
				if len(n.entries) == 1 {
					n.dataMap = uint32(1) << frag(n.entries[0].hash, shift)
				}
				return n, true
			}
			token.recordCopy(n)
			entries := tremoveEntry(n.entries, i)
			if len(entries) == 1 {
				return &tnode[K, V]{dataMap: uint32(1) << frag(entries[0].hash, shift), entries: entries, edit: token.stamp()}, true
			}
			return &tnode[K, V]{entries: entries, edit: token.stamp()}, true
		}
		return n, false
	}
	bit := uint32(1) << frag(h, shift)
	if n.dataMap&bit != 0 {
		i := n.dataSlot(bit)
		old := n.entries[i]
		if old.hash != h || old.key != k {
			return n, false
		}
		if len(n.entries) == 1 && len(n.kids) == 0 {
			return nil, true
		}
		if token.owns(n.edit) {
			copy(n.entries[i:], n.entries[i+1:])
			var zero tentry[K, V]
			n.entries[len(n.entries)-1] = zero
			n.entries = n.entries[:len(n.entries)-1]
			n.dataMap &^= bit
			return n, true
		}
		token.recordCopy(n)
		entries := tremoveEntry(n.entries, i)
		return &tnode[K, V]{dataMap: n.dataMap &^ bit, nodeMap: n.nodeMap, entries: entries, kids: tcloneKids(n.kids), edit: token.stamp()}, true
	}
	if n.nodeMap&bit == 0 {
		return n, false
	}
	ni := n.nodeSlot(bit)
	kid, removed := n.kids[ni].withoutTransient(k, h, shift+5, token)
	if !removed {
		return n, false
	}
	if kid == nil {
		if len(n.entries) == 0 && len(n.kids) == 1 {
			return nil, true
		}
		if token.owns(n.edit) {
			copy(n.kids[ni:], n.kids[ni+1:])
			n.kids[len(n.kids)-1] = nil
			n.kids = n.kids[:len(n.kids)-1]
			n.nodeMap &^= bit
			return n, true
		}
		token.recordCopy(n)
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap &^ bit, entries: tcloneEntries(n.entries), kids: tremoveKid(n.kids, ni), edit: token.stamp()}, true
	}
	if kid.isSingleEntry() {
		promoted := kid.entries[0]
		if len(n.entries) == 0 && len(n.kids) == 1 {
			if token.owns(n.edit) {
				n.dataMap = bit
				n.nodeMap = 0
				n.kids[0] = nil
				n.kids = n.kids[:0]
				n.entries = append(n.entries[:0], promoted)
				return n, true
			}
			token.recordCopy(n)
			return &tnode[K, V]{dataMap: bit, entries: []tentry[K, V]{promoted}, edit: token.stamp()}, true
		}
		if token.owns(n.edit) {
			copy(n.kids[ni:], n.kids[ni+1:])
			n.kids[len(n.kids)-1] = nil
			n.kids = n.kids[:len(n.kids)-1]
			n.nodeMap &^= bit
			di := n.dataSlot(bit)
			var zero tentry[K, V]
			n.entries = append(n.entries, zero)
			copy(n.entries[di+1:], n.entries[di:])
			n.entries[di] = promoted
			n.dataMap |= bit
			return n, true
		}
		token.recordCopy(n)
		entries := tinsertEntry(n.entries, n.dataSlot(bit), promoted)
		kids := tremoveKid(n.kids, ni)
		return &tnode[K, V]{dataMap: n.dataMap | bit, nodeMap: n.nodeMap &^ bit, entries: entries, kids: kids, edit: token.stamp()}, true
	}
	if kid == n.kids[ni] {
		return n, true
	}
	if token.owns(n.edit) {
		n.kids[ni] = kid
		return n, true
	}
	token.recordCopy(n)
	kids := tcloneKids(n.kids)
	kids[ni] = kid
	return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: tcloneEntries(n.entries), kids: kids, edit: token.stamp()}, true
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
