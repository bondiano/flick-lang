package flickrt

import "math/bits"

// A persistent hash array mapped trie, walked as the one of the JS target
// is: a branch has its children by five bits of the hash, from the lowest,
// in order of those bits; a leaf has the entries of one hash, in insertion
// order. A leaf sits as high as its hash differs from the others', so a
// lookup reads a few nodes and a change copies only them.

// editToken identifies a single transient session; persistent nodes have edit == nil.
// Ending a session marks done = true in O(1) so every node stamped with this
// token is treated as shared and immutable by any subsequent session.
type editToken struct {
	done   bool
	onCopy func(any) // optional test hook called when a shared node is copied
}

// transientCopyHook is nil in production; unit tests may set it sequentially
// to count shared-node copies during bulk transient operations.
var transientCopyHook func(any)

func newEditToken() *editToken {
	return &editToken{onCopy: transientCopyHook}
}

func (tok *editToken) owns(edit *editToken) bool {
	return tok != nil && !tok.done && edit == tok
}

func (tok *editToken) stamp() *editToken {
	if tok == nil || tok.done {
		return nil
	}
	return tok
}

func (tok *editToken) recordCopy(node any) {
	if tok != nil && tok.onCopy != nil {
		tok.onCopy(node)
	}
}

func (tok *editToken) finish() {
	if tok != nil {
		tok.done = true
	}
}

// hnode is packed to 64 bytes (same Go malloc size class as without `edit`)
// with pointer-bearing fields first to minimize GC scan prefix.
type hnode struct {
	edit   *editToken
	kids   []*hnode
	leaf   []entry // the entries of a leaf, all of hash `hash`; nil for a branch
	bitmap uint32
	hash   int32
}

func (n *hnode) isLeaf() bool { return n.leaf != nil }

func frag(h int32, shift uint) uint32 { return uint32(h) >> shift & 31 }

// slot is where the child of fragment `f` is among a branch's children.
func (n *hnode) slot(f uint32) int { return bits.OnesCount32(n.bitmap & (1<<f - 1)) }

func (n *hnode) find(fb *Fiber, w *Witness, k Value, h int32, shift uint) (entry, bool) {
	for n != nil {
		if n.isLeaf() {
			if n.hash == h {
				for _, e := range n.leaf {
					if w.equal(fb, k, e.key) {
						return e, true
					}
				}
			}
			return entry{}, false
		}
		f := frag(h, shift)
		if n.bitmap&(1<<f) == 0 {
			return entry{}, false
		}
		n, shift = n.kids[n.slot(f)], shift+5
	}
	return entry{}, false
}

// with puts `e` in the node persistently: a key equal to one there replaces it
// in its place, or with `keep` leaves it. It gives the node, the same one when
// nothing changed, and whether the key was new. Without a witness the key
// is known to be new.
func (n *hnode) with(fb *Fiber, w *Witness, e entry, shift uint, keep bool) (*hnode, bool) {
	switch {
	case n == nil:
		return &hnode{leaf: []entry{e}, hash: e.hash}, true
	case n.isLeaf() && n.hash == e.hash:
		for i, old := range n.leaf {
			if w == nil || !w.equal(fb, e.key, old.key) {
				continue
			}
			if keep {
				return n, false
			}
			leaf := append([]entry(nil), n.leaf...)
			leaf[i] = e
			return &hnode{leaf: leaf, hash: n.hash}, false
		}
		return &hnode{leaf: append(append(make([]entry, 0, len(n.leaf)+1), n.leaf...), e), hash: n.hash}, true
	case n.isLeaf():
		// another hash where a leaf is: a branch over both
		branch := &hnode{bitmap: 1 << frag(n.hash, shift), kids: []*hnode{n}}
		return branch.with(fb, w, e, shift, keep)
	}
	f := frag(e.hash, shift)
	i := n.slot(f)
	if n.bitmap&(1<<f) == 0 {
		kids := make([]*hnode, 0, len(n.kids)+1)
		kids = append(append(append(kids, n.kids[:i]...), &hnode{leaf: []entry{e}, hash: e.hash}), n.kids[i:]...)
		return &hnode{bitmap: n.bitmap | 1<<f, kids: kids}, true
	}
	kid, added := n.kids[i].with(fb, w, e, shift+5, keep)
	if kid == n.kids[i] {
		return n, false
	}
	kids := append([]*hnode(nil), n.kids...)
	kids[i] = kid
	return &hnode{bitmap: n.bitmap, kids: kids}, added
}

// withTransient inserts `e` with copy-on-write scoped to `token`: nodes created
// during the active session (`token.owns(n.edit)`) mutate in place while nodes
// shared with earlier tables stay untouched and are copied at most once.
func (n *hnode) withTransient(fb *Fiber, w *Witness, e entry, shift uint, keep bool, token *editToken) (*hnode, bool) {
	switch {
	case n == nil:
		return &hnode{leaf: []entry{e}, hash: e.hash, edit: token.stamp()}, true
	case n.isLeaf() && n.hash == e.hash:
		for i, old := range n.leaf {
			if w == nil || !w.equal(fb, e.key, old.key) {
				continue
			}
			if keep {
				return n, false
			}
			if token.owns(n.edit) {
				n.leaf[i] = e
				return n, false
			}
			token.recordCopy(n)
			leaf := append([]entry(nil), n.leaf...)
			leaf[i] = e
			return &hnode{leaf: leaf, hash: n.hash, edit: token.stamp()}, false
		}
		if token.owns(n.edit) {
			n.leaf = append(n.leaf, e)
			return n, true
		}
		token.recordCopy(n)
		leaf := make([]entry, len(n.leaf)+1)
		copy(leaf, n.leaf)
		leaf[len(n.leaf)] = e
		return &hnode{leaf: leaf, hash: n.hash, edit: token.stamp()}, true
	case n.isLeaf():
		branch := &hnode{bitmap: 1 << frag(n.hash, shift), kids: []*hnode{n}, edit: token.stamp()}
		return branch.withTransient(fb, w, e, shift, keep, token)
	}
	f := frag(e.hash, shift)
	i := n.slot(f)
	if n.bitmap&(1<<f) == 0 {
		leaf := &hnode{leaf: []entry{e}, hash: e.hash, edit: token.stamp()}
		if token.owns(n.edit) {
			n.kids = append(n.kids, nil)
			copy(n.kids[i+1:], n.kids[i:])
			n.kids[i] = leaf
			n.bitmap |= 1 << f
			return n, true
		}
		token.recordCopy(n)
		kids := make([]*hnode, len(n.kids)+1)
		copy(kids, n.kids[:i])
		kids[i] = leaf
		copy(kids[i+1:], n.kids[i:])
		return &hnode{bitmap: n.bitmap | 1<<f, kids: kids, edit: token.stamp()}, true
	}
	kid, added := n.kids[i].withTransient(fb, w, e, shift+5, keep, token)
	if kid == n.kids[i] {
		return n, added
	}
	if token.owns(n.edit) {
		n.kids[i] = kid
		return n, added
	}
	token.recordCopy(n)
	kids := append([]*hnode(nil), n.kids...)
	kids[i] = kid
	return &hnode{bitmap: n.bitmap, kids: kids, edit: token.stamp()}, added
}

// modifyTransient updates `k`'s value in a single pass with copy-on-write
// scoped to `token`, returning `(n, false)` with zero allocations when `k` is absent.
// When `token == nil` (or finished), behaves identically to persistent copy-on-write.
func (n *hnode) modifyTransient(fb *Fiber, w *Witness, k Value, h int32, shift uint, f func(*Fiber, Value) Value, token *editToken) (*hnode, bool) {
	if n == nil {
		return nil, false
	}
	if n.isLeaf() {
		if n.hash != h {
			return n, false
		}
		for i, e := range n.leaf {
			if !w.equal(fb, k, e.key) {
				continue
			}
			nv := f(fb, e.value)
			if token.owns(n.edit) {
				n.leaf[i].value = nv
				return n, true
			}
			token.recordCopy(n)
			leaf := append([]entry(nil), n.leaf...)
			leaf[i].value = nv
			return &hnode{leaf: leaf, hash: n.hash, edit: token.stamp()}, true
		}
		return n, false
	}
	f0 := frag(h, shift)
	if n.bitmap&(1<<f0) == 0 {
		return n, false
	}
	i := n.slot(f0)
	kid, found := n.kids[i].modifyTransient(fb, w, k, h, shift+5, f, token)
	if !found {
		return n, false
	}
	if kid == n.kids[i] {
		return n, true
	}
	if token.owns(n.edit) {
		n.kids[i] = kid
		return n, true
	}
	token.recordCopy(n)
	kids := append([]*hnode(nil), n.kids...)
	kids[i] = kid
	return &hnode{bitmap: n.bitmap, kids: kids, edit: token.stamp()}, true
}

// withoutTransient removes `k` with copy-on-write scoped to `token`.
func (n *hnode) withoutTransient(fb *Fiber, w *Witness, k Value, h int32, shift uint, token *editToken) (*hnode, bool) {
	if n == nil {
		return nil, false
	}
	if n.isLeaf() {
		if n.hash != h {
			return n, false
		}
		for i, e := range n.leaf {
			if !w.equal(fb, k, e.key) {
				continue
			}
			if len(n.leaf) == 1 {
				return nil, true
			}
			if token.owns(n.edit) {
				copy(n.leaf[i:], n.leaf[i+1:])
				n.leaf[len(n.leaf)-1] = entry{}
				n.leaf = n.leaf[:len(n.leaf)-1]
				return n, true
			}
			token.recordCopy(n)
			leaf := append(append(make([]entry, 0, len(n.leaf)-1), n.leaf[:i]...), n.leaf[i+1:]...)
			return &hnode{leaf: leaf, hash: n.hash, edit: token.stamp()}, true
		}
		return n, false
	}
	f := frag(h, shift)
	if n.bitmap&(1<<f) == 0 {
		return n, false
	}
	i := n.slot(f)
	kid, removed := n.kids[i].withoutTransient(fb, w, k, h, shift+5, token)
	if !removed {
		return n, false
	}
	if kid != nil {
		if kid == n.kids[i] {
			return n, true
		}
		if token.owns(n.edit) {
			n.kids[i] = kid
			return n, true
		}
		token.recordCopy(n)
		kids := append([]*hnode(nil), n.kids...)
		kids[i] = kid
		return &hnode{bitmap: n.bitmap, kids: kids, edit: token.stamp()}, true
	}
	if token.owns(n.edit) {
		copy(n.kids[i:], n.kids[i+1:])
		n.kids[len(n.kids)-1] = nil
		n.kids = n.kids[:len(n.kids)-1]
		n.bitmap &^= 1 << f
		switch {
		case len(n.kids) == 0:
			return nil, true
		case len(n.kids) == 1 && n.kids[0].isLeaf():
			return n.kids[0], true
		}
		return n, true
	}
	switch {
	case len(n.kids) == 1:
		return nil, true
	case len(n.kids) == 2:
		other := n.kids[1-i]
		if other.isLeaf() {
			return other, true
		}
	}
	token.recordCopy(n)
	kids := append(append(make([]*hnode, 0, len(n.kids)-1), n.kids[:i]...), n.kids[i+1:]...)
	return &hnode{bitmap: n.bitmap &^ (1 << f), kids: kids, edit: token.stamp()}, true
}

// without is the node without the key, the same one when it lacks it,
// and whether it had it.
func (n *hnode) without(fb *Fiber, w *Witness, k Value, h int32, shift uint) (*hnode, bool) {
	if n == nil {
		return nil, false
	}
	if n.isLeaf() {
		if n.hash != h {
			return n, false
		}
		for i, e := range n.leaf {
			if w.equal(fb, k, e.key) {
				if len(n.leaf) == 1 {
					return nil, true
				}
				leaf := append(append(make([]entry, 0, len(n.leaf)-1), n.leaf[:i]...), n.leaf[i+1:]...)
				return &hnode{leaf: leaf, hash: n.hash}, true
			}
		}
		return n, false
	}
	f := frag(h, shift)
	if n.bitmap&(1<<f) == 0 {
		return n, false
	}
	i := n.slot(f)
	kid, removed := n.kids[i].without(fb, w, k, h, shift+5)
	if !removed {
		return n, false
	}
	if kid != nil {
		kids := append([]*hnode(nil), n.kids...)
		kids[i] = kid
		return &hnode{bitmap: n.bitmap, kids: kids}, true
	}
	kids := append(append(make([]*hnode, 0, len(n.kids)-1), n.kids[:i]...), n.kids[i+1:]...)
	switch {
	case len(kids) == 0:
		return nil, true
	case len(kids) == 1 && kids[0].isLeaf():
		// a leaf alone in a branch takes its place, as when it was put
		return kids[0], true
	}
	return &hnode{bitmap: n.bitmap &^ (1 << f), kids: kids}, true
}

// each gives the entries in walk order, until `f` says to stop.
func (n *hnode) each(f func(entry) bool) bool {
	if n == nil {
		return true
	}
	if n.isLeaf() {
		for _, e := range n.leaf {
			if !f(e) {
				return false
			}
		}
		return true
	}
	for _, kid := range n.kids {
		if !kid.each(f) {
			return false
		}
	}
	return true
}
