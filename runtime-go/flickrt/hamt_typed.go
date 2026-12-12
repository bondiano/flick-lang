package flickrt

import "math/bits"

// CHAMP (Compressed Hash-Array Mapped Prefix-tree) generic HAMT nodes for
// statically known Go-comparable keys `K` and typed values `V`.
//
// Each branch stores inline leaf entries in `entries` (indexed by `dataMap`)
// and child sub-tries in `kids` (indexed by `nodeMap`), with `dataMap & nodeMap == 0`.
// A true 32-bit hash-collision node has `dataMap == 0 && nodeMap == 0` and
// holds `>= 2` entries with identical hash in insertion order.
//
// Every `tnode` is 64 bytes independent of `K`/`V`, eliminates separate leaf
// node allocations, cuts average depth by one level, and preserves exact
// low-bits-first HAMT walk order.

type tentry[K comparable, V any] struct {
	key   K
	value V
	hash  int32
}

type tnode[K comparable, V any] struct {
	dataMap uint32
	nodeMap uint32
	edit    *editToken
	entries []tentry[K, V]
	kids    []*tnode[K, V]
}

func (n *tnode[K, V]) isCollision() bool { return n.dataMap == 0 && n.nodeMap == 0 }

func (n *tnode[K, V]) isSingleEntry() bool {
	return len(n.kids) == 0 && len(n.entries) == 1
}

func (n *tnode[K, V]) dataSlot(bit uint32) int { return bits.OnesCount32(n.dataMap & (bit - 1)) }
func (n *tnode[K, V]) nodeSlot(bit uint32) int { return bits.OnesCount32(n.nodeMap & (bit - 1)) }

func tcloneEntries[K comparable, V any](src []tentry[K, V]) []tentry[K, V] {
	if len(src) == 0 {
		return nil
	}
	dst := make([]tentry[K, V], len(src))
	copy(dst, src)
	return dst
}

func tcloneKids[K comparable, V any](src []*tnode[K, V]) []*tnode[K, V] {
	if len(src) == 0 {
		return nil
	}
	dst := make([]*tnode[K, V], len(src))
	copy(dst, src)
	return dst
}

func tinsertEntry[K comparable, V any](src []tentry[K, V], i int, e tentry[K, V]) []tentry[K, V] {
	dst := make([]tentry[K, V], len(src)+1)
	copy(dst, src[:i])
	dst[i] = e
	copy(dst[i+1:], src[i:])
	return dst
}

func tremoveEntry[K comparable, V any](src []tentry[K, V], i int) []tentry[K, V] {
	if len(src) == 1 {
		return nil
	}
	dst := make([]tentry[K, V], len(src)-1)
	copy(dst, src[:i])
	copy(dst[i:], src[i+1:])
	return dst
}

func tinsertKid[K comparable, V any](src []*tnode[K, V], i int, k *tnode[K, V]) []*tnode[K, V] {
	dst := make([]*tnode[K, V], len(src)+1)
	copy(dst, src[:i])
	dst[i] = k
	copy(dst[i+1:], src[i:])
	return dst
}

func tremoveKid[K comparable, V any](src []*tnode[K, V], i int) []*tnode[K, V] {
	if len(src) == 1 {
		return nil
	}
	dst := make([]*tnode[K, V], len(src)-1)
	copy(dst, src[:i])
	copy(dst[i:], src[i+1:])
	return dst
}

func mergeTwo[K comparable, V any](e1, e2 tentry[K, V], shift uint, token *editToken) *tnode[K, V] {
	if e1.hash == e2.hash {
		return &tnode[K, V]{entries: []tentry[K, V]{e1, e2}, edit: token}
	}
	f1 := frag(e1.hash, shift)
	f2 := frag(e2.hash, shift)
	if f1 != f2 {
		b1, b2 := uint32(1)<<f1, uint32(1)<<f2
		var entries []tentry[K, V]
		if f1 < f2 {
			entries = []tentry[K, V]{e1, e2}
		} else {
			entries = []tentry[K, V]{e2, e1}
		}
		return &tnode[K, V]{dataMap: b1 | b2, entries: entries, edit: token}
	}
	sub := mergeTwo(e1, e2, shift+5, token)
	return &tnode[K, V]{nodeMap: uint32(1) << f1, kids: []*tnode[K, V]{sub}, edit: token}
}

func (n *tnode[K, V]) find(k K, h int32) (V, bool) {
	var zero V
	var shift uint
	for n != nil {
		if n.isCollision() {
			if n.entries[0].hash != h {
				return zero, false
			}
			for i := range n.entries {
				if n.entries[i].key == k {
					return n.entries[i].value, true
				}
			}
			return zero, false
		}
		bit := uint32(1) << frag(h, shift)
		if n.dataMap&bit != 0 {
			e := n.entries[n.dataSlot(bit)]
			if e.hash == h && e.key == k {
				return e.value, true
			}
			return zero, false
		}
		if n.nodeMap&bit == 0 {
			return zero, false
		}
		n = n.kids[n.nodeSlot(bit)]
		shift += 5
	}
	return zero, false
}

// with inserts `e` persistently; `keep` retains an existing key unchanged.
func (n *tnode[K, V]) with(e tentry[K, V], shift uint, keep bool) (*tnode[K, V], bool) {
	if n == nil {
		return &tnode[K, V]{dataMap: uint32(1) << frag(e.hash, shift), entries: []tentry[K, V]{e}}, true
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
				entries := tcloneEntries(n.entries)
				entries[i] = e
				return &tnode[K, V]{entries: entries}, false
			}
			entries := make([]tentry[K, V], len(n.entries)+1)
			copy(entries, n.entries)
			entries[len(n.entries)] = e
			return &tnode[K, V]{entries: entries}, true
		}
		branch := &tnode[K, V]{nodeMap: uint32(1) << frag(n.entries[0].hash, shift), kids: []*tnode[K, V]{n}}
		return branch.with(e, shift, keep)
	}
	bit := uint32(1) << frag(e.hash, shift)
	if n.dataMap&bit != 0 {
		i := n.dataSlot(bit)
		old := n.entries[i]
		if old.hash == e.hash && old.key == e.key {
			if keep {
				return n, false
			}
			entries := tcloneEntries(n.entries)
			entries[i] = e
			return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: entries, kids: n.kids}, false
		}
		sub := mergeTwo(old, e, shift+5, nil)
		entries := tremoveEntry(n.entries, i)
		kids := tinsertKid(n.kids, n.nodeSlot(bit), sub)
		return &tnode[K, V]{dataMap: n.dataMap &^ bit, nodeMap: n.nodeMap | bit, entries: entries, kids: kids}, true
	}
	if n.nodeMap&bit != 0 {
		ni := n.nodeSlot(bit)
		kid, added := n.kids[ni].with(e, shift+5, keep)
		if kid == n.kids[ni] {
			return n, false
		}
		kids := tcloneKids(n.kids)
		kids[ni] = kid
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: n.entries, kids: kids}, added
	}
	entries := tinsertEntry(n.entries, n.dataSlot(bit), e)
	return &tnode[K, V]{dataMap: n.dataMap | bit, nodeMap: n.nodeMap, entries: entries, kids: n.kids}, true
}

// withMut inserts `e` into a freshly-owned trie built from scratch.
func (n *tnode[K, V]) withMut(e tentry[K, V], shift uint, keep bool) (*tnode[K, V], bool) {
	if n == nil {
		return &tnode[K, V]{dataMap: uint32(1) << frag(e.hash, shift), entries: []tentry[K, V]{e}}, true
	}
	if n.isCollision() {
		if n.entries[0].hash == e.hash {
			for i := range n.entries {
				if n.entries[i].key != e.key {
					continue
				}
				if !keep {
					n.entries[i] = e
				}
				return n, false
			}
			n.entries = append(n.entries, e)
			return n, true
		}
		branch := &tnode[K, V]{nodeMap: uint32(1) << frag(n.entries[0].hash, shift), kids: []*tnode[K, V]{n}}
		return branch.withMut(e, shift, keep)
	}
	bit := uint32(1) << frag(e.hash, shift)
	if n.dataMap&bit != 0 {
		i := n.dataSlot(bit)
		old := n.entries[i]
		if old.hash == e.hash && old.key == e.key {
			if !keep {
				n.entries[i] = e
			}
			return n, false
		}
		sub := mergeTwo(old, e, shift+5, nil)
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
	if n.nodeMap&bit != 0 {
		ni := n.nodeSlot(bit)
		kid, added := n.kids[ni].withMut(e, shift+5, keep)
		n.kids[ni] = kid
		return n, added
	}
	i := n.dataSlot(bit)
	var zero tentry[K, V]
	n.entries = append(n.entries, zero)
	copy(n.entries[i+1:], n.entries[i:])
	n.entries[i] = e
	n.dataMap |= bit
	return n, true
}

// withTransient inserts `e` with copy-on-write scoped to `token`.
// Every node with `n.edit == token` owns its `entries` and `kids` slices exclusively.
func (n *tnode[K, V]) withTransient(e tentry[K, V], shift uint, keep bool, token *editToken) (*tnode[K, V], bool) {
	if n == nil {
		return &tnode[K, V]{dataMap: uint32(1) << frag(e.hash, shift), entries: []tentry[K, V]{e}, edit: token}, true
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
				if n.edit == token {
					n.entries[i] = e
					return n, false
				}
				entries := tcloneEntries(n.entries)
				entries[i] = e
				return &tnode[K, V]{entries: entries, edit: token}, false
			}
			if n.edit == token {
				n.entries = append(n.entries, e)
				return n, true
			}
			entries := make([]tentry[K, V], len(n.entries)+1)
			copy(entries, n.entries)
			entries[len(n.entries)] = e
			return &tnode[K, V]{entries: entries, edit: token}, true
		}
		branch := &tnode[K, V]{nodeMap: uint32(1) << frag(n.entries[0].hash, shift), kids: []*tnode[K, V]{n}, edit: token}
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
			if n.edit == token {
				n.entries[i] = e
				return n, false
			}
			entries := tcloneEntries(n.entries)
			entries[i] = e
			return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: entries, kids: tcloneKids(n.kids), edit: token}, false
		}
		sub := mergeTwo(old, e, shift+5, token)
		if n.edit == token {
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
		entries := tremoveEntry(n.entries, i)
		kids := tinsertKid(n.kids, n.nodeSlot(bit), sub)
		return &tnode[K, V]{dataMap: n.dataMap &^ bit, nodeMap: n.nodeMap | bit, entries: entries, kids: kids, edit: token}, true
	}
	if n.nodeMap&bit != 0 {
		ni := n.nodeSlot(bit)
		kid, added := n.kids[ni].withTransient(e, shift+5, keep, token)
		if kid == n.kids[ni] {
			return n, added
		}
		if n.edit == token {
			n.kids[ni] = kid
			return n, added
		}
		kids := tcloneKids(n.kids)
		kids[ni] = kid
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: tcloneEntries(n.entries), kids: kids, edit: token}, added
	}
	i := n.dataSlot(bit)
	if n.edit == token {
		var zero tentry[K, V]
		n.entries = append(n.entries, zero)
		copy(n.entries[i+1:], n.entries[i:])
		n.entries[i] = e
		n.dataMap |= bit
		return n, true
	}
	entries := tinsertEntry(n.entries, i, e)
	return &tnode[K, V]{dataMap: n.dataMap | bit, nodeMap: n.nodeMap, entries: entries, kids: tcloneKids(n.kids), edit: token}, true
}

// modify updates `k`'s value in a single persistent pass, returning `(n, false)`
// with zero allocations when `k` is absent.
func (n *tnode[K, V]) modify(fb *Fiber, k K, h int32, shift uint, f func(*Fiber, V) V) (*tnode[K, V], bool) {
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
			entries := tcloneEntries(n.entries)
			entries[i].value = nv
			return &tnode[K, V]{entries: entries}, true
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
		entries := tcloneEntries(n.entries)
		entries[i].value = nv
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: entries, kids: n.kids}, true
	}
	if n.nodeMap&bit == 0 {
		return n, false
	}
	ni := n.nodeSlot(bit)
	kid, found := n.kids[ni].modify(fb, k, h, shift+5, f)
	if !found {
		return n, false
	}
	kids := tcloneKids(n.kids)
	kids[ni] = kid
	return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: n.entries, kids: kids}, true
}

// without removes `k` persistently, returning `(n, false)` when absent.
func (n *tnode[K, V]) without(k K, h int32, shift uint) (*tnode[K, V], bool) {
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
			entries := tremoveEntry(n.entries, i)
			if len(entries) == 1 {
				return &tnode[K, V]{dataMap: uint32(1) << frag(entries[0].hash, shift), entries: entries}, true
			}
			return &tnode[K, V]{entries: entries}, true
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
		entries := tremoveEntry(n.entries, i)
		return &tnode[K, V]{dataMap: n.dataMap &^ bit, nodeMap: n.nodeMap, entries: entries, kids: n.kids}, true
	}
	if n.nodeMap&bit == 0 {
		return n, false
	}
	ni := n.nodeSlot(bit)
	kid, removed := n.kids[ni].without(k, h, shift+5)
	if !removed {
		return n, false
	}
	if kid == nil {
		if len(n.entries) == 0 && len(n.kids) == 1 {
			return nil, true
		}
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap &^ bit, entries: n.entries, kids: tremoveKid(n.kids, ni)}, true
	}
	if kid.isSingleEntry() {
		promoted := kid.entries[0]
		if len(n.entries) == 0 && len(n.kids) == 1 {
			return &tnode[K, V]{dataMap: bit, entries: []tentry[K, V]{promoted}}, true
		}
		entries := tinsertEntry(n.entries, n.dataSlot(bit), promoted)
		kids := tremoveKid(n.kids, ni)
		return &tnode[K, V]{dataMap: n.dataMap | bit, nodeMap: n.nodeMap &^ bit, entries: entries, kids: kids}, true
	}
	kids := tcloneKids(n.kids)
	kids[ni] = kid
	return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: n.entries, kids: kids}, true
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
			if n.edit == token {
				copy(n.entries[i:], n.entries[i+1:])
				var zero tentry[K, V]
				n.entries[len(n.entries)-1] = zero
				n.entries = n.entries[:len(n.entries)-1]
				if len(n.entries) == 1 {
					n.dataMap = uint32(1) << frag(n.entries[0].hash, shift)
				}
				return n, true
			}
			entries := tremoveEntry(n.entries, i)
			if len(entries) == 1 {
				return &tnode[K, V]{dataMap: uint32(1) << frag(entries[0].hash, shift), entries: entries, edit: token}, true
			}
			return &tnode[K, V]{entries: entries, edit: token}, true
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
		if n.edit == token {
			copy(n.entries[i:], n.entries[i+1:])
			var zero tentry[K, V]
			n.entries[len(n.entries)-1] = zero
			n.entries = n.entries[:len(n.entries)-1]
			n.dataMap &^= bit
			return n, true
		}
		entries := tremoveEntry(n.entries, i)
		return &tnode[K, V]{dataMap: n.dataMap &^ bit, nodeMap: n.nodeMap, entries: entries, kids: tcloneKids(n.kids), edit: token}, true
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
		if n.edit == token {
			copy(n.kids[ni:], n.kids[ni+1:])
			n.kids[len(n.kids)-1] = nil
			n.kids = n.kids[:len(n.kids)-1]
			n.nodeMap &^= bit
			return n, true
		}
		return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap &^ bit, entries: tcloneEntries(n.entries), kids: tremoveKid(n.kids, ni), edit: token}, true
	}
	if kid.isSingleEntry() {
		promoted := kid.entries[0]
		if len(n.entries) == 0 && len(n.kids) == 1 {
			if n.edit == token {
				n.dataMap = bit
				n.nodeMap = 0
				n.kids[0] = nil
				n.kids = n.kids[:0]
				n.entries = append(n.entries[:0], promoted)
				return n, true
			}
			return &tnode[K, V]{dataMap: bit, entries: []tentry[K, V]{promoted}, edit: token}, true
		}
		if n.edit == token {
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
		entries := tinsertEntry(n.entries, n.dataSlot(bit), promoted)
		kids := tremoveKid(n.kids, ni)
		return &tnode[K, V]{dataMap: n.dataMap | bit, nodeMap: n.nodeMap &^ bit, entries: entries, kids: kids, edit: token}, true
	}
	if n.edit == token {
		n.kids[ni] = kid
		return n, true
	}
	kids := tcloneKids(n.kids)
	kids[ni] = kid
	return &tnode[K, V]{dataMap: n.dataMap, nodeMap: n.nodeMap, entries: tcloneEntries(n.entries), kids: kids, edit: token}, true
}

// each walks entries in exact low-bits-first HAMT walk order until `f` returns false.
func (n *tnode[K, V]) each(f func(K, V, int32) bool) bool {
	if n == nil {
		return true
	}
	if n.isCollision() {
		for i := range n.entries {
			e := n.entries[i]
			if !f(e.key, e.value, e.hash) {
				return false
			}
		}
		return true
	}
	mask := n.dataMap | n.nodeMap
	di, ki := 0, 0
	for mask != 0 {
		bit := mask & -mask
		mask &^= bit
		if n.dataMap&bit != 0 {
			e := n.entries[di]
			di++
			if !f(e.key, e.value, e.hash) {
				return false
			}
		} else {
			if !n.kids[ki].each(f) {
				return false
			}
			ki++
		}
	}
	return true
}

// tnodeReduce folds entries in HAMT walk order without allocating a closure.
func tnodeReduce[K comparable, V any, A any](n *tnode[K, V], fb *Fiber, acc A, f func(*Fiber, A, V, K) A) A {
	if n == nil {
		return acc
	}
	if n.isCollision() {
		for i := range n.entries {
			e := n.entries[i]
			acc = f(fb, acc, e.value, e.key)
		}
		return acc
	}
	mask := n.dataMap | n.nodeMap
	di, ki := 0, 0
	for mask != 0 {
		bit := mask & -mask
		mask &^= bit
		if n.dataMap&bit != 0 {
			e := n.entries[di]
			di++
			acc = f(fb, acc, e.value, e.key)
		} else {
			acc = tnodeReduce(n.kids[ki], fb, acc, f)
			ki++
		}
	}
	return acc
}

// kept builds a new owned trie with the entries `keep` retains, in walk order.
func (n *tnode[K, V]) kept(keep func(K, V, int32) bool) (*tnode[K, V], int32) {
	var out *tnode[K, V]
	var count int32
	n.each(func(k K, v V, h int32) bool {
		if keep(k, v, h) {
			out, _ = out.withMut(tentry[K, V]{key: k, value: v, hash: h}, 0, false)
			count++
		}
		return true
	})
	return out, count
}
