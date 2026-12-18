package flickrt

// Chunked slab allocation for typedSession[K, V].
//
// Each transient session carves newly allocated tnodes and their entries/kids
// backing slices from geometrically growing chunks capped at 2048/4096 elements.
// Every slice carved from entrySlab or kidSlab uses a 3-index slice expression
// (`slab[i : i+n : i+reserve]`) so subsequent in-place appends cannot overwrite
// adjacent nodes' slices while still growing without per-node heap allocations.

const (
	typedNodeSlabInit  = 64
	typedNodeSlabMax   = 2048
	typedEntrySlabInit = 128
	typedEntrySlabMax  = 4096
	typedKidSlabInit   = 64
	typedKidSlabMax    = 2048
)

func nextSlabCap(n int) int {
	switch {
	case n <= 4:
		return 4
	case n <= 8:
		return 8
	case n <= 16:
		return 16
	case n <= 32:
		return 32
	default:
		c := 64
		for c < n {
			c <<= 1
		}
		return c
	}
}

func (s *typedSession[K, V]) allocNode(
	dataMap, nodeMap uint32,
	entries []tentry[K, V],
	kids []*tnode[K, V],
) *tnode[K, V] {
	if len(s.nodeSlab) == 0 {
		sz := s.nodeChunk
		if sz == 0 {
			sz = typedNodeSlabInit
		} else if sz < typedNodeSlabMax {
			sz <<= 1
			if sz > typedNodeSlabMax {
				sz = typedNodeSlabMax
			}
		}
		s.nodeChunk = sz
		s.nodeSlab = make([]tnode[K, V], sz)
	}
	n := &s.nodeSlab[0]
	s.nodeSlab = s.nodeSlab[1:]
	n.edit = s.token.stamp()
	n.entries = entries
	n.kids = kids
	n.dataMap = dataMap
	n.nodeMap = nodeMap
	return n
}

func (s *typedSession[K, V]) allocEntries(n, reserve int) []tentry[K, V] {
	if reserve < n {
		reserve = n
	}
	if reserve == 0 {
		return nil
	}
	if reserve > typedEntrySlabMax {
		return make([]tentry[K, V], n, reserve)
	}
	if len(s.entrySlab) < reserve {
		sz := s.entryChunk
		if sz == 0 {
			sz = typedEntrySlabInit
		} else if sz < typedEntrySlabMax {
			sz <<= 1
			if sz > typedEntrySlabMax {
				sz = typedEntrySlabMax
			}
		}
		if sz < reserve {
			sz = reserve
		}
		s.entryChunk = sz
		s.entrySlab = make([]tentry[K, V], sz)
	}
	out := s.entrySlab[0:n:reserve]
	s.entrySlab = s.entrySlab[reserve:]
	return out
}

func (s *typedSession[K, V]) allocKids(n, reserve int) []*tnode[K, V] {
	if reserve < n {
		reserve = n
	}
	if reserve == 0 {
		return nil
	}
	if reserve > typedKidSlabMax {
		return make([]*tnode[K, V], n, reserve)
	}
	if len(s.kidSlab) < reserve {
		sz := s.kidChunk
		if sz == 0 {
			sz = typedKidSlabInit
		} else if sz < typedKidSlabMax {
			sz <<= 1
			if sz > typedKidSlabMax {
				sz = typedKidSlabMax
			}
		}
		if sz < reserve {
			sz = reserve
		}
		s.kidChunk = sz
		s.kidSlab = make([]*tnode[K, V], sz)
	}
	out := s.kidSlab[0:n:reserve]
	s.kidSlab = s.kidSlab[reserve:]
	return out
}

func (s *typedSession[K, V]) singleEntry(e tentry[K, V]) []tentry[K, V] {
	dst := s.allocEntries(1, 4)
	dst[0] = e
	return dst
}

func (s *typedSession[K, V]) singleKid(k *tnode[K, V]) []*tnode[K, V] {
	dst := s.allocKids(1, 4)
	dst[0] = k
	return dst
}

func (s *typedSession[K, V]) cloneEntries(src []tentry[K, V]) []tentry[K, V] {
	if len(src) == 0 {
		return nil
	}
	dst := s.allocEntries(len(src), nextSlabCap(len(src)))
	copy(dst, src)
	return dst
}

func (s *typedSession[K, V]) cloneEntriesExact(src []tentry[K, V]) []tentry[K, V] {
	if len(src) == 0 {
		return nil
	}
	dst := s.allocEntries(len(src), len(src))
	copy(dst, src)
	return dst
}

func (s *typedSession[K, V]) cloneKids(src []*tnode[K, V]) []*tnode[K, V] {
	if len(src) == 0 {
		return nil
	}
	dst := s.allocKids(len(src), nextSlabCap(len(src)))
	copy(dst, src)
	return dst
}

func (s *typedSession[K, V]) cloneKidsExact(src []*tnode[K, V]) []*tnode[K, V] {
	if len(src) == 0 {
		return nil
	}
	dst := s.allocKids(len(src), len(src))
	copy(dst, src)
	return dst
}

func (s *typedSession[K, V]) cloneInsertEntry(src []tentry[K, V], i int, e tentry[K, V]) []tentry[K, V] {
	dst := s.allocEntries(len(src)+1, nextSlabCap(len(src)+1))
	copy(dst, src[:i])
	dst[i] = e
	copy(dst[i+1:], src[i:])
	return dst
}

func (s *typedSession[K, V]) cloneRemoveEntry(src []tentry[K, V], i int) []tentry[K, V] {
	if len(src) == 1 {
		return nil
	}
	dst := s.allocEntries(len(src)-1, nextSlabCap(len(src)-1))
	copy(dst, src[:i])
	copy(dst[i:], src[i+1:])
	return dst
}

func (s *typedSession[K, V]) cloneInsertKid(src []*tnode[K, V], i int, k *tnode[K, V]) []*tnode[K, V] {
	dst := s.allocKids(len(src)+1, nextSlabCap(len(src)+1))
	copy(dst, src[:i])
	dst[i] = k
	copy(dst[i+1:], src[i:])
	return dst
}

func (s *typedSession[K, V]) cloneRemoveKid(src []*tnode[K, V], i int) []*tnode[K, V] {
	if len(src) == 1 {
		return nil
	}
	dst := s.allocKids(len(src)-1, nextSlabCap(len(src)-1))
	copy(dst, src[:i])
	copy(dst[i:], src[i+1:])
	return dst
}

func (s *typedSession[K, V]) appendEntryAt(n *tnode[K, V], i int, e tentry[K, V]) {
	old := n.entries
	if len(old) < cap(old) {
		var zero tentry[K, V]
		old = append(old, zero)
		copy(old[i+1:], old[i:])
		old[i] = e
		n.entries = old
		return
	}
	dst := s.allocEntries(len(old)+1, nextSlabCap(len(old)+1))
	copy(dst, old[:i])
	dst[i] = e
	copy(dst[i+1:], old[i:])
	clear(old)
	n.entries = dst
}

func (s *typedSession[K, V]) appendKidAt(n *tnode[K, V], i int, k *tnode[K, V]) {
	old := n.kids
	if len(old) < cap(old) {
		old = append(old, nil)
		copy(old[i+1:], old[i:])
		old[i] = k
		n.kids = old
		return
	}
	dst := s.allocKids(len(old)+1, nextSlabCap(len(old)+1))
	copy(dst, old[:i])
	dst[i] = k
	copy(dst[i+1:], old[i:])
	clear(old)
	n.kids = dst
}

func (s *typedSession[K, V]) mergeTwoSlab(e1, e2 tentry[K, V], shift uint) *tnode[K, V] {
	if e1.hash == e2.hash {
		entries := s.allocEntries(2, 4)
		entries[0] = e1
		entries[1] = e2
		return s.allocNode(0, 0, entries, nil)
	}
	f1 := frag(e1.hash, shift)
	f2 := frag(e2.hash, shift)
	if f1 != f2 {
		b1, b2 := uint32(1)<<f1, uint32(1)<<f2
		entries := s.allocEntries(2, 4)
		if f1 < f2 {
			entries[0] = e1
			entries[1] = e2
		} else {
			entries[0] = e2
			entries[1] = e1
		}
		return s.allocNode(b1|b2, 0, entries, nil)
	}
	sub := s.mergeTwoSlab(e1, e2, shift+5)
	return s.allocNode(0, uint32(1)<<f1, nil, s.singleKid(sub))
}
