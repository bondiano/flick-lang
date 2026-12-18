package flickrt

import "unicode/utf16"

// Persistent ternary search tree (`Trie v`) ordered by UTF-16 code units with
// zero-allocation ASCII fast paths and editToken-scoped transient sessions.

type tstNode[V any] struct {
	edit     *editToken
	left     *tstNode[V]
	mid      *tstNode[V]
	right    *tstNode[V]
	key      string
	val      V
	code     uint16
	hasEntry bool
}

type typedTrie[V any] struct {
	root     *tstNode[V]
	blank    V
	count    int32
	hasBlank bool
}

type trieAny interface {
	trieSize() int32
	trieGet(key string) (Value, bool)
	trieInsert(key string, val Value) Value
	trieRemove(key string) Value
	trieModify(fb *Fiber, key string, f Value) Value
	trieLongestPrefix(key string) (string, Value, bool)
	trieKeys() []string
	trieKeysWithPrefix(prefix string) []string
	trieValues() []Value
	trieValuesWithPrefix(prefix string) []Value
	trieEntries() []Value
	trieEntriesWithPrefix(prefix string) []Value
	trieEach(f func(k string, v Value) bool) bool
	trieReduce(fb *Fiber, init, f Value) Value
	trieMap(fb *Fiber, f Value) Value
	trieFilter(fb *Fiber, f Value) Value
	trieFilterMap(fb *Fiber, f Value) Value
	trieCompact() Value
	trieToDynamic() *typedTrie[Value]
}

var emptyTrie Value = &typedTrie[Value]{}

func isASCIIString(s string) bool {
	i := 0
	for i+8 <= len(s) {
		if (s[i] | s[i+1] | s[i+2] | s[i+3] | s[i+4] | s[i+5] | s[i+6] | s[i+7]) >= 0x80 {
			return false
		}
		i += 8
	}
	for ; i < len(s); i++ {
		if s[i] >= 0x80 {
			return false
		}
	}
	return true
}

func stringUTF16Units(s string, stackBuf *[32]uint16) []uint16 {
	var out []uint16
	if len(s) <= len(stackBuf) {
		out = stackBuf[:0]
	} else {
		out = make([]uint16, 0, len(s))
	}
	for b := 0; b < len(s); {
		if s[b] < 0x80 {
			out = append(out, uint16(s[b]))
			b++
			continue
		}
		r, sz := decode(s[b:])
		b += sz
		if r >= 0x10000 {
			r1, r2 := utf16.EncodeRune(r)
			out = append(out, uint16(r1), uint16(r2))
		} else {
			out = append(out, uint16(r))
		}
	}
	return out
}

func (n *tstNode[V]) pruned() *tstNode[V] {
	if n != nil && !n.hasEntry && n.left == nil && n.mid == nil && n.right == nil {
		return nil
	}
	return n
}

func (n *tstNode[V]) underASCII(key string) *tstNode[V] {
	at := 0
	last := len(key) - 1
	for n != nil {
		c := uint16(key[at])
		if c < n.code {
			n = n.left
		} else if c > n.code {
			n = n.right
		} else if at == last {
			return n
		} else {
			at++
			n = n.mid
		}
	}
	return nil
}

func (n *tstNode[V]) underUnits(units []uint16) *tstNode[V] {
	at := 0
	last := len(units) - 1
	for n != nil {
		c := units[at]
		if c < n.code {
			n = n.left
		} else if c > n.code {
			n = n.right
		} else if at == last {
			return n
		} else {
			at++
			n = n.mid
		}
	}
	return nil
}

func (t *typedTrie[V]) under(prefix string) *tstNode[V] {
	if isASCIIString(prefix) {
		return t.root.underASCII(prefix)
	}
	var buf [32]uint16
	return t.root.underUnits(stringUTF16Units(prefix, &buf))
}

func (t *typedTrie[V]) find(key string) (V, bool) {
	if len(key) == 0 {
		return t.blank, t.hasBlank
	}
	n := t.under(key)
	if n == nil || !n.hasEntry {
		var zero V
		return zero, false
	}
	return n.val, true
}

func (t *typedTrie[V]) longestPrefix(key string) (string, V, bool) {
	var bestKey string
	bestVal := t.blank
	hasBest := t.hasBlank
	if len(key) == 0 {
		return bestKey, bestVal, hasBest
	}
	if isASCIIString(key) {
		n := t.root
		at := 0
		for n != nil && at < len(key) {
			c := uint16(key[at])
			if c < n.code {
				n = n.left
			} else if c > n.code {
				n = n.right
			} else {
				if n.hasEntry {
					bestKey = n.key
					bestVal = n.val
					hasBest = true
				}
				at++
				n = n.mid
			}
		}
		return bestKey, bestVal, hasBest
	}
	var buf [32]uint16
	units := stringUTF16Units(key, &buf)
	n := t.root
	at := 0
	for n != nil && at < len(units) {
		c := units[at]
		if c < n.code {
			n = n.left
		} else if c > n.code {
			n = n.right
		} else {
			if n.hasEntry {
				bestKey = n.key
				bestVal = n.val
				hasBest = true
			}
			at++
			n = n.mid
		}
	}
	return bestKey, bestVal, hasBest
}

// Persistent insert helpers.

func tstPutNewASCII[V any](key string, at int, val V) *tstNode[V] {
	if at+1 == len(key) {
		return &tstNode[V]{code: uint16(key[at]), key: key, val: val, hasEntry: true}
	}
	return &tstNode[V]{code: uint16(key[at]), mid: tstPutNewASCII(key, at+1, val)}
}

func tstPutASCII[V any](n *tstNode[V], key string, at int, val V) (*tstNode[V], bool) {
	if n == nil {
		return tstPutNewASCII(key, at, val), true
	}
	c := uint16(key[at])
	if c < n.code {
		left, added := tstPutASCII(n.left, key, at, val)
		cp := *n
		cp.edit = nil
		cp.left = left
		return &cp, added
	}
	if c > n.code {
		right, added := tstPutASCII(n.right, key, at, val)
		cp := *n
		cp.edit = nil
		cp.right = right
		return &cp, added
	}
	if at+1 == len(key) {
		added := !n.hasEntry
		cp := *n
		cp.edit = nil
		cp.key = key
		cp.val = val
		cp.hasEntry = true
		return &cp, added
	}
	mid, added := tstPutASCII(n.mid, key, at+1, val)
	cp := *n
	cp.edit = nil
	cp.mid = mid
	return &cp, added
}

func tstPutNewUnits[V any](key string, units []uint16, at int, val V) *tstNode[V] {
	if at+1 == len(units) {
		return &tstNode[V]{code: units[at], key: key, val: val, hasEntry: true}
	}
	return &tstNode[V]{code: units[at], mid: tstPutNewUnits(key, units, at+1, val)}
}

func tstPutUnits[V any](n *tstNode[V], key string, units []uint16, at int, val V) (*tstNode[V], bool) {
	if n == nil {
		return tstPutNewUnits(key, units, at, val), true
	}
	c := units[at]
	if c < n.code {
		left, added := tstPutUnits(n.left, key, units, at, val)
		cp := *n
		cp.edit = nil
		cp.left = left
		return &cp, added
	}
	if c > n.code {
		right, added := tstPutUnits(n.right, key, units, at, val)
		cp := *n
		cp.edit = nil
		cp.right = right
		return &cp, added
	}
	if at+1 == len(units) {
		added := !n.hasEntry
		cp := *n
		cp.edit = nil
		cp.key = key
		cp.val = val
		cp.hasEntry = true
		return &cp, added
	}
	mid, added := tstPutUnits(n.mid, key, units, at+1, val)
	cp := *n
	cp.edit = nil
	cp.mid = mid
	return &cp, added
}

func (t *typedTrie[V]) with(key string, val V) *typedTrie[V] {
	if len(key) == 0 {
		count := t.count
		if !t.hasBlank {
			count++
		}
		return &typedTrie[V]{root: t.root, blank: val, count: count, hasBlank: true}
	}
	var root *tstNode[V]
	var added bool
	if isASCIIString(key) {
		root, added = tstPutASCII(t.root, key, 0, val)
	} else {
		var buf [32]uint16
		root, added = tstPutUnits(t.root, key, stringUTF16Units(key, &buf), 0, val)
	}
	count := t.count
	if added {
		count++
	}
	return &typedTrie[V]{root: root, blank: t.blank, count: count, hasBlank: t.hasBlank}
}

// Persistent remove helpers.

func tstDropASCII[V any](n *tstNode[V], key string, at int) (*tstNode[V], bool) {
	if n == nil {
		return nil, false
	}
	c := uint16(key[at])
	if c < n.code {
		left, removed := tstDropASCII(n.left, key, at)
		if !removed {
			return n, false
		}
		cp := *n
		cp.edit = nil
		cp.left = left
		return cp.pruned(), true
	}
	if c > n.code {
		right, removed := tstDropASCII(n.right, key, at)
		if !removed {
			return n, false
		}
		cp := *n
		cp.edit = nil
		cp.right = right
		return cp.pruned(), true
	}
	if at+1 == len(key) {
		if !n.hasEntry {
			return n, false
		}
		cp := *n
		cp.edit = nil
		cp.hasEntry = false
		cp.key = ""
		var zero V
		cp.val = zero
		return cp.pruned(), true
	}
	mid, removed := tstDropASCII(n.mid, key, at+1)
	if !removed {
		return n, false
	}
	cp := *n
	cp.edit = nil
	cp.mid = mid
	return cp.pruned(), true
}

func tstDropUnits[V any](n *tstNode[V], units []uint16, at int) (*tstNode[V], bool) {
	if n == nil {
		return nil, false
	}
	c := units[at]
	if c < n.code {
		left, removed := tstDropUnits(n.left, units, at)
		if !removed {
			return n, false
		}
		cp := *n
		cp.edit = nil
		cp.left = left
		return cp.pruned(), true
	}
	if c > n.code {
		right, removed := tstDropUnits(n.right, units, at)
		if !removed {
			return n, false
		}
		cp := *n
		cp.edit = nil
		cp.right = right
		return cp.pruned(), true
	}
	if at+1 == len(units) {
		if !n.hasEntry {
			return n, false
		}
		cp := *n
		cp.edit = nil
		cp.hasEntry = false
		cp.key = ""
		var zero V
		cp.val = zero
		return cp.pruned(), true
	}
	mid, removed := tstDropUnits(n.mid, units, at+1)
	if !removed {
		return n, false
	}
	cp := *n
	cp.edit = nil
	cp.mid = mid
	return cp.pruned(), true
}

func (t *typedTrie[V]) without(key string) *typedTrie[V] {
	if len(key) == 0 {
		if !t.hasBlank {
			return t
		}
		return &typedTrie[V]{root: t.root, count: t.count - 1}
	}
	var root *tstNode[V]
	var removed bool
	if isASCIIString(key) {
		root, removed = tstDropASCII(t.root, key, 0)
	} else {
		var buf [32]uint16
		root, removed = tstDropUnits(t.root, stringUTF16Units(key, &buf), 0)
	}
	if !removed {
		return t
	}
	return &typedTrie[V]{root: root, blank: t.blank, count: t.count - 1, hasBlank: t.hasBlank}
}

func (n *tstNode[V]) each(f func(key string, val V) bool) bool {
	if n == nil {
		return true
	}
	if !n.left.each(f) {
		return false
	}
	if n.hasEntry && !f(n.key, n.val) {
		return false
	}
	if !n.mid.each(f) {
		return false
	}
	return n.right.each(f)
}

func (n *tstNode[V]) collectKeys(out *[]string) {
	if n == nil {
		return
	}
	n.left.collectKeys(out)
	if n.hasEntry {
		*out = append(*out, n.key)
	}
	n.mid.collectKeys(out)
	n.right.collectKeys(out)
}

func (n *tstNode[V]) collectValues(out *[]Value) {
	if n == nil {
		return
	}
	n.left.collectValues(out)
	if n.hasEntry {
		*out = append(*out, n.val)
	}
	n.mid.collectValues(out)
	n.right.collectValues(out)
}

func (n *tstNode[V]) collectEntries(out *[]Value) {
	if n == nil {
		return
	}
	n.left.collectEntries(out)
	if n.hasEntry {
		*out = append(*out, []Value{n.key, n.val})
	}
	n.mid.collectEntries(out)
	n.right.collectEntries(out)
}
