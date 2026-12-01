// Hand-written Go counterpart of tools/bench/trie.fl.
// Algorithm differences: mutates a ternary search tree in place on `insert`,
// `removeMany`, `mapInPlace` and `filterInPlace` (saving `initialSize` before
// `removeMany` mutates the tree into `half`) instead of building persistent
// trie versions as Flick's `Trie` does, and uses a Go `for` loop in `spell`.
package main

import (
	"fmt"
	"strings"
)

type tstNode struct {
	code     byte
	hasEntry bool
	key      string
	val      int32
	left     *tstNode
	mid      *tstNode
	right    *tstNode
}

type trie struct {
	hasBlank bool
	blank    int32
	root     *tstNode
	count    int32
}

func putMut(n *tstNode, key string, at int, val int32) (*tstNode, bool) {
	c := key[at]
	last := at+1 == len(key)
	if n == nil {
		if last {
			return &tstNode{code: c, hasEntry: true, key: key, val: val}, true
		}
		mid, added := putMut(nil, key, at+1, val)
		return &tstNode{code: c, mid: mid}, added
	}
	if c < n.code {
		var added bool
		n.left, added = putMut(n.left, key, at, val)
		return n, added
	}
	if c > n.code {
		var added bool
		n.right, added = putMut(n.right, key, at, val)
		return n, added
	}
	if last {
		added := !n.hasEntry
		n.hasEntry = true
		n.key = key
		n.val = val
		return n, added
	}
	var added bool
	n.mid, added = putMut(n.mid, key, at+1, val)
	return n, added
}

func (t *trie) insert(key string, val int32) {
	if key == "" {
		if !t.hasBlank {
			t.count++
		}
		t.hasBlank = true
		t.blank = val
		return
	}
	var added bool
	t.root, added = putMut(t.root, key, 0, val)
	if added {
		t.count++
	}
}

func (t *trie) get(key string) (int32, bool) {
	if key == "" {
		return t.blank, t.hasBlank
	}
	n := t.root
	at := 0
	for n != nil {
		c := key[at]
		if c < n.code {
			n = n.left
		} else if c > n.code {
			n = n.right
		} else if at+1 == len(key) {
			return n.val, n.hasEntry
		} else {
			at++
			n = n.mid
		}
	}
	return 0, false
}

func prune(n *tstNode) *tstNode {
	if n != nil && !n.hasEntry && n.left == nil && n.mid == nil && n.right == nil {
		return nil
	}
	return n
}

func dropMut(n *tstNode, key string, at int) (*tstNode, bool) {
	if n == nil {
		return nil, false
	}
	c := key[at]
	var removed bool
	if c < n.code {
		n.left, removed = dropMut(n.left, key, at)
	} else if c > n.code {
		n.right, removed = dropMut(n.right, key, at)
	} else if at+1 == len(key) {
		if n.hasEntry {
			n.hasEntry = false
			n.key = ""
			n.val = 0
			removed = true
		}
	} else {
		n.mid, removed = dropMut(n.mid, key, at+1)
	}
	return prune(n), removed
}

func (t *trie) remove(key string) {
	if key == "" {
		if t.hasBlank {
			t.hasBlank = false
			t.blank = 0
			t.count--
		}
		return
	}
	var removed bool
	t.root, removed = dropMut(t.root, key, 0)
	if removed {
		t.count--
	}
}

func (t *trie) removeMany(keys []string) {
	for _, k := range keys {
		t.remove(k)
	}
}

func collectKeys(n *tstNode, out *[]string) {
	if n == nil {
		return
	}
	collectKeys(n.left, out)
	if n.hasEntry {
		*out = append(*out, n.key)
	}
	collectKeys(n.mid, out)
	collectKeys(n.right, out)
}

func (t *trie) keysWithPrefix(prefix string) []string {
	var out []string
	if prefix == "" {
		if t.hasBlank {
			out = append(out, "")
		}
		collectKeys(t.root, &out)
		return out
	}
	n := t.root
	at := 0
	for n != nil {
		c := prefix[at]
		if c < n.code {
			n = n.left
		} else if c > n.code {
			n = n.right
		} else if at+1 == len(prefix) {
			if n.hasEntry {
				out = append(out, n.key)
			}
			collectKeys(n.mid, &out)
			return out
		} else {
			at++
			n = n.mid
		}
	}
	return out
}

func (t *trie) longestPrefixOf(key string) (string, int32, bool) {
	var bestKey string
	var bestVal int32
	hasBest := false
	if t.hasBlank {
		bestVal = t.blank
		hasBest = true
	}
	n := t.root
	at := 0
	for n != nil && at < len(key) {
		c := key[at]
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

func reduceNode(n *tstNode, acc int32, f func(int32, int32, string) int32) int32 {
	if n == nil {
		return acc
	}
	acc = reduceNode(n.left, acc, f)
	if n.hasEntry {
		acc = f(acc, n.val, n.key)
	}
	acc = reduceNode(n.mid, acc, f)
	return reduceNode(n.right, acc, f)
}

func (t *trie) reduce(init int32, f func(int32, int32, string) int32) int32 {
	acc := init
	if t.hasBlank {
		acc = f(acc, t.blank, "")
	}
	return reduceNode(t.root, acc, f)
}

func mapNodeInPlace(n *tstNode, f func(int32, string) int32) {
	if n == nil {
		return
	}
	mapNodeInPlace(n.left, f)
	if n.hasEntry {
		n.val = f(n.val, n.key)
	}
	mapNodeInPlace(n.mid, f)
	mapNodeInPlace(n.right, f)
}

func (t *trie) mapInPlace(f func(int32, string) int32) {
	if t.hasBlank {
		t.blank = f(t.blank, "")
	}
	mapNodeInPlace(t.root, f)
}

func filterNodeInPlace(n *tstNode, f func(int32, string) bool, count *int32) *tstNode {
	if n == nil {
		return nil
	}
	n.left = filterNodeInPlace(n.left, f, count)
	if n.hasEntry && !f(n.val, n.key) {
		n.hasEntry = false
		n.key = ""
		n.val = 0
		*count--
	}
	n.mid = filterNodeInPlace(n.mid, f, count)
	n.right = filterNodeInPlace(n.right, f, count)
	return prune(n)
}

func (t *trie) filterInPlace(f func(int32, string) bool) {
	if t.hasBlank && !f(t.blank, "") {
		t.hasBlank = false
		t.blank = 0
		t.count--
	}
	t.root = filterNodeInPlace(t.root, f, &t.count)
}

const size int32 = 20000

var letters = strings.Split("abcdefghijklmnopqrstuvwxyz", "")

func next(seed int32) int32 {
	n := (seed*1103515245 + 12345) % 1000003
	if n < 0 {
		return -n
	}
	return n
}

func spell(left, seed int32, text string) string {
	for left != 0 {
		ch := "a"
		idx := int(seed % 26)
		if idx >= 0 && idx < len(letters) {
			ch = letters[idx]
		}
		text = text + ch
		seed = next(seed)
		left--
	}
	return text
}

func word(i int32) string {
	return spell(i%6+3, next(i*7919+13), "")
}

func main() {
	words := make([]string, size)
	for i := int32(0); i < size; i++ {
		words[i] = word(i)
	}

	tr := &trie{}
	for _, key := range words {
		tr.insert(key, int32(len(key)))
	}
	initialSize := tr.count

	var found int32
	for _, key := range words {
		if v, ok := tr.get(key); ok {
			found += v
		}
	}

	var prefixed int32
	for _, key := range words[:2000] {
		prefixed += int32(len(tr.keysWithPrefix(key[:2])))
	}

	var longest int32
	for _, key := range words {
		if _, n, ok := tr.longestPrefixOf(key + "zz"); ok {
			longest += n
		}
	}

	tr.removeMany(words[:size/2])
	halfSize := tr.count
	ordered := tr.reduce(0, func(acc, n int32, key string) int32 {
		return acc + n + int32(len(key))
	})
	tr.mapInPlace(func(n int32, _ string) int32 { return n * 2 })
	tr.filterInPlace(func(n int32, _ string) bool { return n%2 == 0 })
	doubled := tr.count

	fmt.Printf("(%d, %d, %d, %d, %d, %d, %d)\n", initialSize, found, prefixed, longest, halfSize, ordered, doubled)
}
