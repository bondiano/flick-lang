// Hand-written Go counterpart of tools/bench/tree.fl.
// Algorithm differences: the persistent tree stays persistent (`insert` copies
// nodes along the search path); tail-recursive `find`, `build` and `total` are
// written as Go `for` loops because Go has no tail-call elimination.
package main

import "fmt"

type nodeRecord struct {
	left  *tree
	key   int32
	value int32
	right *tree
}

type tree struct {
	node nodeRecord
}

func insert(key, value int32, t *tree) *tree {
	if t == nil {
		return &tree{node: nodeRecord{key: key, value: value}}
	}
	n := t.node
	if key < n.key {
		n.left = insert(key, value, n.left)
	} else if key > n.key {
		n.right = insert(key, value, n.right)
	} else {
		n.value = value
	}
	return &tree{node: n}
}

func find(key int32, t *tree) (int32, bool) {
	for t != nil {
		n := t.node
		if key < n.key {
			t = n.left
		} else if key > n.key {
			t = n.right
		} else {
			return n.value, true
		}
	}
	return 0, false
}

func next(seed int32) int32 {
	n := (seed*1103515245 + 12345) % 1000003
	if n < 0 {
		return -n
	}
	return n
}

func build(left, seed int32, t *tree) *tree {
	for left != 0 {
		t = insert(seed, left, t)
		seed = next(seed)
		left--
	}
	return t
}

func total(left, seed int32, t *tree, sum int32) int32 {
	for left != 0 {
		if v, ok := find(seed, t); ok {
			sum += v
		}
		seed = next(seed)
		left--
	}
	return sum
}

func main() {
	t := build(300000, 7, nil)
	fmt.Println(total(300000, 7, t, 0))
}
