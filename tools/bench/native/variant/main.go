// Hand-written Go counterpart of tools/bench/variant.fl.
// Algorithm differences: the persistent tree stays persistent (`insert` copies
// nodes along the search path); tail-recursive `find`, `build` and `total` are
// written as Go `for` loops because Go has no tail-call elimination.
package main

import "fmt"

type tree struct {
	left  *tree
	key   int32
	value int32
	right *tree
}

func insert(key, value int32, t *tree) *tree {
	if t == nil {
		return &tree{key: key, value: value}
	}
	if key < t.key {
		return &tree{left: insert(key, value, t.left), key: t.key, value: t.value, right: t.right}
	}
	if key > t.key {
		return &tree{left: t.left, key: t.key, value: t.value, right: insert(key, value, t.right)}
	}
	return &tree{left: t.left, key: t.key, value: value, right: t.right}
}

func find(key int32, t *tree) (int32, bool) {
	for t != nil {
		if key < t.key {
			t = t.left
		} else if key > t.key {
			t = t.right
		} else {
			return t.value, true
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
