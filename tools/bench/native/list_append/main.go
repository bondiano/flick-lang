// Hand-written Go counterpart of tools/bench/list_append.fl.
// Algorithm differences: `grow`, `sum` and `loop` are written as Go `for` loops
// (Go has no tail-call elimination), and `grow` copies `acc` once with `slices.Clone`
// then mutates in place via Go's `append` instead of persistent `acc ++ [x]` with
// atomic spare-room tracking.
package main

import (
	"fmt"
	"slices"
)

const (
	size   int32 = 10000
	rounds int32 = 4
)

func grow(i, n, base int32, acc []int32) []int32 {
	out := slices.Clone(acc)
	for i != n {
		out = append(out, base+i)
		i++
	}
	return out
}

func sum(xs []int32) int32 {
	var acc int32
	for _, x := range xs {
		acc += x
	}
	return acc
}

func main() {
	shared := grow(0, 500, 1, nil)
	var total int32
	for r := int32(0); r < rounds; r++ {
		built := grow(0, size, r*13, nil)
		left := grow(0, 2000, r*7+1, shared)
		right := grow(0, 2000, r*11+2, shared)
		total += int32(len(built)) + sum(built) + sum(left) + sum(right)
	}
	sharedCheck := int32(len(shared)) + sum(shared)
	fmt.Printf("[%d, %d]\n", total, sharedCheck)
}
