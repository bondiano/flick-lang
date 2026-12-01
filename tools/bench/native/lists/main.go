// Hand-written Go counterpart of tools/bench/lists.fl.
// Algorithm differences: uses Go `[]int32` slices with `slices.Clone`,
// `slices.Sort` and `slices.Reverse` for std `List` operations, and `for` for
// the tail-recursive `rounds` loop.
package main

import (
	"fmt"
	"slices"
)

const size int32 = 200000

type pair struct {
	a int32
	b int32
}

func numbers(seed int32) []int32 {
	rng := make([]int32, size)
	for i := int32(0); i < size; i++ {
		rng[i] = i
	}
	xs := make([]int32, len(rng))
	for i, v := range rng {
		xs[i] = (v*1103515245 + seed) % 1000003
	}
	return xs
}

func round(seed int32) int32 {
	xs := numbers(seed)
	sorted := slices.Clone(xs)
	slices.Sort(sorted)

	evens := make([]int32, 0)
	for _, x := range sorted {
		if x%2 == 0 {
			evens = append(evens, x)
		}
	}

	var total int32
	for _, x := range evens {
		total += x
	}

	rev := slices.Clone(xs)
	slices.Reverse(rev)

	n := min(len(xs), len(rev))
	zipped := make([]pair, n)
	for i := 0; i < n; i++ {
		zipped[i] = pair{a: xs[i], b: rev[i]}
	}

	gaps := make([]int32, len(zipped))
	for i, p := range zipped {
		gaps[i] = p.a - p.b
	}

	var gapSum int32
	for _, g := range gaps {
		gapSum += g
	}
	return total + gapSum + int32(len(evens))
}

func rounds(left, acc int32) int32 {
	for left != 0 {
		acc += round(left)
		left--
	}
	return acc
}

func main() {
	fmt.Println(rounds(3, 0))
}
