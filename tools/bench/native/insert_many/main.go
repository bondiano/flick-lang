// Hand-written Go counterpart of tools/bench/insert_many.fl.
// Algorithm differences: clones a Go `map[int32]int32` with `maps.Clone` and mutates
// the clone on each round instead of updating a persistent HAMT via transient sessions.
package main

import (
	"fmt"
	"maps"
)

const (
	baseSize  int32 = 10000
	batchSize int32 = 10000
	rounds    int32 = 25
)

type pair struct {
	k, v int32
}

func main() {
	base := make(map[int32]int32, baseSize)
	for i := int32(0); i < baseSize; i++ {
		base[i] = i*3 + 1
	}
	batch := make([]pair, batchSize)
	for i := int32(0); i < batchSize; i++ {
		batch[i] = pair{k: i + 5000, v: i*7 + 2}
	}
	var total int32
	for r := int32(0); r < rounds; r++ {
		updated := maps.Clone(base)
		for _, e := range batch {
			updated[e.k] = e.v
		}
		s := int32(len(updated))
		v1 := updated[r*137]
		v2 := updated[5000+r*251]
		total += s + v1 + v2
	}
	baseCheck := int32(len(base)) + base[5000]
	fmt.Printf("[%d, %d]\n", total, baseCheck)
}
