// Hand-written Go counterpart of tools/bench/hashmap.fl.
// Algorithm differences: mutates a single Go `map[string]int32` in place for
// `insert` (`m[k] = v`), `modify` (`m[k] = v * 2`) and `remove` (`delete(m, k)`)
// instead of building persistent HAMT versions (`filled`, `updated`, `removed`).
package main

import (
	"fmt"
	"strconv"
)

const size int32 = 10000

func key(i int32) string {
	return "key-" + strconv.Itoa(int(i))
}

func main() {
	m := make(map[string]int32)
	for i := int32(0); i < size; i++ {
		m[key(i)] = i
	}
	var found int32
	for i := int32(0); i < size; i++ {
		if v, ok := m[key(i*3)]; ok {
			found += v
		}
	}
	for i := int32(0); i < size/2; i++ {
		k := key(i)
		if v, ok := m[k]; ok {
			m[k] = v * 2
		}
	}
	for i := int32(0); i < size; i++ {
		delete(m, key(i*2))
	}
	var total int32
	for _, v := range m {
		total += v
	}
	fmt.Printf("[%d, %d, %d]\n", found, len(m), total)
}
