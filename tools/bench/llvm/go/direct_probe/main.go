// Hand-written Go counterpart of tools/bench/llvm/workloads/direct_probe.fl.
// Algorithm differences: direct int32 loop identical in width to Flick Int.
package main

import "fmt"

func score(n, seed int32) int32 {
	x := seed
	for i := int32(0); i < n; i++ {
		v := (x*173 + 13849) % 65521
		if v < 16384 {
			x = v + 23
		} else {
			x = v - 7
		}
	}
	return x
}

func main() {
	fmt.Println(score(1048576, 12345))
}
