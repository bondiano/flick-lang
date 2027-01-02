// Hand-written Go counterpart of tools/bench/llvm/workloads/control_probe.fl.
// Algorithm differences: Go has no algebraic control effects; policy adjust is a plain function call.
package main

import "fmt"

func adjust(x int32) int32 {
	if x < 16384 {
		return x + 23
	}
	return x - 7
}

func score(n, seed int32) int32 {
	x := seed
	for i := int32(0); i < n; i++ {
		x = adjust((x*173 + 13849) % 65521)
	}
	return x
}

func main() {
	fmt.Println(score(1048576, 12345))
}
