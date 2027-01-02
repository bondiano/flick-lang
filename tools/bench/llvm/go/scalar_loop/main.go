// Hand-written Go counterpart of tools/bench/llvm/workloads/scalar_loop.fl.
// Algorithm differences: `byCall` uses a Go `for` loop because Go has no TCO.
package main

import "fmt"

const turns int32 = 5000000

func byLoop(n int32) int32 {
	var acc int32
	for i := n; i > 0; i-- {
		acc += i % 7
	}
	return acc
}

func byCall(i, acc int32) int32 {
	for i != 0 {
		acc += i % 7
		i--
	}
	return acc
}

func main() {
	fmt.Println(byLoop(turns) + byCall(turns, 0))
}
