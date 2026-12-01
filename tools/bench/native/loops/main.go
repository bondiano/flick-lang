// Hand-written Go counterpart of tools/bench/loops.fl.
// Algorithm differences: `byCall` is written as a Go `for` loop because Go has
// no tail-call elimination (50 000 000 stack frames exceed Go's 1 GB stack).
package main

import "fmt"

const turns int32 = 50000000

func byLoop(n int32) int32 {
	var acc int32
	i := n
	for i > 0 {
		acc += i % 7
		i--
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
