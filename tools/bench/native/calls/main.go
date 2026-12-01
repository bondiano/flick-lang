// Hand-written Go counterpart of tools/bench/calls.fl.
// Algorithm differences: the tail-recursive `sum` function is written as a Go
// `for` loop because Go does not eliminate tail calls.
package main

import (
	"fmt"
	"math"
)

func fib(n int32) int32 {
	if n < 2 {
		return n
	}
	return fib(n-1) + fib(n-2)
}

func mix(x, y float64) float64 {
	return (x*x + y) / (x + 1.0)
}

func sum(left int32, acc float64) float64 {
	for left != 0 {
		acc = math.Mod(mix(float64(left%100), acc), 1000.0)
		left--
	}
	return acc
}

func main() {
	fmt.Printf("(%d, %.0f)\n", fib(32), math.Floor(sum(3000000, 0.0)))
}
