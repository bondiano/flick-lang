// Hand-written Go counterpart of tools/bench/bigint.fl.
// Algorithm differences: Go's math/big writes into receiver big.Int values
// (step allocates one destination big.Int and run updates sum and rem in place)
// rather than allocating a fresh big.Int on each arithmetic operator, and the
// tail-recursive loop is written as a Go `for` loop.
package main

import (
	"fmt"
	"math/big"
)

var (
	mul, _   = new(big.Int).SetString("6364136223846793005", 10)
	add, _   = new(big.Int).SetString("1442695040888963407", 10)
	mod, _   = new(big.Int).SetString("18446744073709551616", 10)
	thousand = big.NewInt(1000)
)

func step(x *big.Int) *big.Int {
	z := new(big.Int).Mul(x, mul)
	z.Add(z, add)
	z.Rem(z, mod)
	return z
}

func run(left int32, x, sum *big.Int) *big.Int {
	rem := new(big.Int)
	for left != 0 {
		rem.Rem(x, thousand)
		sum.Add(sum, rem)
		x = step(x)
		left--
	}
	return sum
}

func main() {
	fmt.Println(run(400000, big.NewInt(1), big.NewInt(0)).String())
}
