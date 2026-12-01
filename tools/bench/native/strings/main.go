// Hand-written Go counterpart of tools/bench/strings.fl.
// Algorithm differences: `grow` is written as a Go `for` loop (Go has no
// tail-call elimination) using Go's `+` concatenation, and string lengths read
// `len(s)` in bytes (identical to UTF-16 code units on ASCII).
package main

import (
	"fmt"
	"strconv"
	"strings"
)

func grow(i, n int32, acc string) string {
	for i != n {
		acc = acc + strconv.Itoa(int(i)) + ";"
		i++
	}
	return acc
}

func main() {
	grown := grow(0, 20000, "")
	shown := make([]string, 200000)
	for i := int32(0); i < 200000; i++ {
		shown[i] = strconv.Itoa(int(i * 7))
	}
	joined := strings.Join(shown, ",")
	parts := strings.Split(joined, ",")
	replaced := strings.ReplaceAll(joined, "7", "seven")
	upper := strings.ToUpper(replaced)
	trimmed := strings.TrimSpace(upper)
	fmt.Printf("[%d, %d, %d, %d]\n", len(grown), len(parts), len(upper), len(trimmed))
}
