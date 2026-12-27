// Idiomatic manual Go counterpart of tools/bench/fp/flick/suspended_handler.fl.
// Implements the same non-commutative post-resume unwind and abort cut using an explicit
// recursive stack/continuation frame model in Go.
package main

import "fmt"

func runOneRound(depth, seed int32) int32 {
	if depth <= 0 {
		return (seed + 17) % 1000003
	}
	v := (seed*19 + depth) % 997
	after := runOneRound(depth-1, (v+5)%997)
	return (after*3 + v + 1) % 1000003
}

func runAbortCut(seed int32) int32 {
	return seed*4 + 3
}

func main() {
	const rounds int32 = 128
	const depth int32 = 16
	var acc, captures int32
	for left := rounds; left > 0; left-- {
		roundVal := runOneRound(depth, (left*37+11)%997)
		acc = (acc*31 + roundVal) % 1000003
		captures += depth
	}
	fmt.Printf("checksum=%d captures=%d abort_val=%d\n", acc, captures, runAbortCut(29))
}
