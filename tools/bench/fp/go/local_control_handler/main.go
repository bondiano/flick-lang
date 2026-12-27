// Idiomatic manual Go counterpart of tools/bench/fp/flick/local_control_handler.fl.
// Models a local handler via a function parameter plus explicit early-abort return.
package main

import "fmt"

func drive(n, seed int32, adjust func(int32) int32) (int32, int32) {
	x := seed
	var count int32
	for i := int32(0); i < n; i++ {
		x = adjust((x*173 + 13849) % 65521)
		count++
	}
	return x, count
}

func runAbortProbe(start int32) int32 {
	var acc int32 = 17
	for left := start; left > 0; left-- {
		if left == 7 {
			return (acc+91)*2 + 5
		}
		acc = (acc + left*3) % 65521
	}
	return acc
}

func main() {
	adjust := func(x int32) int32 {
		if x < 16384 {
			return x + 23
		}
		return x - 7
	}
	res, handled := drive(4096, 12345, adjust)
	returned := (res*3 + handled) % 65521
	aborted := runAbortProbe(12)
	fmt.Printf("result=%d handled=%d returned=%d aborted=%d\n", res, handled, returned, aborted)
}
