// Idiomatic manual Go counterpart of tools/bench/fp/flick/strict_pipeline_chain.fl.
// Single-pass loop expressing the idiomatic Go way to process a mapped/filtered range.
package main

import "fmt"

func main() {
	const n int32 = 4000
	var acc, kept int32
	for i := int32(0); i < n; i++ {
		mapped := (i*37 + 13) % 1009
		if mapped%3 != 0 {
			acc = (acc*31 + (mapped*2+5)%4093) % 1000003
			kept++
		}
	}
	fmt.Printf("checksum=%d kept=%d inputs=%d\n", acc, kept, n)
}
