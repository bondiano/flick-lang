// Hand-written Go counterpart of tools/bench/llvm/workloads/suspend_pressure.fl.
// Algorithm differences: Go emulates single-shot continuation suspension with a channel/closure frame.
package main

import "fmt"

func run(n int32) int32 {
	var total int32
	for i := int32(0); i < n; i++ {
		v := i % 13
		resume := func(resumed int32) int32 { return resumed }
		d := resume(v+1) + 1
		total += d
	}
	return total
}

func main() {
	fmt.Println(run(4096))
}
