// Hand-written Go counterpart of tools/bench/llvm/workloads/adt_closure.fl.
// Algorithm differences: tagged union via interface values and Go closure allocation.
package main

import "fmt"

type step interface{ isStep() }
type addStep struct{ a, b int32 }
type scaleStep struct{ k, v int32 }

func (addStep) isStep()   {}
func (scaleStep) isStep() {}

func applyStep(bias int32, st step) int32 {
	addBias := func(v int32) int32 { return (v + bias) % 65521 }
	switch s := st.(type) {
	case addStep:
		return addBias(s.a + s.b)
	case scaleStep:
		return addBias(s.k * s.v)
	default:
		panic("unreachable")
	}
}

func run(n int32) int32 {
	var s int32 = 17
	for i := int32(0); i < n; i++ {
		var st step
		if i%2 == 0 {
			st = addStep{a: s, b: i % 97}
		} else {
			st = scaleStep{k: 3, v: s}
		}
		s = applyStep(13, st)
	}
	return s
}

func main() {
	fmt.Println(run(100000))
}
