// Idiomatic manual Go counterpart of tools/bench/fp/flick/polymorphic_callback.fl.
// Uses Go generics for polymorphic higher-order combinators across int32, struct, and tagged union.
package main

import "fmt"

type vec2 struct{ x, y int32 }

type tagged interface{ isTagged() }
type lowTag struct{ v int32 }
type highTag struct{ a, b int32 }

func (lowTag) isTagged()  {}
func (highTag) isTagged() {}

func applyTwice[T any](f func(T) T, x T) T {
	return f(f(x))
}

func mapAndFold[A, B any](proj func(A) B, combine func(int32, B) int32, init int32, xs []A) (int32, int32) {
	mapped := make([]B, len(xs))
	for i, x := range xs {
		mapped[i] = proj(x)
	}
	total := init
	for _, y := range mapped {
		total = combine(total, y)
	}
	return total, int32(len(mapped))
}

func pickIntStep(tag int32) func(int32) int32 {
	if tag == 0 {
		return func(v int32) int32 { return (v*3 + 7) % 10007 }
	}
	return func(v int32) int32 { return (v*5 + 11) % 10007 }
}

func stepVec(p vec2) vec2 {
	return vec2{x: (p.x + p.y + 3) % 4093, y: (p.x*2 + 5) % 4093}
}

func stepTag(t tagged) tagged {
	switch v := t.(type) {
	case lowTag:
		return highTag{a: (v.v + 4) % 4093, b: (v.v*2 + 1) % 4093}
	case highTag:
		return lowTag{v: (v.a + v.b*3) % 4093}
	default:
		panic("unreachable")
	}
}

func scoreTag(t tagged) int32 {
	switch v := t.(type) {
	case lowTag:
		return v.v
	case highTag:
		return v.a*7 + v.b
	default:
		panic("unreachable")
	}
}

func main() {
	const n int32 = 1000
	indices := make([]int32, n)
	for i := int32(0); i < n; i++ {
		indices[i] = i
	}
	intSum, c1 := mapAndFold(
		func(i int32) int32 { return applyTwice(pickIntStep(i%2), i%199+1) },
		func(acc, v int32) int32 { return (acc + v) % 1000003 },
		0,
		indices,
	)
	vecs := make([]vec2, n)
	for i := int32(0); i < n; i++ {
		vecs[i] = vec2{x: i%89 + 1, y: i%53 + 2}
	}
	vecSum, c2 := mapAndFold(
		func(p vec2) vec2 { return applyTwice(stepVec, p) },
		func(acc int32, p vec2) int32 { return (acc + p.x*3 + p.y) % 1000003 },
		0,
		vecs,
	)
	tags := make([]tagged, n)
	for i := int32(0); i < n; i++ {
		if i%2 == 0 {
			tags[i] = lowTag{v: i%71 + 1}
		} else {
			tags[i] = highTag{a: i%37 + 2, b: i%29 + 3}
		}
	}
	tagSum, c3 := mapAndFold(
		func(t tagged) tagged { return applyTwice(stepTag, t) },
		func(acc int32, t tagged) int32 { return (acc + scoreTag(t)) % 1000003 },
		0,
		tags,
	)
	fmt.Printf("int_sum=%d vec_sum=%d tag_sum=%d evals=%d\n", intSum, vecSum, tagSum, (c1+c2+c3)*2)
}
