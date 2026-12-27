// Idiomatic manual Go counterpart of tools/bench/fp/flick/adt_closure_transform.fl.
// Implements the same tagged union transform via closure + recursive evaluation.
package main

import "fmt"

type signal interface{ isSignal() }
type pulse struct{ v int32 }
type pair struct{ a, b int32 }
type scale struct {
	k     int32
	inner signal
}

func (pulse) isSignal() {}
func (pair) isSignal()  {}
func (scale) isSignal() {}

func makeSignal(i int32) signal {
	switch i % 3 {
	case 0:
		return pulse{v: i%97 + 1}
	case 1:
		return pair{a: i%53 + 2, b: i%41 + 3}
	default:
		return scale{k: i%5 + 2, inner: pulse{v: i%67 + 1}}
	}
}

func makeTransform(factor, bias int32) func(signal) signal {
	return func(sig signal) signal {
		switch s := sig.(type) {
		case pulse:
			return pulse{v: (s.v*factor + bias) % 65521}
		case pair:
			return pair{a: (s.a + bias) % 65521, b: (s.b * factor) % 65521}
		case scale:
			switch inner := s.inner.(type) {
			case pulse:
				return scale{k: s.k + 1, inner: pulse{v: (inner.v + bias) % 65521}}
			case pair:
				return scale{k: s.k, inner: pair{a: inner.a + 1, b: inner.b + bias}}
			case scale:
				return scale{k: s.k + inner.k, inner: inner.inner}
			default:
				panic("unreachable")
			}
		default:
			panic("unreachable")
		}
	}
}

func evalSignal(sig signal) (v, ev, pu, pa, sc int32) {
	switch s := sig.(type) {
	case pulse:
		return s.v % 65521, 1, 1, 0, 0
	case pair:
		return (s.a*3 + s.b*5) % 65521, 1, 0, 1, 0
	case scale:
		iv, iev, ipu, ipa, isc := evalSignal(s.inner)
		return (s.k*iv + 7) % 65521, iev + 1, ipu, ipa, isc + 1
	default:
		panic("unreachable")
	}
}

func main() {
	const n int32 = 2000
	transform := makeTransform(3, 13)
	signals := make([]signal, n)
	for i := int32(0); i < n; i++ {
		signals[i] = makeSignal(i)
	}
	transformed := make([]signal, n)
	for i := int32(0); i < n; i++ {
		transformed[i] = transform(signals[i])
	}
	var checksum, evals, puCount, paCount, scCount int32
	for _, sig := range transformed {
		v, ev, pu, pa, sc := evalSignal(sig)
		checksum = (checksum*31 + v) % 1000003
		evals += ev
		puCount += pu
		paCount += pa
		scCount += sc
	}
	fmt.Printf("checksum=%d evals=%d pulse=%d pair=%d scale=%d\n",
		checksum, evals, puCount, paCount, scCount)
}
