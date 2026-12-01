// Hand-written Go counterpart of tools/bench/option.fl.
// Algorithm differences: Go has no standard `Option` type, so optional values
// and their combinators are written over a generic value struct `opt[T]`, with
// `rounds` written as a Go `for` loop.
package main

import "fmt"

type opt[T any] struct {
	val T
	ok  bool
}

type res[E, A any] struct {
	val  A
	err  E
	isOk bool
}

type pair[A, B any] struct {
	first  A
	second B
}

func some[T any](v T) opt[T]         { return opt[T]{val: v, ok: true} }
func none[T any]() opt[T]            { return opt[T]{} }
func okRes[E, A any](v A) res[E, A]  { return res[E, A]{val: v, isOk: true} }
func errRes[E, A any](e E) res[E, A] { return res[E, A]{err: e} }
func isSome[T any](o opt[T]) bool    { return o.ok }
func isNone[T any](o opt[T]) bool    { return !o.ok }
func withDefault[T any](d T, o opt[T]) T {
	if o.ok {
		return o.val
	}
	return d
}

func optMap[A, B any](f func(A) B, o opt[A]) opt[B] {
	if !o.ok {
		return none[B]()
	}
	return some(f(o.val))
}

func optBind[A, B any](f func(A) opt[B], o opt[A]) opt[B] {
	if !o.ok {
		return none[B]()
	}
	return f(o.val)
}

func filter[A any](p func(A) bool, o opt[A]) opt[A] {
	if o.ok && p(o.val) {
		return o
	}
	return none[A]()
}

func liftPredicate[A any](p func(A) bool, x A) opt[A] {
	if p(x) {
		return some(x)
	}
	return none[A]()
}

func tap[A, X any](f func(A) opt[X], o opt[A]) opt[A] {
	if o.ok && isSome(f(o.val)) {
		return o
	}
	return none[A]()
}

func zipWith[A, B, D any](that opt[B], f func(A, B) D, self opt[A]) opt[D] {
	if self.ok && that.ok {
		return some(f(self.val, that.val))
	}
	return none[D]()
}

func zipLeft[A, X any](that opt[X], self opt[A]) opt[A] {
	return zipWith(that, func(a A, _ X) A { return a }, self)
}

func zipRight[X, B any](that opt[B], self opt[X]) opt[B] {
	if !self.ok {
		return none[B]()
	}
	return that
}

func product[A, B any](that opt[B], self opt[A]) opt[pair[A, B]] {
	return zipWith(that, func(a A, b B) pair[A, B] { return pair[A, B]{first: a, second: b} }, self)
}

func asOpt[A, B any](replacement B, self opt[A]) opt[B] {
	return optMap(func(_ A) B { return replacement }, self)
}

func asVoid[A any](self opt[A]) opt[struct{}] {
	return asOpt[A, struct{}](struct{}{}, self)
}

func orElseSome[A any](fallback func() A, self opt[A]) opt[A] {
	if self.ok {
		return self
	}
	return some(fallback())
}

func filterMap[A, E, B any](f func(A) res[E, B], self opt[A]) opt[B] {
	if !self.ok {
		return none[B]()
	}
	r := f(self.val)
	if r.isOk {
		return some(r.val)
	}
	return none[B]()
}

func lift2[A, B, C any](f func(A, B) C, that opt[B], self opt[A]) opt[C] {
	return zipWith(that, f, self)
}

func partitionMap[A, B, D any](f func(A) res[B, D], self opt[A]) (opt[D], opt[B]) {
	if !self.ok {
		return none[D](), none[B]()
	}
	r := f(self.val)
	if r.isOk {
		return some(r.val), none[B]()
	}
	return none[D](), some(r.err)
}

func orElseResult[A, B any](that func() opt[B], self opt[A]) opt[res[A, B]] {
	if !self.ok {
		return optMap(func(b B) res[A, B] { return okRes[A](b) }, that())
	}
	return some(errRes[A, B](self.val))
}

func flatten[A any](self opt[opt[A]]) opt[A] {
	return optBind(func(inner opt[A]) opt[A] { return inner }, self)
}

func composeK[A, B, C any](g func(B) opt[C], f func(A) opt[B], x A) opt[C] {
	return optBind(g, f(x))
}

func exists[A any](p func(A) bool, self opt[A]) bool {
	return self.ok && p(self.val)
}

func contains[A comparable](x A, self opt[A]) bool {
	return self.ok && self.val == x
}

func matchOpt[A, B any](onNone func() B, onSome func(A) B, self opt[A]) B {
	if !self.ok {
		return onNone()
	}
	return onSome(self.val)
}

func reduceCompact[A, B any](initial B, f func(B, A) B, xs []opt[A]) B {
	acc := initial
	for _, o := range xs {
		if o.ok {
			acc = f(acc, o.val)
		}
	}
	return acc
}

func firstSomeOf[A any](xs []opt[A]) opt[A] {
	for _, o := range xs {
		if o.ok {
			return o
		}
	}
	return none[A]()
}

func all[A any](xs []opt[A]) opt[[]A] {
	for _, o := range xs {
		if !o.ok {
			return none[[]A]()
		}
	}
	out := make([]A, 0, len(xs))
	for _, o := range xs {
		if o.ok {
			out = append(out, o.val)
		}
	}
	return some(out)
}

const size int32 = 300000

func makeOptions(seed int32) []opt[int32] {
	out := make([]opt[int32], size)
	for i := int32(0); i < size; i++ {
		x := (i*1103515245 + seed) % 1000003
		if x%3 != 0 {
			out[i] = some(x)
		}
	}
	return out
}

func halve(x int32) res[string, int32] {
	if x%2 == 0 {
		return okRes[string](x / 2)
	}
	return errRes[string, int32]("odd")
}

func one(value opt[int32]) int32 {
	kept := tap(
		func(x int32) opt[int32] { return liftPredicate(func(y int32) bool { return y > 10 }, x) },
		filter(func(x int32) bool { return x%5 != 0 }, value),
	)
	summed := zipRight(
		some[int32](7),
		zipLeft(
			some(struct{}{}),
			zipWith(some[int32](3), func(a, b int32) int32 { return a + b }, kept),
		),
	)
	paired := orElseSome(
		func() int32 { return 13 },
		asOpt[pair[int32, int32], int32](11, product(some[int32](2), value)),
	)
	halved := lift2(func(a, b int32) int32 { return a - b }, some[int32](1), filterMap(halve, value))
	evens, odds := partitionMap(halve, value)
	nested := flatten(some(orElseResult[int32, int32](func() opt[int32] { return some[int32](5) }, value)))
	chained := composeK(
		func(x int32) opt[int32] { return some(x + 1) },
		func(x int32) opt[int32] { return liftPredicate(func(y int32) bool { return y%7 != 0 }, x) },
		21,
	)
	var found int32
	if exists(func(x int32) bool { return x%2 == 1 }, value) && contains[int32](17, summed) {
		found = 1
	}
	var nestedScore int32 = 4
	if isSome(nested) {
		nestedScore = 3
	}
	var voidScore int32
	if isSome(asVoid(value)) {
		voidScore = 1
	}
	return withDefault(0, summed) +
		withDefault(0, paired) +
		withDefault(0, halved) +
		matchOpt(func() int32 { return 1 }, func(x int32) int32 { return x % 3 }, evens) +
		matchOpt(func() int32 { return 2 }, func(x string) int32 { return int32(len(x)) }, odds) +
		nestedScore +
		withDefault(0, chained) +
		voidScore +
		found
}

func round(seed int32) int32 {
	xs := makeOptions(seed)
	var each int32
	for _, x := range xs {
		each += one(x)
	}
	total := reduceCompact[int32, int32](0, func(acc, x int32) int32 { return acc + x }, xs)
	first := withDefault(0, firstSomeOf(xs))
	filled := make([]opt[int32], len(xs))
	for i, x := range xs {
		filled[i] = orElseSome(func() int32 { return 1 }, x)
	}
	whole := all(filled)
	count := withDefault(0, optMap(func(vs []int32) int32 { return int32(len(vs)) }, whole))
	var noneScore int32
	if isNone(all(xs)) {
		noneScore = 1
	}
	return each + total + first + count + noneScore
}

func rounds(left, acc int32) int32 {
	for left != 0 {
		acc += round(left)
		left--
	}
	return acc
}

func main() {
	fmt.Println(rounds(3, 0))
}
