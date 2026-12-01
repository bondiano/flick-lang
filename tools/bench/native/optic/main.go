// Hand-written Go counterpart of tools/bench/optic.fl.
// Algorithm differences: Go has no standard optics package, so Lens, Prism,
// Optional and Traversal are written as typed generic Go structs of functions,
// and `rounds` uses a Go `for` loop.
package main

import "fmt"

type point struct {
	x int32
	y int32
}

type shape struct {
	id     int32
	corner point
	tags   []int32
}

type issue struct {
	message string
	path    string
}

type schemaError struct {
	issues []issue
}

type result[E, A any] struct {
	val  A
	err  E
	isOk bool
}

func okRes[E, A any](v A) result[E, A]  { return result[E, A]{val: v, isOk: true} }
func errRes[E, A any](e E) result[E, A] { return result[E, A]{err: e} }

func resBind[E, A, B any](f func(A) result[E, B], r result[E, A]) result[E, B] {
	if !r.isOk {
		return errRes[E, B](r.err)
	}
	return f(r.val)
}

func resMapErr[E, F, A any](f func(E) F, r result[E, A]) result[F, A] {
	if r.isOk {
		return okRes[F](r.val)
	}
	return errRes[F, A](f(r.err))
}

type lens[S, A any] struct {
	read  func(S) A
	write func(A, S) S
}

type prism[S, A any] struct {
	find  func(S) result[string, A]
	build func(A) S
}

type optional[S, A any] struct {
	find  func(S) result[string, A]
	write func(A, S) result[string, S]
}

type traversal[S, A any] struct {
	opt optional[S, []A]
}

func makeLens[S, A any](get func(S) A, replace func(A, S) S) lens[S, A] {
	return lens[S, A]{read: get, write: replace}
}

func makePrism[S, A any](get func(S) result[string, A], set func(A) S) prism[S, A] {
	return prism[S, A]{find: get, build: set}
}

func composeLens[S, A, B any](inner lens[A, B], outer lens[S, A]) lens[S, B] {
	return lens[S, B]{
		read:  func(whole S) B { return inner.read(outer.read(whole)) },
		write: func(part B, whole S) S { return outer.write(inner.write(part, outer.read(whole)), whole) },
	}
}

func lensOptional[S, A any](l lens[S, A]) optional[S, A] {
	return optional[S, A]{
		find:  func(whole S) result[string, A] { return okRes[string](l.read(whole)) },
		write: func(part A, whole S) result[string, S] { return okRes[string](l.write(part, whole)) },
	}
}

func prismOptional[S, A any](p prism[S, A]) optional[S, A] {
	return optional[S, A]{
		find:  p.find,
		write: func(part A, _ S) result[string, S] { return okRes[string](p.build(part)) },
	}
}

func compose[S, A, B any](inner optional[A, B], outer optional[S, A]) optional[S, B] {
	return optional[S, B]{
		find: func(whole S) result[string, B] {
			return resBind(inner.find, outer.find(whole))
		},
		write: func(part B, whole S) result[string, S] {
			r1 := resBind(func(mid A) result[string, A] { return inner.write(part, mid) }, outer.find(whole))
			return resBind(func(mid A) result[string, S] { return outer.write(mid, whole) }, r1)
		},
	}
}

func makeTraversal[S, A any](o optional[S, []A]) traversal[S, A] {
	return traversal[S, A]{opt: o}
}

func rootErr(msg string) schemaError {
	return schemaError{issues: []issue{{message: msg, path: "(root)"}}}
}

func opticGet[S, A any](l lens[S, A], whole S) A {
	return l.read(whole)
}

func getResult[S, A any](o optional[S, A], whole S) result[schemaError, A] {
	return resMapErr(rootErr, o.find(whole))
}

func replaceResult[S, A any](o optional[S, A], part A, whole S) result[schemaError, S] {
	found := o.find(whole)
	written := resBind(func(_ A) result[string, S] { return o.write(part, whole) }, found)
	return resMapErr(rootErr, written)
}

func replace[S, A any](o optional[S, A], part A, whole S) S {
	r := replaceResult(o, part, whole)
	if r.isOk {
		return r.val
	}
	return whole
}

func modify[S, A any](o optional[S, A], f func(A) A, whole S) S {
	r := o.find(whole)
	if r.isOk {
		return replace(o, f(r.val), whole)
	}
	return whole
}

func getAll[S, A any](t traversal[S, A], whole S) []A {
	r := t.opt.find(whole)
	if r.isOk {
		return r.val
	}
	return []A{}
}

func modifyAll[S, A any](t traversal[S, A], f func(A) A, whole S) S {
	return modify(t.opt, func(xs []A) []A {
		out := make([]A, len(xs))
		for i, x := range xs {
			out[i] = f(x)
		}
		return out
	}, whole)
}

const size int32 = 200000

var (
	corner = makeLens(
		func(s shape) point { return s.corner },
		func(p point, s shape) shape { return shape{id: s.id, corner: p, tags: s.tags} },
	)
	xOf = makeLens(
		func(p point) int32 { return p.x },
		func(x int32, p point) point { return point{x: x, y: p.y} },
	)
	cornerX = composeLens(xOf, corner)
	even    = makePrism(
		func(n int32) result[string, int32] {
			if n%2 == 0 {
				return okRes[string](n)
			}
			return errRes[string, int32]("odd")
		},
		func(n int32) int32 { return n },
	)
	evenX = compose(prismOptional(even), lensOptional(cornerX))
	tags  = makeTraversal(lensOptional(makeLens(
		func(s shape) []int32 { return s.tags },
		func(ts []int32, s shape) shape { return shape{id: s.id, corner: s.corner, tags: ts} },
	)))
)

func makeShapes(seed int32) []shape {
	out := make([]shape, size)
	for i := int32(0); i < size; i++ {
		x := (i*1103515245 + seed) % 1000003
		out[i] = shape{
			id:     i,
			corner: point{x: x, y: x % 97},
			tags:   []int32{x % 5, x % 7, x % 11},
		}
	}
	return out
}

func one(s shape) int32 {
	moved := replace(lensOptional(cornerX), opticGet(cornerX, s)+1, s)
	halved := modify(evenX, func(x int32) int32 { return x / 2 }, moved)
	tagged := modifyAll(tags, func(t int32) int32 { return t + 1 }, halved)
	var read int32 = 1
	if r := getResult(evenX, tagged); r.isOk {
		read = r.val
	}
	var tagSum int32
	for _, t := range getAll(tags, tagged) {
		tagSum += t
	}
	return read + opticGet(cornerX, tagged) + tagSum
}

func rounds(left, acc int32) int32 {
	for left != 0 {
		var sum int32
		for _, s := range makeShapes(left) {
			sum += one(s)
		}
		acc += sum
		left--
	}
	return acc
}

func main() {
	fmt.Println(rounds(3, 0))
}
