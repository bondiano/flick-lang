package flickrt

import (
	"math"
	"slices"
	"strings"
)

// Search, slicing, tuple-pairing, and stable sorting over typed `[]T` slices.

func ListAnySlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) bool {
	for _, x := range xs {
		if pred(fb, x) {
			return true
		}
	}
	return false
}

func ListAllSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) bool {
	for _, x := range xs {
		if !pred(fb, x) {
			return false
		}
	}
	return true
}

func ListCountBySlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) int32 {
	n := int32(0)
	for _, x := range xs {
		if pred(fb, x) {
			n++
		}
	}
	return n
}

func ListFindOpt[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) Opt[T] {
	for _, x := range xs {
		if pred(fb, x) {
			return Opt[T]{Val: x, Ok: true}
		}
	}
	return Opt[T]{}
}

func ListFindBool(fb *Fiber, xs []bool, pred func(*Fiber, bool) bool) OptBool {
	for _, x := range xs {
		if pred(fb, x) {
			return SomeBool(x)
		}
	}
	return OptBoolNone
}

func ListFindRef[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool, box func(T) Value) OptRef {
	for _, x := range xs {
		if pred(fb, x) {
			return SomeRef(box(x))
		}
	}
	return NoneRef
}

func ListFindLastOpt[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) Opt[T] {
	for i := len(xs) - 1; i >= 0; i-- {
		if pred(fb, xs[i]) {
			return Opt[T]{Val: xs[i], Ok: true}
		}
	}
	return Opt[T]{}
}

func ListFindLastBool(fb *Fiber, xs []bool, pred func(*Fiber, bool) bool) OptBool {
	for i := len(xs) - 1; i >= 0; i-- {
		if pred(fb, xs[i]) {
			return SomeBool(xs[i])
		}
	}
	return OptBoolNone
}

func ListFindLastRef[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool, box func(T) Value) OptRef {
	for i := len(xs) - 1; i >= 0; i-- {
		if pred(fb, xs[i]) {
			return SomeRef(box(xs[i]))
		}
	}
	return NoneRef
}

func ListFindIndexSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) Opt[int32] {
	for i, x := range xs {
		if pred(fb, x) {
			return Opt[int32]{Val: int32(i), Ok: true}
		}
	}
	return Opt[int32]{}
}

func ListFindLastIndexSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) Opt[int32] {
	for i := len(xs) - 1; i >= 0; i-- {
		if pred(fb, xs[i]) {
			return Opt[int32]{Val: int32(i), Ok: true}
		}
	}
	return Opt[int32]{}
}

func ListGetOpt[T any](i int32, xs []T) Opt[T] {
	idx := int(i)
	if idx < 0 || idx >= len(xs) {
		return Opt[T]{}
	}
	return Opt[T]{Val: xs[idx], Ok: true}
}

func ListGetBool(i int32, xs []bool) OptBool {
	idx := int(i)
	if idx < 0 || idx >= len(xs) {
		return OptBoolNone
	}
	return SomeBool(xs[idx])
}

func ListGetRef[T any](i int32, xs []T, box func(T) Value) OptRef {
	idx := int(i)
	if idx < 0 || idx >= len(xs) {
		return NoneRef
	}
	return SomeRef(box(xs[idx]))
}

func ListSetSlice[T any](i int32, v T, xs []T) []T {
	idx := int(i)
	if idx < 0 || idx >= len(xs) {
		if xs == nil {
			return []T{}
		}
		return xs
	}
	out := make([]T, len(xs))
	copy(out, xs)
	out[idx] = v
	return out
}

func ListTakeSlice[T any](n int32, xs []T) []T {
	if n <= 0 || len(xs) == 0 {
		return []T{}
	}
	k := min(int(n), len(xs))
	return xs[:k:k]
}

func ListDropSlice[T any](n int32, xs []T) []T {
	if n <= 0 {
		if xs == nil {
			return []T{}
		}
		return xs
	}
	k := int(n)
	if k >= len(xs) {
		return []T{}
	}
	return xs[k:]
}

func ListSliceRange[T any](start, end int32, xs []T) []T {
	n := len(xs)
	from := int(start)
	if from < 0 {
		from = max(0, n+from)
	} else if from > n {
		from = n
	}
	to := int(end)
	if to < 0 {
		to = max(0, n+to)
	} else if to > n {
		to = n
	}
	if from >= to {
		return []T{}
	}
	return xs[from:to:to]
}

func ListTailSlice[T any](xs []T) Opt[[]T] {
	if len(xs) == 0 {
		return Opt[[]T]{}
	}
	return Opt[[]T]{Val: xs[1:], Ok: true}
}

func ListInitSlice[T any](xs []T) Opt[[]T] {
	if len(xs) == 0 {
		return Opt[[]T]{}
	}
	k := len(xs) - 1
	return Opt[[]T]{Val: xs[:k:k], Ok: true}
}

func ListTakeRightSlice[T any](n int32, xs []T) []T {
	c := max(0, int(n))
	k := len(xs) - min(c, len(xs))
	if k >= len(xs) {
		return []T{}
	}
	return xs[k:]
}

func ListDropRightSlice[T any](n int32, xs []T) []T {
	c := max(0, int(n))
	k := len(xs) - min(c, len(xs))
	if k <= 0 {
		return []T{}
	}
	return xs[:k:k]
}

func spanIndexSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) int {
	i := 0
	for i < len(xs) && pred(fb, xs[i]) {
		i++
	}
	return i
}

func ListTakeWhileSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) []T {
	k := spanIndexSlice(fb, xs, pred)
	if k == 0 {
		return []T{}
	}
	return xs[:k:k]
}

func ListDropWhileSlice[T any](fb *Fiber, xs []T, pred func(*Fiber, T) bool) []T {
	k := spanIndexSlice(fb, xs, pred)
	if k >= len(xs) {
		return []T{}
	}
	return xs[k:]
}

func ListSpanSlice[T, Out any](fb *Fiber, xs []T, pred func(*Fiber, T) bool, pack func([]T, []T) Out) Out {
	k := spanIndexSlice(fb, xs, pred)
	var left, right []T
	if k == 0 {
		left = []T{}
	} else {
		left = xs[:k:k]
	}
	if k >= len(xs) {
		right = []T{}
	} else {
		right = xs[k:]
	}
	return pack(left, right)
}

func ListSplitAtSlice[T, Out any](n int32, xs []T, pack func([]T, []T) Out) Out {
	k := min(max(0, int(n)), len(xs))
	var left, right []T
	if k == 0 {
		left = []T{}
	} else {
		left = xs[:k:k]
	}
	if k >= len(xs) {
		right = []T{}
	} else {
		right = xs[k:]
	}
	return pack(left, right)
}

func ListZipSlice[A, B, P any](xs []A, ys []B, pair func(A, B) P) []P {
	n := min(len(xs), len(ys))
	out := make([]P, n)
	for i := range n {
		out[i] = pair(xs[i], ys[i])
	}
	return out
}

func ListZipWithSlice[A, B, C any](fb *Fiber, xs []A, ys []B, f func(*Fiber, A, B) C) []C {
	n := min(len(xs), len(ys))
	out := make([]C, n)
	for i := range n {
		out[i] = f(fb, xs[i], ys[i])
	}
	return out
}

func ListUnzipSlice[P, A, B, Out any](xs []P, left func(P) A, right func(P) B, pack func([]A, []B) Out) Out {
	as := make([]A, len(xs))
	bs := make([]B, len(xs))
	for i, p := range xs {
		as[i] = left(p)
		bs[i] = right(p)
	}
	return pack(as, bs)
}

func ListPartitionSlice[T, Out any](fb *Fiber, xs []T, pred func(*Fiber, T) bool, pack func([]T, []T) Out) Out {
	yes := []T{}
	no := []T{}
	for _, x := range xs {
		if pred(fb, x) {
			yes = append(yes, x)
		} else {
			no = append(no, x)
		}
	}
	return pack(yes, no)
}

// ListSortOrdered sorts integer or Ordering slices via Go's native `<` pdqsort.
func ListSortOrdered[T ~int8 | ~int16 | ~int32 | ~int64 | ~uint8 | ~uint16 | ~uint32 | ~uint64](xs []T) []T {
	if len(xs) == 0 {
		return []T{}
	}
	out := make([]T, len(xs))
	copy(out, xs)
	if len(out) > 1 {
		slices.Sort(out)
	}
	return out
}

// ListSortSlice returns a new stably sorted slice without mutating `xs`.
func ListSortSlice[T any](xs []T, cmp func(a, b T) int) []T {
	if len(xs) == 0 {
		return []T{}
	}
	out := make([]T, len(xs))
	copy(out, xs)
	if len(out) > 1 {
		slices.SortStableFunc(out, cmp)
	}
	return out
}

func ListSortSliceFiber[T any](fb *Fiber, xs []T, cmp func(*Fiber, T, T) int) []T {
	if len(xs) == 0 {
		return []T{}
	}
	out := make([]T, len(xs))
	copy(out, xs)
	if len(out) > 1 {
		slices.SortStableFunc(out, func(a, b T) int { return cmp(fb, a, b) })
	}
	return out
}

func ListIntersperseSlice[T any](sep T, xs []T) []T {
	if len(xs) == 0 {
		return []T{}
	}
	out := make([]T, 2*len(xs)-1)
	for i, x := range xs {
		if i > 0 {
			out[2*i-1] = sep
		}
		out[2*i] = x
	}
	return out
}

func ListChunksOfSlice[T any](n int32, xs []T) [][]T {
	size := max(1, max(0, int(n)))
	out := [][]T{}
	for i := 0; i < len(xs); i += size {
		end := min(i+size, len(xs))
		out = append(out, xs[i:end:end])
	}
	return out
}

func ListSplitGroupsSlice[T any](n int32, xs []T) [][]T {
	c := max(1, max(0, int(n)))
	size := int(math.Ceil(float64(len(xs)) / float64(c)))
	return ListChunksOfSlice(int32(size), xs)
}

func ListWindowSlice[T any](n int32, xs []T) [][]T {
	size := max(0, int(n))
	out := [][]T{}
	if size == 0 || size > len(xs) {
		return out
	}
	for i := 0; i+size <= len(xs); i++ {
		end := i + size
		out = append(out, xs[i:end:end])
	}
	return out
}

func ListRemoveSlice[T any](i int32, xs []T) []T {
	k := int(i)
	if k < 0 || k >= len(xs) {
		out := make([]T, len(xs))
		copy(out, xs)
		return out
	}
	return ListConcatSlice(xs[:k], xs[k+1:])
}

func ListPadSlice[T any](n int32, fill T, xs []T) []T {
	size := max(0, int(n))
	if len(xs) >= size {
		if size == 0 {
			return []T{}
		}
		return xs[:size:size]
	}
	out := make([]T, size)
	copy(out, xs)
	for i := len(xs); i < size; i++ {
		out[i] = fill
	}
	return out
}

func ListRotateSlice[T any](n int32, xs []T) []T {
	if len(xs) == 0 {
		return []T{}
	}
	m := int(n) % len(xs)
	if m < 0 {
		m += len(xs)
	}
	return ListConcatSlice(xs[len(xs)-m:], xs[:len(xs)-m])
}

func ListMapAccumSlice[S, A, B, Step, Out any](
	fb *Fiber,
	init S,
	xs []A,
	step func(*Fiber, S, A) Step,
	unpack func(Step) (S, B),
	pack func(S, []B) Out,
) Out {
	acc := init
	out := make([]B, len(xs))
	for i, x := range xs {
		acc, out[i] = unpack(step(fb, acc, x))
	}
	return pack(acc, out)
}

func StringJoinSlice(sep string, strs []string) string {
	split := lone(sep)
	for _, s := range strs {
		if split {
			break
		}
		split = lone(s)
	}
	if !split {
		return strings.Join(strs, sep)
	}
	var units []uint16
	for i, p := range strs {
		if i > 0 {
			units = append(units, utf16Units(sep)...)
		}
		units = append(units, utf16Units(p)...)
	}
	return fromUnits(units)
}
