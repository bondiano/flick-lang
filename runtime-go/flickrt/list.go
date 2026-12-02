package flickrt

// Lists are immutable []Value: an operation returns a new slice, or the
// same one when nothing changes. Callbacks are curried Flick functions.

func ListMap(fb *Fiber, f, xs Value) Value {
	in := List(xs)
	out := make([]Value, len(in))
	for i, x := range in {
		out[i] = Apply(fb, f, x)
	}
	return out
}

func ListMapIndexed(fb *Fiber, f, xs Value) Value {
	in := List(xs)
	out := make([]Value, len(in))
	for i, x := range in {
		out[i] = Apply2(fb, f, int32(i), x)
	}
	return out
}

// ListEachEffect runs the task of `f` of each element.
func ListEachEffect(fb *Fiber, f, xs Value) Value {
	for _, x := range List(xs) {
		Run(fb, Apply(fb, f, x))
	}
	return Unit
}

func ListFold(fb *Fiber, f, init, xs Value) Value {
	acc := init
	for _, x := range List(xs) {
		acc = Apply2(fb, f, acc, x)
	}
	return acc
}

// ListFoldEffect runs the task of `f` of the result so far and each
// element, in order.
func ListFoldEffect(fb *Fiber, f, init, xs Value) Value {
	acc := init
	for _, x := range List(xs) {
		acc = Run(fb, Apply2(fb, f, acc, x))
	}
	return acc
}

func ListFoldRight(fb *Fiber, f, init, xs Value) Value {
	in := List(xs)
	acc := init
	for i := len(in) - 1; i >= 0; i-- {
		acc = Apply2(fb, f, in[i], acc)
	}
	return acc
}

func ListFilter(fb *Fiber, p, xs Value) Value {
	out := []Value{}
	for _, x := range List(xs) {
		if Bool(Apply(fb, p, x)) {
			out = append(out, x)
		}
	}
	return out
}

func ListFilterMap(fb *Fiber, f, xs Value) Value {
	out := []Value{}
	for _, x := range List(xs) {
		if o := Apply(fb, f, x); IsSome(o) {
			out = append(out, UnwrapSome(o))
		}
	}
	return out
}

func ListFlatMap(fb *Fiber, f, xs Value) Value {
	out := []Value{}
	for _, x := range List(xs) {
		out = append(out, List(Apply(fb, f, x))...)
	}
	return out
}

// ListMap2 is `Applicative.map2` of lists: every pair, the first list
// outermost.
func ListMap2(fb *Fiber, f, xs, ys Value) Value {
	out := []Value{}
	for _, x := range List(xs) {
		for _, y := range List(ys) {
			out = append(out, Apply2(fb, f, x, y))
		}
	}
	return out
}

func OptionMap2(fb *Fiber, f, x, y Value) Value {
	if IsSome(x) && IsSome(y) {
		return Some(Apply2(fb, f, UnwrapSome(x), UnwrapSome(y)))
	}
	return None
}

func ResultMap2(fb *Fiber, f, x, y Value) Value {
	a, b := x.(*Data), y.(*Data)
	switch {
	case a.Tag == "Failure":
		return a
	case b.Tag == "Failure":
		return b
	}
	return Ok(Apply2(fb, f, a.Fields()[0], b.Fields()[0]))
}

func ListFind(fb *Fiber, p, xs Value) Value {
	for _, x := range List(xs) {
		if Bool(Apply(fb, p, x)) {
			return Some(x)
		}
	}
	return None
}

func ListFindIndex(fb *Fiber, p, xs Value) Opt[int32] {
	for i, x := range List(xs) {
		if Bool(Apply(fb, p, x)) {
			return Opt[int32]{Val: int32(i), Ok: true}
		}
	}
	return Opt[int32]{}
}

func ListAny(fb *Fiber, p, xs Value) bool {
	for _, x := range List(xs) {
		if Bool(Apply(fb, p, x)) {
			return true
		}
	}
	return false
}

func ListAll(fb *Fiber, p, xs Value) bool {
	for _, x := range List(xs) {
		if !Bool(Apply(fb, p, x)) {
			return false
		}
	}
	return true
}

func ListPartition(fb *Fiber, p, xs Value) Value {
	yes, no := []Value{}, []Value{}
	for _, x := range List(xs) {
		if Bool(Apply(fb, p, x)) {
			yes = append(yes, x)
		} else {
			no = append(no, x)
		}
	}
	return []Value{yes, no}
}

// ListSortBy is a stable sort on a copy.
func ListSortBy(fb *Fiber, cmp, xs Value) Value {
	out := append([]Value{}, List(xs)...)
	lt := LT.(*Data).Tag
	sortStable(out, func(a, b Value) bool { return Apply2(fb, cmp, a, b).(*Data).Tag == lt })
	return out
}

func ListEqualsWith(a, b Value, eq func(x, y Value) bool) bool {
	xs, ys := List(a), List(b)
	if len(xs) != len(ys) {
		return false
	}
	for i := range xs {
		if !eq(xs[i], ys[i]) {
			return false
		}
	}
	return true
}

func ListCompareWith(a, b Value, cmp func(x, y Value) int8) int8 {
	xs, ys := List(a), List(b)
	for i := 0; i < len(xs) && i < len(ys); i++ {
		if o := cmp(xs[i], ys[i]); o != 0 {
			return o
		}
	}
	switch {
	case len(xs) < len(ys):
		return -1
	case len(xs) > len(ys):
		return 1
	default:
		return 0
	}
}

// sortStable sorts `xs` in place and keeps the order of equal elements: a
// merge sort from runs of eight into one buffer. The order of a list is a
// Flick function, so what counts is how few times it is asked; a sort in
// place asks more and moves more.
func sortStable(xs []Value, less func(a, b Value) bool) {
	const run = 8
	n := len(xs)
	for lo := 0; lo < n; lo += run {
		for i := lo + 1; i < min(lo+run, n); i++ {
			for j := i; j > lo && less(xs[j], xs[j-1]); j-- {
				xs[j], xs[j-1] = xs[j-1], xs[j]
			}
		}
	}
	if n <= run {
		return
	}
	from, to := xs, make([]Value, n)
	for width := run; width < n; width *= 2 {
		for lo := 0; lo < n; lo += 2 * width {
			mid, hi := min(lo+width, n), min(lo+2*width, n)
			if mid == hi || !less(from[mid], from[mid-1]) {
				// halves already in order, as in a list sorted before: one question
				copy(to[lo:hi], from[lo:hi])
				continue
			}
			i, j, k := lo, mid, lo
			for ; i < mid && j < hi; k++ {
				// the right one goes first only when it is less: equal ones keep their order
				if less(from[j], from[i]) {
					to[k] = from[j]
					j++
				} else {
					to[k] = from[i]
					i++
				}
			}
			k += copy(to[k:], from[i:mid])
			copy(to[k:], from[j:hi])
		}
		from, to = to, from
	}
	if &from[0] != &xs[0] {
		copy(xs, from)
	}
}

func ListLength(xs Value) int32 { return int32(len(List(xs))) }

func ListGet(i int32, xs Value) Value {
	in, k := List(xs), int(i)
	if k < 0 || k >= len(in) {
		return None
	}
	return Some(in[k])
}

func ListSet(i, x, xs Value) Value {
	in, k := List(xs), int(i.(int32))
	if k < 0 || k >= len(in) {
		return xs
	}
	out := append([]Value{}, in...)
	out[k] = x
	return out
}

func ListSingleton(x Value) Value { return []Value{x} }

func ListRepeat(n, x Value) Value {
	out := make([]Value, max(0, int(n.(int32))))
	for i := range out {
		out[i] = x
	}
	return out
}

func ListRange(a, b int32) Value {
	out := make([]Value, 0, max(0, int(b)-int(a)))
	for x := a; x < b; x++ {
		out = append(out, x)
	}
	return out
}

func ListInitialize(fb *Fiber, n, f Value) Value {
	out := make([]Value, max(0, int(n.(int32))))
	for i := range out {
		out[i] = Apply(fb, f, int32(i))
	}
	return out
}

func ListReverse(xs Value) Value {
	in := List(xs)
	out := make([]Value, len(in))
	for i, x := range in {
		out[len(in)-1-i] = x
	}
	return out
}

func ListConcatAll(xss Value) Value {
	out := []Value{}
	for _, xs := range List(xss) {
		out = append(out, List(xs)...)
	}
	return out
}

// clip is JS `slice`'s reading of a position.
func clip(i int32, n int) int { return position(i, n, true) }

func ListTake(n int32, xs Value) Value {
	in := List(xs)
	return in[:max(0, min(int(n), len(in)))]
}

func ListDrop(n int32, xs Value) Value {
	in := List(xs)
	return in[max(0, min(int(n), len(in))):]
}

func ListSlice(start, end int32, xs Value) Value {
	in := List(xs)
	from, to := clip(start, len(in)), clip(end, len(in))
	if from >= to {
		return []Value{}
	}
	return in[from:to]
}

func ListZip(xs, ys Value) Value {
	a, b := List(xs), List(ys)
	n := min(len(a), len(b))
	out := make([]Value, n)
	for i := 0; i < n; i++ {
		out[i] = []Value{a[i], b[i]}
	}
	return out
}

func ListUnzip(pairs Value) Value {
	in := List(pairs)
	as, bs := make([]Value, len(in)), make([]Value, len(in))
	for i, p := range in {
		as[i], bs[i] = At(p, 0), At(p, 1)
	}
	return []Value{as, bs}
}
