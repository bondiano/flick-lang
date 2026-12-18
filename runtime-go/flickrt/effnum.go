package flickrt

import "math"

// The `Number`, `BigInt` and `BigDecimal` functions the standard library
// binds. A data-last function, `f(a)(self)`, takes `a`, then `self`.

// numberOrderFloat is the order of numbers: NaN is less than every other number
// and equal to itself, and -0 equals 0.
func numberOrderFloat(x, y float64) int {
	switch {
	case x == y, math.IsNaN(x) && math.IsNaN(y):
		return 0
	case math.IsNaN(x), x < y:
		return -1
	}
	return 1
}

func numberCompare(a, b float64) int {
	return numberOrderFloat(a, b)
}

// The comparisons of an order.
func less(o func(a, b Value) int, a, self Value) Value      { return o(self, a) == -1 }
func lessEq(o func(a, b Value) int, a, self Value) Value    { return o(self, a) != 1 }
func greater(o func(a, b Value) int, a, self Value) Value   { return o(self, a) == 1 }
func greaterEq(o func(a, b Value) int, a, self Value) Value { return o(self, a) != -1 }

func orderMin(o func(a, b Value) int, self, that Value) Value {
	if o(self, that) < 1 {
		return self
	}
	return that
}

func orderMax(o func(a, b Value) int, self, that Value) Value {
	if o(self, that) > -1 {
		return self
	}
	return that
}

func bounds(options Value) (Value, Value) {
	r := options.(RecordView)
	return r.Get("minimum"), r.Get("maximum")
}

func between(o func(a, b Value) int, options, self Value) Value {
	lo, hi := bounds(options)
	return o(self, lo) != -1 && o(self, hi) != 1
}

func clamp(o func(a, b Value) int, options, self Value) Value {
	lo, hi := bounds(options)
	return orderMin(o, hi, orderMax(o, lo, self))
}

func numberMinFloat(self, that float64) float64 {
	if numberOrderFloat(self, that) < 1 {
		return self
	}
	return that
}

func numberMaxFloat(self, that float64) float64 {
	if numberOrderFloat(self, that) > -1 {
		return self
	}
	return that
}

func NumberMin(a, self float64) float64      { return numberMinFloat(self, a) }
func NumberMax(a, self float64) float64      { return numberMaxFloat(self, a) }
func NumberSum(a, self float64) float64      { return self + a }
func NumberSubtract(a, self float64) float64 { return self - a }
func NumberMultiply(a, self float64) float64 { return self * a }
func NumberIncrement(n float64) float64      { return n + 1 }
func NumberDecrement(n float64) float64      { return n - 1 }
func NumberLess(a, self float64) bool        { return numberOrderFloat(self, a) == -1 }
func NumberLessEq(a, self float64) bool      { return numberOrderFloat(self, a) != 1 }
func NumberGreater(a, self float64) bool     { return numberOrderFloat(self, a) == 1 }
func NumberGreaterEq(a, self float64) bool   { return numberOrderFloat(self, a) != -1 }
func NumberBetween(options Value, x float64) bool {
	lo, hi := bounds(options)
	return numberOrderFloat(x, lo.(float64)) != -1 && numberOrderFloat(x, hi.(float64)) != 1
}
func NumberClamp(options Value, x float64) float64 {
	lo, hi := bounds(options)
	return numberMinFloat(hi.(float64), numberMaxFloat(lo.(float64), x))
}
func NumberRoundTo(precision, x float64) float64 {
	factor := math.Pow(10, precision)
	return FloatRound(x*factor) / factor
}

func NumberDivide(a, self float64) Opt[float64] {
	if a == 0 {
		return Opt[float64]{}
	}
	return Opt[float64]{Val: self / a, Ok: true}
}

func NumberSumAll(xs Value) float64 {
	out := 0.0
	for _, x := range List(xs) {
		out += x.(float64)
	}
	return out
}

func NumberMultiplyAll(xs Value) float64 {
	out := 1.0
	for _, x := range List(xs) {
		if x.(float64) == 0 {
			return 0.0
		}
		out *= x.(float64)
	}
	return out
}

// NumberSign is `Float.sign`: NaN is less.
func NumberSign(x float64) Ord {
	switch {
	case x > 0:
		return OrdGT
	case x == 0:
		return OrdEQ
	}
	return OrdLT
}

// NumberNextPow2 is the least power of two at least n and at least 2, NaN
// for NaN or a negative n: exactly, as a ratio of logarithms is not.
func NumberNextPow2(x float64) float64 {
	if math.IsNaN(x) || x < 0 {
		return math.NaN()
	}
	p := 2.0
	for p < x {
		p *= 2
	}
	return p
}
