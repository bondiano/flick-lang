package flickrt

import (
	"math"
	"math/big"
	"strconv"
	"strings"
)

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

func bigOrder(a, b Value) int { return a.(*big.Int).Cmp(b.(*big.Int)) }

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

// NumberParse is JS `Number(s)` but blank is nothing, and the names of the
// non-finite numbers are read.
func NumberParse(text string) Opt[float64] {
	switch text {
	case "NaN":
		return Opt[float64]{Val: math.NaN(), Ok: true}
	case "Infinity":
		return Opt[float64]{Val: math.Inf(1), Ok: true}
	case "-Infinity":
		return Opt[float64]{Val: math.Inf(-1), Ok: true}
	}
	return StringToNumber(text)
}

// shortest is the shortest digits of |x| and the exponent of their last.
func shortest(x float64) (*big.Int, int) {
	sci := strconv.FormatFloat(math.Abs(x), 'e', -1, 64)
	mantissa, exp, _ := strings.Cut(sci, "e")
	e, _ := strconv.Atoi(exp)
	digits := evenTie(math.Abs(x), strings.Replace(mantissa, ".", "", 1), e)
	coefficient, _ := new(big.Int).SetString(digits, 10)
	if x < 0 {
		coefficient.Neg(coefficient)
	}
	return coefficient, e - (len(digits) - 1)
}

// NumberRemainder is the remainder, exact on the decimal spellings of
// both, with the sign of `self`.
func NumberRemainder(y, x float64) float64 {
	if math.IsNaN(x) || math.IsInf(x, 0) || math.IsNaN(y) || math.IsInf(y, 0) || y == 0 {
		return math.NaN()
	}
	if x == math.Trunc(x) && y == math.Trunc(y) {
		return math.Mod(x, y)
	}
	xc, xe := shortest(x)
	yc, ye := shortest(y)
	if x == math.Trunc(x) {
		xc, xe = exactInt(x), 0
	}
	if y == math.Trunc(y) {
		yc, ye = exactInt(y), 0
	}
	e := min(xe, ye)
	xi := new(big.Int).Mul(xc, pow10(int64(xe-e)))
	yi := new(big.Int).Mul(yc, pow10(int64(ye-e)))
	out := new(big.Int).Rem(xi, yi)
	if out.Sign() == 0 {
		if x < 0 || math.Signbit(x) {
			return math.Copysign(0, -1)
		}
		return 0.0
	}
	r, _ := strconv.ParseFloat(out.String()+"e"+strconv.Itoa(e), 64)
	if r == 0 {
		return math.Copysign(math.SmallestNonzeroFloat64, x)
	}
	return r
}

// exactInt is an integral Float as a BigInt, every digit kept.
func exactInt(x float64) *big.Int {
	n, _ := new(big.Float).SetFloat64(x).Int(nil)
	return n
}

func BigIntSum(a, self *big.Int) *big.Int      { return AddBig(self, a) }
func BigIntSubtract(a, self *big.Int) *big.Int { return SubBig(self, a) }
func BigIntMultiply(a, self *big.Int) *big.Int { return MulBig(self, a) }
func BigIntIncrement(n *big.Int) *big.Int      { return newBig().Add(n, bigOne) }
func BigIntDecrement(n *big.Int) *big.Int      { return newBig().Sub(n, bigOne) }
func BigIntAbs(n *big.Int) *big.Int            { return newBig().Abs(n) }

func BigIntMin(a, self *big.Int) *big.Int {
	if self.Cmp(a) < 1 {
		return self
	}
	return a
}

func BigIntMax(a, self *big.Int) *big.Int {
	if self.Cmp(a) > -1 {
		return self
	}
	return a
}

func BigIntLess(a, self *big.Int) bool      { return self.Cmp(a) < 0 }
func BigIntLessEq(a, self *big.Int) bool    { return self.Cmp(a) <= 0 }
func BigIntGreater(a, self *big.Int) bool   { return self.Cmp(a) > 0 }
func BigIntGreaterEq(a, self *big.Int) bool { return self.Cmp(a) >= 0 }

func BigIntBetween(options Value, x *big.Int) bool {
	lo, hi := bounds(options)
	return x.Cmp(lo.(*big.Int)) >= 0 && x.Cmp(hi.(*big.Int)) <= 0
}

func BigIntClamp(options Value, x *big.Int) *big.Int {
	lo, hi := bounds(options)
	return BigIntMin(hi.(*big.Int), BigIntMax(lo.(*big.Int), x))
}

func BigIntSign(n *big.Int) Ord { return Ord(n.Sign()) }

func bigintError(message string) Value { return Err(NewData(arithmeticTagOf(), message)) }

// BigIntDivide and BigIntRemainder truncate towards zero; by zero they are
// an error.
func BigIntDivide(a, b *big.Int) Value {
	if b.Sign() == 0 {
		return bigintError("division by zero")
	}
	return Ok(newBig().Quo(a, b))
}

func BigIntRemainder(a, b *big.Int) Value {
	if b.Sign() == 0 {
		return bigintError("division by zero")
	}
	return Ok(remInto(newBig(), a, b))
}

func BigIntGcd(a, self *big.Int) *big.Int { return newBig().Abs(gcd(self, a)) }

func gcd(a, b *big.Int) *big.Int {
	x, y := newBig().Set(a), newBig().Set(b)
	for y.Sign() != 0 {
		x, y = y, remInto(x, x, y)
	}
	return x
}

func BigIntLcm(a, self *big.Int) *big.Int {
	if self.Sign() == 0 || a.Sign() == 0 {
		return bigZero
	}
	p := newBig().Mul(self, a)
	return p.Abs(p.Quo(p, newBig().Abs(gcd(self, a))))
}

// BigIntSqrt is the floor of the square root, nothing below zero.
func BigIntSqrt(n *big.Int) Opt[*big.Int] {
	if n.Sign() < 0 {
		return Opt[*big.Int]{}
	}
	return Opt[*big.Int]{Val: newBig().Sqrt(n), Ok: true}
}

func BigIntSumAll(xs Value) *big.Int {
	out := newBig()
	for _, x := range List(xs) {
		out.Add(out, x.(*big.Int))
	}
	return out
}

func BigIntMultiplyAll(xs Value) *big.Int {
	out := newBig().SetInt64(1)
	for _, x := range List(xs) {
		if x.(*big.Int).Sign() == 0 {
			return bigZero
		}
		out.Mul(out, x.(*big.Int))
	}
	return out
}

var (
	maxSafeBig = big.NewInt(maxSafe)
	minSafeBig = big.NewInt(-maxSafe)
)

func BigIntToNumber(n *big.Int) Opt[float64] {
	if n.Cmp(maxSafeBig) > 0 || n.Cmp(minSafeBig) < 0 {
		return Opt[float64]{}
	}
	return Opt[float64]{Val: float64(n.Int64()), Ok: true}
}

func BigIntFromNumber(x float64) Opt[*big.Int] {
	if math.Abs(x) > maxSafe || x != math.Trunc(x) {
		return Opt[*big.Int]{}
	}
	return Opt[*big.Int]{Val: bigFromInt64(int64(x)), Ok: true}
}

// BigIntFromString is JS `BigInt(s)`: decimal with a sign, or unsigned
// `0x`/`0o`/`0b` digits, in white space.
func BigIntFromString(s string) Opt[*big.Int] {
	text := strings.TrimFunc(s, isJSSpace)
	if text == "" {
		return Opt[*big.Int]{}
	}
	if radix.re().MatchString(text) {
		n, _ := newBig().SetString(text, 0)
		return Opt[*big.Int]{Val: n, Ok: true}
	}
	if !isDecimalInt(text) {
		return Opt[*big.Int]{}
	}
	n, _ := newBig().SetString(strings.TrimPrefix(text, "+"), 10)
	return Opt[*big.Int]{Val: n, Ok: true}
}

func DecimalMin(a, self Value) Value        { return orderMin(decOrder, self, a) }
func DecimalMax(a, self Value) Value        { return orderMax(decOrder, self, a) }
func DecimalLess(a, self Value) Value       { return less(decOrder, a, self) }
func DecimalLessEq(a, self Value) Value     { return lessEq(decOrder, a, self) }
func DecimalGreater(a, self Value) Value    { return greater(decOrder, a, self) }
func DecimalGreaterEq(a, self Value) Value  { return greaterEq(decOrder, a, self) }
func DecimalBetween(options, x Value) Value { return between(decOrder, options, x) }
func DecimalClamp(options, x Value) Value   { return clamp(decOrder, options, x) }
