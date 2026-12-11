package flickrt

import (
	"math"
	"math/big"
	"strconv"
	"strings"
)

var decimal = lazyRegexp{pattern: `^[+-]?(Infinity|([0-9]+\.?[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?)$`}

// StringToNumber is the number `s` spells in JS syntax, as `Number(s)`
// reads it; blank and malformed text are `None`.
func StringToNumber(s string) Opt[float64] {
	text := strings.TrimFunc(s, isJSSpace)
	switch {
	case text == "":
		return Opt[float64]{}
	case text == "NaN":
		return Opt[float64]{Val: math.NaN(), Ok: true}
	case isRadixInt(text):
		n, _ := new(big.Int).SetString(text, 0)
		f, _ := new(big.Float).SetInt(n).Float64()
		return Opt[float64]{Val: f, Ok: true}
	case decimal.re().MatchString(text):
		if strings.HasSuffix(text, "Infinity") {
			return Opt[float64]{Val: math.Inf(1 - 2*boolInt(text[0] == '-')), Ok: true}
		}
		// ParseFloat reads "5." and ".5" and rounds as JS does; out of range is ±Infinity
		f, err := strconv.ParseFloat(text, 64)
		if err != nil && !math.IsInf(f, 0) {
			return Opt[float64]{}
		}
		return Opt[float64]{Val: f, Ok: true}
	}
	return Opt[float64]{}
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
