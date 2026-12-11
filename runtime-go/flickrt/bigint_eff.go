package flickrt

import (
	"math"
	"math/big"
	"strings"
)

func bigOrder(a, b Value) int { return a.(*big.Int).Cmp(b.(*big.Int)) }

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
	if isRadixInt(text) {
		n, _ := newBig().SetString(text, 0)
		return Opt[*big.Int]{Val: n, Ok: true}
	}
	if !isDecimalInt(text) {
		return Opt[*big.Int]{}
	}
	n, _ := newBig().SetString(strings.TrimPrefix(text, "+"), 10)
	return Opt[*big.Int]{Val: n, Ok: true}
}
