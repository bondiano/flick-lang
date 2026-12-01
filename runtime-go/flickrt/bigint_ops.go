package flickrt

import "math/big"

// BigInt values are never mutated: each operation makes a new one.

var _ = registerBigInt(equalBigInt, compareBigInt, textBigInt)

func equalBigInt(a, b Value) (bool, bool) {
	x, ok := a.(*big.Int)
	if !ok {
		return false, false
	}
	y, ok := b.(*big.Int)
	return ok && x.Cmp(y) == 0, true
}

func compareBigInt(a, b Value) (int, bool) {
	x, ok := a.(*big.Int)
	if !ok {
		return 0, false
	}
	return x.Cmp(b.(*big.Int)), true
}

func textBigInt(a Value) (string, bool) {
	x, ok := a.(*big.Int)
	if !ok {
		return "", false
	}
	return x.String(), true
}

func AddB(a, b Value) Value { return new(big.Int).Add(a.(*big.Int), b.(*big.Int)) }
func SubB(a, b Value) Value { return new(big.Int).Sub(a.(*big.Int), b.(*big.Int)) }
func MulB(a, b Value) Value { return new(big.Int).Mul(a.(*big.Int), b.(*big.Int)) }
func NegB(a Value) Value    { return new(big.Int).Neg(a.(*big.Int)) }

// DivB truncates towards zero; division by zero is 0.
func DivB(a, b Value) Value {
	if b.(*big.Int).Sign() == 0 {
		return new(big.Int)
	}
	return new(big.Int).Quo(a.(*big.Int), b.(*big.Int))
}

// RemB has the sign of the dividend; by zero it is 0.
func RemB(a, b Value) Value {
	if b.(*big.Int).Sign() == 0 {
		return new(big.Int)
	}
	return new(big.Int).Rem(a.(*big.Int), b.(*big.Int))
}

// PowB is `a ** b` on BigInt; a negative power is a defect, as JS throws.
func PowB(a, b Value) Value {
	e := b.(*big.Int)
	if e.Sign() < 0 {
		panic(Defect{"RangeError: Exponent must be non-negative"})
	}
	return new(big.Int).Exp(a.(*big.Int), e, nil)
}

// BigLit is a BigInt literal in decimal or `0x`/`0o`/`0b` digits.
func BigLit(text string) Value {
	n, ok := new(big.Int).SetString(text, 0)
	if !ok {
		panic(Defect{"malformed BigInt literal " + text})
	}
	return n
}
