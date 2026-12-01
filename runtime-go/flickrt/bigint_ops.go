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

// Erased BigInt arithmetic wrappers delegating to typed *big.Int helpers.

func AddB(a, b Value) Value { return AddBig(a.(*big.Int), b.(*big.Int)) }
func SubB(a, b Value) Value { return SubBig(a.(*big.Int), b.(*big.Int)) }
func MulB(a, b Value) Value { return MulBig(a.(*big.Int), b.(*big.Int)) }
func NegB(a Value) Value    { return NegBig(a.(*big.Int)) }
func DivB(a, b Value) Value { return DivBig(a.(*big.Int), b.(*big.Int)) }
func RemB(a, b Value) Value { return RemBig(a.(*big.Int), b.(*big.Int)) }
func PowB(a, b Value) Value { return PowBig(a.(*big.Int), b.(*big.Int)) }

// BigLit is a BigInt literal in decimal or `0x`/`0o`/`0b` digits.
func BigLit(text string) *big.Int {
	n, ok := newBig().SetString(text, 0)
	if !ok {
		panic(Defect{"malformed BigInt literal " + text})
	}
	return n
}
