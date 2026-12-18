package flickrt

import (
	"math"
	"math/big"
	"math/bits"
	"strconv"
	"sync/atomic"
)

const bigInlineWords = 4

// bigAlloc co-allocates a big.Int header with inline limb capacity so fresh
// BigInt results up to 6 machine words (384 bits on 64-bit platforms) take a
// single heap allocation instead of separate header and limb-slice allocations.
type bigAlloc struct {
	n   big.Int
	buf [bigInlineWords]big.Word
}

func newBig() *big.Int {
	p := new(bigAlloc)
	p.n.SetBits(p.buf[:0])
	return &p.n
}

// Read-only small integer cache (`bigZero`, `bigOne`, `bigTen` are also
// read-only). NEVER return these from fresh arithmetic helpers (AddBig..PowBig),
// whose results may be mutated in place as unnamed expression temporaries by
// *BigInto* helpers.
var (
	bigZero = big.NewInt(0)
	bigOne  = big.NewInt(1)
	bigTen  = big.NewInt(10)
)

func pow10(n int64) *big.Int { return new(big.Int).Exp(bigTen, big.NewInt(n), nil) }

const (
	smallBigMin = -16
	smallBigMax = 1024
)

type smallBigEntry struct {
	n big.Int
	w [1]big.Word
}

type smallBigArray = [smallBigMax - smallBigMin + 1]smallBigEntry

var smallBigPtr atomic.Pointer[smallBigArray]

func smallBigTable() *smallBigArray {
	if p := smallBigPtr.Load(); p != nil {
		return p
	}
	return initSmallBigTable()
}

func initSmallBigTable() *smallBigArray {
	t := new(smallBigArray)
	for v := int64(smallBigMin); v <= smallBigMax; v++ {
		idx := v - smallBigMin
		if v < 0 {
			t[idx].w[0] = big.Word(-v)
			t[idx].n.SetBits(t[idx].w[:1])
			t[idx].n.Neg(&t[idx].n)
		} else if v > 0 {
			t[idx].w[0] = big.Word(v)
			t[idx].n.SetBits(t[idx].w[:1])
		}
	}
	if smallBigPtr.CompareAndSwap(nil, t) {
		return t
	}
	return smallBigPtr.Load()
}

func bigFromInt64(x int64) *big.Int {
	if x >= smallBigMin && x <= smallBigMax {
		return &smallBigTable()[x-smallBigMin].n
	}
	return newBig().SetInt64(x)
}

func bigFromUint64(x uint64) *big.Int {
	if x <= smallBigMax {
		return &smallBigTable()[int64(x)-smallBigMin].n
	}
	return newBig().SetUint64(x)
}

func normBig(x *big.Int) *big.Int {
	if x == nil {
		return bigZero
	}
	return x
}

func AsBigInt(v Value) *big.Int { return v.(*big.Int) }

// FieldBigInt unboxes a BigInt constructor field at a dynamic value boundary,
// returning a read-only zero *big.Int when tagOf probes a constructor with nil.
func FieldBigInt(v Value) *big.Int {
	if v == nil {
		return bigZero
	}
	return v.(*big.Int)
}

func EqBigInt(a, b *big.Int) bool {
	if a == b {
		return true
	}
	return normBig(a).Cmp(normBig(b)) == 0
}

func CmpBigInt(a, b *big.Int) int       { return normBig(a).Cmp(normBig(b)) }
func OrdBigInt(a, b *big.Int) int8      { return int8(CmpBigInt(a, b)) }
func CompareBigInt(a, b *big.Int) Value { return ordering(CmpBigInt(a, b)) }
func HashBigInt(x *big.Int) int32       { return hashString(normBig(x).String()) }
func ShowBigInt(x *big.Int) string      { return normBig(x).String() + "n" }

// Typed Option BigInt helpers (Opt[*big.Int]).
func BoxOptBigInt(o Opt[*big.Int]) Value {
	if !o.Ok {
		return None
	}
	return Some(o.Val)
}

func AsOptBigInt(v Value) Opt[*big.Int] {
	if IsNone(v) {
		return Opt[*big.Int]{}
	}
	return Opt[*big.Int]{Val: AsBigInt(UnwrapSome(v)), Ok: true}
}

func FieldOptBigInt(v Value) Opt[*big.Int] {
	if v == nil {
		return Opt[*big.Int]{}
	}
	return AsOptBigInt(v)
}

func EqOptBigInt(a, b Opt[*big.Int]) bool {
	if a.Ok != b.Ok {
		return false
	}
	return !a.Ok || EqBigInt(a.Val, b.Val)
}

func EqualWithOptBigInt(a, b Opt[*big.Int], _ bool) bool {
	return EqOptBigInt(a, b)
}

// Fresh-allocating typed BigInt arithmetic. Every helper below returns a
// uniquely owned *big.Int from newBig() so an enclosing expression may safely
// pass it as `dst` to a *BigInto* helper.

func AddBig(a, b *big.Int) *big.Int { return newBig().Add(a, b) }
func SubBig(a, b *big.Int) *big.Int { return newBig().Sub(a, b) }
func MulBig(a, b *big.Int) *big.Int { return newBig().Mul(a, b) }
func NegBig(a *big.Int) *big.Int    { return newBig().Neg(a) }

func DivBig(a, b *big.Int) *big.Int {
	dst := newBig()
	if b.Sign() == 0 {
		return dst
	}
	if a.IsInt64() && b.IsInt64() {
		ai, bi := a.Int64(), b.Int64()
		if ai != math.MinInt64 || bi != -1 {
			return dst.SetInt64(ai / bi)
		}
	}
	return quoInto(dst, a, b)
}

func RemBig(a, b *big.Int) *big.Int {
	dst := newBig()
	if b.Sign() == 0 {
		return dst
	}
	if a.IsInt64() && b.IsInt64() {
		ai, bi := a.Int64(), b.Int64()
		if ai != math.MinInt64 || bi != -1 {
			return dst.SetInt64(ai % bi)
		}
	}
	return remInto(dst, a, b)
}

var pow10Int64 = [...]int64{
	1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000,
	10000000000, 100000000000, 1000000000000, 10000000000000, 100000000000000,
	1000000000000000, 10000000000000000, 100000000000000000, 1000000000000000000,
}

func PowBig(a, b *big.Int) *big.Int {
	if b.Sign() < 0 {
		panic(Defect{"RangeError: Exponent must be non-negative"})
	}
	if a.IsInt64() && b.IsInt64() {
		ai, bi := a.Int64(), b.Int64()
		if ai == 10 && bi <= 18 {
			return newBig().SetInt64(pow10Int64[bi])
		}
		if ai == 1000 && bi <= 6 {
			return newBig().SetInt64(pow10Int64[bi*3])
		}
		if ai == 1024 && bi <= 6 {
			return newBig().SetInt64(int64(1) << uint(bi*10))
		}
	}
	return newBig().Exp(a, b, nil)
}

// In-place BigInt arithmetic helpers. The compiler emits these ONLY when the
// reused operand (`dst`) is an unnamed rvalue temporary produced directly by
// another BigInt arithmetic call in the same expression.

func AddBigIntoL(dst, b *big.Int) *big.Int { return dst.Add(dst, b) }
func AddBigIntoR(a, dst *big.Int) *big.Int { return dst.Add(a, dst) }
func SubBigIntoL(dst, b *big.Int) *big.Int { return dst.Sub(dst, b) }
func SubBigIntoR(a, dst *big.Int) *big.Int { return dst.Sub(a, dst) }
func MulBigIntoL(dst, b *big.Int) *big.Int { return dst.Mul(dst, b) }
func MulBigIntoR(a, dst *big.Int) *big.Int { return dst.Mul(a, dst) }
func NegBigInto(dst *big.Int) *big.Int     { return dst.Neg(dst) }

func DivBigIntoL(dst, b *big.Int) *big.Int {
	if b.Sign() == 0 {
		return dst.SetInt64(0)
	}
	return quoInto(dst, dst, b)
}

func DivBigIntoR(a, dst *big.Int) *big.Int {
	if dst.Sign() == 0 {
		return dst.SetInt64(0)
	}
	return quoInto(dst, a, dst)
}

func RemBigIntoL(dst, b *big.Int) *big.Int {
	if b.Sign() == 0 {
		return dst.SetInt64(0)
	}
	return remInto(dst, dst, b)
}

func RemBigIntoR(a, dst *big.Int) *big.Int {
	if dst.Sign() == 0 {
		return dst.SetInt64(0)
	}
	return remInto(dst, a, dst)
}

func PowBigIntoL(dst, b *big.Int) *big.Int {
	if b.Sign() < 0 {
		panic(Defect{"RangeError: Exponent must be non-negative"})
	}
	if words := dst.Bits(); len(words) <= bigInlineWords {
		var xCopy big.Int
		var xbuf [bigInlineWords]big.Word
		n := copy(xbuf[:], words)
		neg := dst.Sign() < 0
		xCopy.SetBits(xbuf[:n])
		if neg {
			xCopy.Neg(&xCopy)
		}
		return dst.Exp(&xCopy, b, nil)
	}
	return dst.Exp(dst, b, nil)
}

func PowBigIntoR(a, dst *big.Int) *big.Int {
	if dst.Sign() < 0 {
		panic(Defect{"RangeError: Exponent must be non-negative"})
	}
	if words := dst.Bits(); len(words) <= bigInlineWords {
		var yCopy big.Int
		var ybuf [bigInlineWords]big.Word
		n := copy(ybuf[:], words)
		yCopy.SetBits(ybuf[:n])
		return dst.Exp(a, &yCopy, nil)
	}
	return dst.Exp(a, dst, nil)
}

// Allocation-free wrapping extraction of the low 64 two's-complement bits.
func bigToUint64Wrap(x *big.Int) uint64 {
	words := x.Bits()
	if len(words) == 0 {
		return 0
	}
	u := uint64(words[0])
	if bits.UintSize == 32 && len(words) > 1 {
		u |= uint64(words[1]) << 32
	}
	if x.Sign() < 0 {
		return -u
	}
	return u
}

func BigIntOfInt(n int32) *big.Int { return bigFromInt64(int64(n)) }

// BigIntString is JS `String(n)`: the decimal digits without `n`.
func BigIntString(n *big.Int) string {
	x := normBig(n)
	if x.IsInt64() {
		return strconv.FormatInt(x.Int64(), 10)
	}
	return x.String()
}

// FloatOfBigInt is JS `Number(n)`: the nearest Float.
func FloatOfBigInt(n *big.Int) float64 {
	f, _ := normBig(n).Float64()
	return f
}

func Int8ToBigInt(x int8) *big.Int     { return bigFromInt64(int64(x)) }
func Int16ToBigInt(x int16) *big.Int   { return bigFromInt64(int64(x)) }
func Int64ToBigInt(x int64) *big.Int   { return bigFromInt64(x) }
func UInt8ToBigInt(x uint8) *big.Int   { return bigFromInt64(int64(x)) }
func UInt16ToBigInt(x uint16) *big.Int { return bigFromInt64(int64(x)) }
func UInt32ToBigInt(x uint32) *big.Int { return bigFromInt64(int64(x)) }
func UInt64ToBigInt(x uint64) *big.Int { return bigFromUint64(x) }

func BigIntToInt8(x *big.Int) int8     { return int8(bigToUint64Wrap(x)) }
func BigIntToInt16(x *big.Int) int16   { return int16(bigToUint64Wrap(x)) }
func BigIntToInt32(x *big.Int) int32   { return int32(bigToUint64Wrap(x)) }
func BigIntToInt64(x *big.Int) int64   { return int64(bigToUint64Wrap(x)) }
func BigIntToUInt8(x *big.Int) uint8   { return uint8(bigToUint64Wrap(x)) }
func BigIntToUInt16(x *big.Int) uint16 { return uint16(bigToUint64Wrap(x)) }
func BigIntToUInt32(x *big.Int) uint32 { return uint32(bigToUint64Wrap(x)) }
func BigIntToUInt64(x *big.Int) uint64 { return bigToUint64Wrap(x) }

func BigIntToFloat32(x *big.Int) float32 {
	x = normBig(x)
	if x.BitLen() <= 24 {
		return float32(BigIntToInt32(x))
	}
	f, _ := new(big.Float).SetInt(x).Float32()
	return f
}

// exactInt is an integral Float as a BigInt, every digit kept.
func exactInt(x float64) *big.Int {
	n, _ := new(big.Float).SetFloat64(x).Int(nil)
	return n
}
