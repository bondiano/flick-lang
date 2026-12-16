package flickrt

import (
	"math"
	"strconv"
	"strings"
)

// maxSafe is JS `Number.MAX_SAFE_INTEGER` (2^53 - 1).
const maxSafe = 1<<53 - 1

// The Float values a literal cannot spell in Go.
var (
	NaN     Value = math.NaN()
	Inf     Value = math.Inf(1)
	NegInf  Value = math.Inf(-1)
	NegZero Value = math.Copysign(0, -1)
	Pi      Value = math.Pi
)

// Int arithmetic wraps around in 32 bits, as Go's int32 does; division and
// remainder by zero are 0, and the minimum divided by -1 is the minimum.

func AddI(a, b Value) Value { return a.(int32) + b.(int32) }
func SubI(a, b Value) Value { return a.(int32) - b.(int32) }
func MulI(a, b Value) Value { return a.(int32) * b.(int32) }
func NegI(a Value) Value    { return -a.(int32) }

func DivI(a, b Value) Value {
	x, y := a.(int32), b.(int32)
	if y == 0 {
		return int32(0)
	}
	return x / y
}

func RemI(a, b Value) Value {
	x, y := a.(int32), b.(int32)
	if y == 0 {
		return int32(0)
	}
	return x % y
}

// PowI is `a ** b` on Int; a negative power is truncated like a division.
func PowI(a, b Value) Value { return PowInt(a.(int32), b.(int32)) }

func PowInt(base, e int32) int32 {
	if e < 0 {
		switch {
		case base == 1:
			return 1
		case base == -1 && e%2 == 0:
			return 1
		case base == -1:
			return -1
		}
		return 0
	}
	result := int32(1)
	for u := uint32(e); u > 0; u >>= 1 {
		if u&1 == 1 {
			result *= base
		}
		base *= base
	}
	return result
}

func AddF(a, b Value) Value { return a.(float64) + b.(float64) }
func SubF(a, b Value) Value { return a.(float64) - b.(float64) }
func MulF(a, b Value) Value { return a.(float64) * b.(float64) }
func DivF(a, b Value) Value { return a.(float64) / b.(float64) }
func NegF(a Value) Value    { return -a.(float64) }

// RemF is JS `%`: the remainder with the sign of the dividend.
func RemF(a, b Value) Value { return math.Mod(a.(float64), b.(float64)) }

// PowF is JS `Math.pow`, which differs from math.Pow on ±1 to a NaN or an
// infinite power: NaN.
func PowF(a, b Value) Value { return PowFloat(a.(float64), b.(float64)) }

func PowFloat(x, y float64) float64 {
	if math.IsNaN(y) || (math.Abs(x) == 1 && math.IsInf(y, 0)) {
		return math.NaN()
	}
	return math.Pow(x, y)
}

func toInt32(x float64) int32 {
	if math.IsNaN(x) || math.IsInf(x, 0) {
		return 0
	}
	return int32(uint32(int64(math.Mod(math.Trunc(x), 4294967296))))
}

// NumberSameValue is JS `Object.is`: NaN is itself, and 0 is not -0.
func NumberSameValue(x, y float64) bool {
	if math.IsNaN(x) || math.IsNaN(y) {
		return math.IsNaN(x) && math.IsNaN(y)
	}
	return x == y && math.Signbit(x) == math.Signbit(y)
}

// formatNumber is JS `String(x)` with `-0` written as `0`.
func formatNumber(x float64) string {
	if x == 0 {
		return "0"
	}
	return ShowNumber(x)
}

// writeInt64 writes a signed 64-bit integer to b without heap allocation.
func writeInt64(b *strings.Builder, n int64) {
	var buf [24]byte
	b.Write(strconv.AppendInt(buf[:0], n, 10))
}

// writeUint64 writes an unsigned 64-bit integer to b without heap allocation.
func writeUint64(b *strings.Builder, n uint64) {
	var buf [24]byte
	b.Write(strconv.AppendUint(buf[:0], n, 10))
}

// writeJSFloat writes finite non-zero float64 x as JS String(x) without
// intermediate string allocations in the common case.
func writeJSFloat(b *strings.Builder, x float64) {
	if x == 0 {
		b.WriteByte('0')
		return
	}
	if x == math.Trunc(x) && math.Abs(x) < 1<<53 {
		writeInt64(b, int64(x))
		return
	}
	if x < 0 {
		b.WriteByte('-')
		x = -x
	}
	var sciBuf [32]byte
	sci := strconv.AppendFloat(sciBuf[:0], x, 'e', -1, 64)
	eIdx := 0
	for eIdx < len(sci) && sci[eIdx] != 'e' {
		eIdx++
	}
	var digBuf [24]byte
	k := 0
	for j := 0; j < eIdx; j++ {
		if sci[j] != '.' {
			digBuf[k] = sci[j]
			k++
		}
	}
	eNeg := sci[eIdx+1] == '-'
	e := 0
	for j := eIdx + 2; j < len(sci); j++ {
		e = e*10 + int(sci[j]-'0')
	}
	if eNeg {
		e = -e
	}
	digits := digBuf[:k]
	// A shortest-digit tie between adjacent decimals can only occur when
	// k >= 16 (for normal floats, x/ulp(x) >= 2^52 > 4.5e15) or for subnormals.
	if (k >= 16 || e < -307) && (digits[k-1]-'0')%2 != 0 {
		tie := evenTie(x, string(digits), e)
		copy(digBuf[:], tie)
		digits = digBuf[:len(tie)]
		k = len(tie)
	}
	n := e + 1
	switch {
	case k <= n && n <= 21:
		b.Write(digits)
		for j := 0; j < n-k; j++ {
			b.WriteByte('0')
		}
	case 0 < n && n <= 21:
		b.Write(digits[:n])
		b.WriteByte('.')
		b.Write(digits[n:])
	case -6 < n && n <= 0:
		b.WriteString("0.")
		for j := 0; j < -n; j++ {
			b.WriteByte('0')
		}
		b.Write(digits)
	default:
		b.WriteByte(digits[0])
		if k > 1 {
			b.WriteByte('.')
			b.Write(digits[1:])
		}
		if n-1 < 0 {
			b.WriteString("e-")
			writeInt64(b, int64(1-n))
		} else {
			b.WriteString("e+")
			writeInt64(b, int64(n-1))
		}
	}
}

// ShowNumber is JS `String(x)`, but `-0` for negative zero like `show`.
func ShowNumber(x float64) string {
	switch {
	case math.IsNaN(x):
		return "NaN"
	case math.IsInf(x, 1):
		return "Infinity"
	case math.IsInf(x, -1):
		return "-Infinity"
	case x == 0 && math.Signbit(x):
		return "-0"
	case x == 0:
		return "0"
	case x == math.Trunc(x) && math.Abs(x) < 1<<53:
		return strconv.FormatInt(int64(x), 10)
	}
	var b strings.Builder
	b.Grow(24)
	writeJSFloat(&b, x)
	return b.String()
}

// evenTie picks the even digit of an exact tie between two shortest
// spellings, as JS does; the shortest-digit search may pick either.
func evenTie(x float64, digits string, exp int) string {
	last := digits[len(digits)-1]
	if (last-'0')%2 == 0 {
		return digits
	}
	lower := digits[:len(digits)-1] + string(last-1)
	// a tie is `x` exactly, so a halfway point that reads as another number is none
	half := lower + "5"
	if h, err := strconv.ParseFloat(half[:1]+"."+half[1:]+"e"+strconv.Itoa(exp), 64); err != nil || h != x {
		return digits
	}
	exact := strconv.FormatFloat(x, 'e', 800, 64)
	mantissa, e, _ := strings.Cut(exact, "e")
	exactExp, _ := strconv.Atoi(e)
	tie := exactExp == exp && strings.TrimRight(strings.Replace(mantissa, ".", "", 1), "0") == lower+"5"
	if !tie {
		return digits
	}
	back, err := strconv.ParseFloat(lower[:1]+"."+lower[1:]+"e"+strconv.Itoa(exp), 64)
	if err == nil && back == x {
		return lower
	}
	return digits
}

// Arithmetic of unboxed values, which the compiler calls where it knows the
// operands' type; the operators above box what these compute.

func AddInt(a, b int32) int32 { return a + b }
func SubInt(a, b int32) int32 { return a - b }
func MulInt(a, b int32) int32 { return a * b }

func DivInt(a, b int32) int32 {
	if b == 0 {
		return 0
	}
	return a / b
}

func RemInt(a, b int32) int32 {
	if b == 0 {
		return 0
	}
	return a % b
}

func NegInt(a int32) int32 { return -a }

func AddFloat(a, b float64) float64 { return a + b }
func SubFloat(a, b float64) float64 { return a - b }
func MulFloat(a, b float64) float64 { return a * b }
func DivFloat(a, b float64) float64 { return a / b }
func NegFloat(a float64) float64    { return -a }
func RemFloat(a, b float64) float64 { return math.Mod(a, b) }

// EqFloat is `==` on Floats: NaN equals NaN, as Flick's equality has it.
func EqFloat(a, b float64) bool { return a == b || a != a && b != b }

// EqualFloat is structural float equality: SameValue when strictZero is true,
// SameValueZero otherwise.
func EqualFloat(a, b float64, strictZero bool) bool {
	if strictZero {
		return NumberSameValue(a, b)
	}
	return a == b || a != a && b != b
}

func AsInt(v Value) int32     { return v.(int32) }
func AsFloat(v Value) float64 { return v.(float64) }
func AsBool(v Value) bool     { return v.(bool) }
func AsString(v Value) string { return v.(string) }

// FieldInt, FieldFloat, FieldBool and FieldString unbox a constructor field at
// a dynamic value boundary. A nil argument yields the zero value because
// `tagOf` calls a constructor value with nil arguments to read its tag.
func FieldInt(v Value) int32 {
	if v == nil {
		return 0
	}
	return v.(int32)
}

func FieldFloat(v Value) float64 {
	if v == nil {
		return 0
	}
	return v.(float64)
}

func FieldBool(v Value) bool {
	if v == nil {
		return false
	}
	return v.(bool)
}

func FieldString(v Value) string {
	if v == nil {
		return ""
	}
	return v.(string)
}

func finite(x float64) bool { return !math.IsNaN(x) && !math.IsInf(x, 0) }
