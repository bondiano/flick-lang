package flickrt

import (
	"math"
	"math/big"
	"strconv"
	"strings"
)

// BigIntOfFloat is `BigInt.from_number`: the integer a number holds
// exactly, of any size, and None for a fraction, NaN or an infinity.
func BigIntOfFloat(x float64) Opt[*big.Int] {
	if !FloatIsInteger(x) {
		return Opt[*big.Int]{}
	}
	if math.Abs(x) <= maxSafe {
		return Opt[*big.Int]{Val: bigFromInt64(int64(x)), Ok: true}
	}
	n, _ := new(big.Float).SetFloat64(x).Int(newBig())
	return Opt[*big.Int]{Val: n, Ok: true}
}

// BigIntParse is `BigInt.parse`: optional sign and decimal digits only,
// in JS white space.
func BigIntParse(s string) Opt[*big.Int] {
	text := strings.TrimFunc(s, isJSSpace)
	if !isDecimalInt(text) {
		return Opt[*big.Int]{}
	}
	if len(text) <= 18 {
		if n, err := strconv.ParseInt(text, 10, 64); err == nil {
			return Opt[*big.Int]{Val: bigFromInt64(n), Ok: true}
		}
	}
	n, _ := newBig().SetString(text, 10)
	return Opt[*big.Int]{Val: n, Ok: true}
}
