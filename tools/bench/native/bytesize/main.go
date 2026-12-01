// Hand-written Go counterpart of tools/bench/bytesize.fl.
// Algorithm differences: Go has no standard `ByteSize` package, so the same
// exact-byte calculations are written over `math/big`, `strconv` and `strings`.
package main

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
)

type byteUnit int

const (
	unitB byteUnit = iota
	unitKB
	unitMB
	unitGB
	unitTB
	unitPB
	unitEB
	unitZB
	unitYB
	unitRB
	unitQB
	unitKiB
	unitMiB
	unitGiB
	unitTiB
	unitPiB
	unitEiB
	unitZiB
	unitYiB
)

type formatOptions struct {
	hasPrecision  bool
	precision     int32
	hasTrailing   bool
	trailingZeros bool
	binary        bool
	hasUnit       bool
	unit          byteUnit
}

var (
	defaultFormat = formatOptions{binary: true}
	decimalFormat = formatOptions{hasPrecision: true, precision: 3, binary: false}
	safeBytes     = big.NewInt(9007199254740991)
	bigZero       = big.NewInt(0)
	bigOne        = big.NewInt(1)
	bigTwo        = big.NewInt(2)
	big1000       = big.NewInt(1000)
	big1024       = big.NewInt(1024)
	symbols       = []string{
		"B", "kB", "MB", "GB", "TB", "PB", "EB", "ZB", "YB", "RB", "QB",
		"KiB", "MiB", "GiB", "TiB", "PiB", "EiB", "ZiB", "YiB",
	}
	words = []string{
		"byte", "kilobyte", "megabyte", "gigabyte", "terabyte", "petabyte",
		"exabyte", "zettabyte", "yottabyte", "ronnabyte", "quettabyte",
		"kibibyte", "mebibyte", "gibibyte", "tebibyte", "pebibyte",
		"exbibyte", "zebibyte", "yobibyte",
	}
	factors []*big.Int
	tens    []*big.Int
	named   []namedUnit
)

type namedUnit struct {
	name   string
	factor *big.Int
}

func init() {
	factors = make([]*big.Int, 19)
	for at := 0; at < 19; at++ {
		if at <= 10 {
			factors[at] = new(big.Int).Exp(big1000, big.NewInt(int64(at)), nil)
		} else {
			factors[at] = new(big.Int).Exp(big1024, big.NewInt(int64(at-10)), nil)
		}
	}
	tens = make([]*big.Int, 31)
	ten := big.NewInt(10)
	for n := 0; n <= 30; n++ {
		tens[n] = new(big.Int).Exp(ten, big.NewInt(int64(n)), nil)
	}
	named = make([]namedUnit, 0, 19*3)
	for at := 0; at < 19; at++ {
		f := factors[at]
		w := words[at]
		named = append(named,
			namedUnit{name: symbols[at], factor: f},
			namedUnit{name: w, factor: f},
			namedUnit{name: w + "s", factor: f},
		)
	}
}

func factorAt(at int) *big.Int {
	if at >= 0 && at < len(factors) {
		return factors[at]
	}
	return bigOne
}

func tenTo(n int) *big.Int {
	if n >= 0 && n < len(tens) {
		return tens[n]
	}
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(n)), nil)
}

func isDigits(s string) bool {
	if len(s) == 0 {
		return false
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func formatJSFloat(x float64) string {
	abs := math.Abs(x)
	if abs != 0 && (abs >= 1e21 || abs < 1e-6) {
		return strconv.FormatFloat(x, 'e', -1, 64)
	}
	return strconv.FormatFloat(x, 'f', -1, 64)
}

func scaled(quantity string, by *big.Int) (*big.Int, bool) {
	mantissa := quantity
	power := 0
	if parts := strings.Split(quantity, "e"); len(parts) == 2 {
		mantissa = parts[0]
		expStr := strings.TrimPrefix(parts[1], "+")
		p, err := strconv.ParseInt(expStr, 10, 32)
		if err != nil {
			return nil, false
		}
		power = int(p)
	} else if len(parts) != 1 {
		// fall through as whole mantissa with power 0
	}
	whole := mantissa
	fraction := ""
	pointed := false
	if parts := strings.Split(mantissa, "."); len(parts) == 2 {
		whole, fraction, pointed = parts[0], parts[1], true
	}
	if !isDigits(whole) || (pointed && !isDigits(fraction)) {
		return nil, false
	}
	num, ok := new(big.Int).SetString(whole+fraction, 10)
	if !ok {
		return nil, false
	}
	shift := power - len(fraction)
	if shift >= 0 {
		out := new(big.Int).Mul(tenTo(shift), num)
		out.Mul(out, by)
		return out, true
	}
	prod := new(big.Int).Mul(num, by)
	div := tenTo(-shift)
	quo, rem := new(big.Int).QuoRem(prod, div, new(big.Int))
	if rem.Sign() == 0 {
		return quo, true
	}
	return nil, false
}

func isSafeInteger(n float64) bool {
	return !math.IsNaN(n) && !math.IsInf(n, 0) && math.Trunc(n) == n && math.Abs(n) <= 9007199254740991
}

func counted(u byteUnit, n float64) (*big.Int, bool) {
	if math.IsNaN(n) || math.IsInf(n, 0) || n < 0 {
		return nil, false
	}
	f := factorAt(int(u))
	if isSafeInteger(n) {
		c := new(big.Int).Mul(big.NewInt(int64(n)), f)
		if c.Cmp(safeBytes) <= 0 {
			return c, true
		}
		return nil, false
	}
	c, ok := scaled(formatJSFloat(n), f)
	if ok && c.Cmp(safeBytes) <= 0 {
		return c, true
	}
	return nil, false
}

func kibibytes(n float64) (*big.Int, bool) {
	return counted(unitKiB, n)
}

func rounded(value, by, scale *big.Int) *big.Int {
	num := new(big.Int).Mul(bigTwo, value)
	num.Mul(num, scale)
	num.Add(num, by)
	den := new(big.Int).Mul(bigTwo, by)
	return num.Quo(num, den)
}

func written(value *big.Int, at, precision int, zeros bool) string {
	scale := tenTo(precision)
	amount := rounded(value, factorAt(at), scale)
	whole, rem := new(big.Int).QuoRem(amount, scale, new(big.Int))
	remStr := rem.String()
	if len(remStr) < precision {
		remStr = strings.Repeat("0", precision-len(remStr)) + remStr
	}
	fraction := remStr
	if !zeros {
		fraction = strings.TrimRight(fraction, "0")
	}
	if precision == 0 || len(fraction) == 0 {
		return whole.String() + " " + symbols[at]
	}
	return whole.String() + "." + fraction + " " + symbols[at]
}

func reached(value *big.Int, least, at int) int {
	for at > least && value.Cmp(factorAt(at)) < 0 {
		at--
	}
	return at
}

func formatSize(opt formatOptions, value *big.Int) string {
	wanted := 2
	if opt.hasPrecision {
		wanted = int(opt.precision)
	}
	precision := max(0, min(20, wanted))
	zeros := opt.hasTrailing && opt.trailingZeros
	if opt.hasUnit {
		return written(value, int(opt.unit), precision, zeros)
	}
	if value.Sign() == 0 {
		return "0 B"
	}
	first, last, step := 0, 10, big1000
	if opt.binary {
		first, last, step = 10, 18, big1024
	}
	at := reached(value, first, last)
	by := bigOne
	if at != first {
		by = factorAt(at)
	}
	sc := tenTo(precision)
	threshold := new(big.Int).Mul(step, sc)
	shown := at
	if at < last && rounded(value, by, sc).Cmp(threshold) >= 0 {
		shown = at + 1
	}
	if shown == first {
		shown = 0
	}
	return written(value, shown, precision, zeros)
}

func fromString(text string) (*big.Int, bool) {
	trimmed := strings.TrimSpace(text)
	qLen := 0
	for qLen < len(trimmed) {
		c := trimmed[qLen]
		if c == '.' || (c >= '0' && c <= '9') {
			qLen++
		} else {
			break
		}
	}
	quantity := trimmed[:qLen]
	unit := strings.TrimSpace(trimmed[qLen:])
	for _, nu := range named {
		if nu.name == unit {
			return scaled(quantity, nu.factor)
		}
	}
	return nil, false
}

func bigToFloat(b *big.Int) float64 {
	f, _ := new(big.Float).SetPrec(53).SetInt(b).Float64()
	return f
}

func toUnit(u byteUnit, b *big.Int) float64 {
	return bigToFloat(b) / bigToFloat(factorAt(int(u)))
}

func maxSize(that, self *big.Int) *big.Int {
	if self.Cmp(that) > 0 {
		return self
	}
	return that
}

func sumSize(that, self *big.Int) *big.Int {
	return new(big.Int).Add(self, that)
}

func divideSize(divisor float64, self *big.Int) (*big.Int, bool) {
	if isSafeInteger(divisor) && divisor >= 1 {
		return new(big.Int).Quo(self, big.NewInt(int64(divisor))), true
	}
	return nil, false
}

const size int32 = 100000

func number(i int32) float64 {
	n := (i*1103515245 + 12345) % 1000003
	if n < 0 {
		n = -n
	}
	return float64(n)
}

func one(i int32) int32 {
	n := number(i)
	made := bigZero
	if v, ok := kibibytes(n / 8); ok {
		made = v
	}
	text := formatSize(decimalFormat, made)
	read := bigZero
	if v, ok := fromString(text); ok {
		read = v
	}
	larger := sumSize(made, maxSize(read, made))
	half := bigZero
	if v, ok := divideSize(2, larger); ok {
		half = v
	}
	var cmpScore int32
	if half.Cmp(made) < 0 {
		cmpScore = 1
	}
	var unitScore int32
	if toUnit(unitMiB, read) > 1 {
		unitScore = 2
	}
	return int32(len(text)) + int32(len(formatSize(defaultFormat, half))) + cmpScore + unitScore
}

func main() {
	var acc int32
	for i := int32(0); i < size; i++ {
		acc += one(i)
	}
	fmt.Println(acc)
}
