package flickrt

import (
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// The foreign functions of `String` that count code units as JS does;
// each takes all its arguments at once, the string last.

// isJSSpace is the white space and line terminators JS `trim` removes.
func isJSSpace(r rune) bool {
	switch r {
	case '\t', '\n', '\v', '\f', '\r', ' ', 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF:
		return true
	}
	return r >= 0x2000 && r <= 0x200A
}

func Trim(s string) string      { return strings.TrimFunc(s, isJSSpace) }
func TrimStart(s string) string { return strings.TrimLeftFunc(s, isJSSpace) }
func TrimEnd(s string) string   { return strings.TrimRightFunc(s, isJSSpace) }

func IsNonEmpty(s string) bool { return s != "" }

// stringContains, stringStartsWith, stringEndsWith and stringCut compare
// UTF-16 code units, taking the byte fast path when `part` has no lone
// surrogate (valid WTF-8 never leaves a surrogate pair split).
func stringContains(s, part string) bool {
	if !lone(part) {
		return strings.Contains(s, part)
	}
	return unitIndexOf(utf16Units(s), utf16Units(part), false) >= 0
}

func stringStartsWith(s, part string) bool {
	if !lone(part) {
		return strings.HasPrefix(s, part)
	}
	units, want := utf16Units(s), utf16Units(part)
	return len(units) >= len(want) && slices.Equal(units[:len(want)], want)
}

func stringEndsWith(s, part string) bool {
	if !lone(part) {
		return strings.HasSuffix(s, part)
	}
	units, want := utf16Units(s), utf16Units(part)
	return len(units) >= len(want) && slices.Equal(units[len(units)-len(want):], want)
}

func stringCut(s, sep string) (string, string, bool) {
	if !lone(sep) {
		return strings.Cut(s, sep)
	}
	units, want := utf16Units(s), utf16Units(sep)
	at := unitIndexOf(units, want, false)
	if at < 0 {
		return s, "", false
	}
	return fromUnits(units[:at]), fromUnits(units[at+len(want):]), true
}

// Split is JS `s.split(separator)`, never empty: the empty separator
// splits into code units.
func Split(sep, text string) Value {
	if sep == "" {
		units := utf16Units(text)
		if len(units) == 0 {
			return []Value{""}
		}
		out := make([]Value, len(units))
		for i := range units {
			out[i] = fromUnits(units[i : i+1])
		}
		return out
	}
	if lone(sep) {
		units, want := utf16Units(text), utf16Units(sep)
		out := []Value{}
		start := 0
		for i := 0; i <= len(units)-len(want); {
			if slices.Equal(units[i:i+len(want)], want) {
				out = append(out, fromUnits(units[start:i]))
				i += len(want)
				start = i
				continue
			}
			i++
		}
		out = append(out, fromUnits(units[start:]))
		return out
	}
	parts := strings.Split(text, sep)
	out := make([]Value, len(parts))
	for i, p := range parts {
		out[i] = p
	}
	return out
}

// StringJoin joins the parts with a separator; halves of a pair at a joint
// become the pair.
func StringJoin(sep string, parts Value) string {
	in := List(parts)
	strs := make([]string, len(in))
	split := lone(sep)
	for i, p := range in {
		strs[i] = p.(string)
		split = split || lone(strs[i])
	}
	if !split {
		return strings.Join(strs, sep)
	}
	var units []uint16
	for i, p := range strs {
		if i > 0 {
			units = append(units, utf16Units(sep)...)
		}
		units = append(units, utf16Units(p)...)
	}
	return fromUnits(units)
}

func Includes(part, s string) bool   { return stringContains(s, part) }
func StartsWith(part, s string) bool { return stringStartsWith(s, part) }
func EndsWith(part, s string) bool   { return stringEndsWith(s, part) }

func count(n int32) int { return max(0, int(n)) }

func TakeLeft(fb *Fiber, n int32, text string) string {
	if n <= 0 || len(text) == 0 {
		return ""
	}
	var scratch stringCursor
	return bindString(fb, text, &scratch).sliceRange(0, int(n))
}

func TakeRight(fb *Fiber, n int32, text string) string {
	if n <= 0 || len(text) == 0 {
		return ""
	}
	var scratch stringCursor
	cur := bindString(fb, text, &scratch)
	if cur.isASCII {
		k := min(int(n), len(text))
		return text[len(text)-k:]
	}
	total := cur.length()
	k := min(int(n), total)
	if k == total {
		return text
	}
	return cur.sliceRange(total-k, total)
}

// Repeat repeats a string; a negative count is 0, and surrogate halves at
// repeated boundaries join into pairs.
func Repeat(n int32, text string) string {
	c := count(n)
	if c > 1 && lone(text) {
		return fromUnits(utf16Units(strings.Repeat(text, c)))
	}
	return strings.Repeat(text, c)
}

func pad(fb *Fiber, n int32, with, text string, start bool) string {
	if n <= 0 || with == "" {
		return text
	}
	textLen := int(Length(fb, text))
	missing := int(n) - textLen
	if missing <= 0 {
		return text
	}
	fillLen := int(Length(fb, with))
	if fillLen == 0 {
		return text
	}
	reps := (missing + fillLen - 1) / fillLen
	padding := TakeLeft(fb, int32(missing), Repeat(int32(reps), with))
	if start {
		if len(padding) >= 3 && len(text) >= 3 && padding[len(padding)-3] == 0xED && text[0] == 0xED {
			return ConcatString(padding, text)
		}
		return padding + text
	}
	if len(text) >= 3 && len(padding) >= 3 && text[len(text)-3] == 0xED && padding[0] == 0xED {
		return ConcatString(text, padding)
	}
	return text + padding
}

// PadStart and PadEnd are JS `padStart` and `padEnd` to `n` code units.
func PadStart(fb *Fiber, n int32, fill, s string) string { return pad(fb, n, fill, s, true) }
func PadEnd(fb *Fiber, n int32, fill, s string) string   { return pad(fb, n, fill, s, false) }

// StringReplaceAll replaces every `pattern` with `replacement` literally;
// the empty pattern goes between code units.
func StringReplaceAll(p, r, text string) string {
	if p == "" {
		units := utf16Units(text)
		var out []uint16
		with := utf16Units(r)
		for _, u := range units {
			out = append(append(out, with...), u)
		}
		return fromUnits(append(out, with...))
	}
	if lone(p) {
		units, want, with := utf16Units(text), utf16Units(p), utf16Units(r)
		out := make([]uint16, 0, len(units))
		for i := 0; i < len(units); {
			if i+len(want) <= len(units) && slices.Equal(units[i:i+len(want)], want) {
				out = append(out, with...)
				i += len(want)
				continue
			}
			out = append(out, units[i])
			i++
		}
		return fromUnits(out)
	}
	if !lone(r) && !lone(text) {
		return strings.ReplaceAll(text, p, r)
	}
	return fromUnits(utf16Units(strings.ReplaceAll(text, p, r)))
}

var (
	decimal = lazyRegexp{pattern: `^[+-]?(Infinity|([0-9]+\.?[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?)$`}
	radix   = lazyRegexp{pattern: `^0([xX][0-9a-fA-F]+|[oO][0-7]+|[bB][01]+)$`}
)

// StringToNumber is the number `s` spells in JS syntax, as `Number(s)`
// reads it; blank and malformed text are `None`.
func StringToNumber(s string) Opt[float64] {
	text := strings.TrimFunc(s, isJSSpace)
	switch {
	case text == "":
		return Opt[float64]{}
	case text == "NaN":
		return Opt[float64]{Val: math.NaN(), Ok: true}
	case radix.re().MatchString(text):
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
