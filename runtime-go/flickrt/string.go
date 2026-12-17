package flickrt

import (
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

// A String is WTF-8: UTF-8 that may also hold a lone surrogate as a
// three-byte sequence, so it holds any JS string. Positions and lengths
// count UTF-16 code units, as JS does; a surrogate pair is never stored as
// two halves.

// decode is the code point at the start of `s` and its length in bytes,
// surrogates included; a malformed byte is U+FFFD.
func decode(s string) (rune, int) {
	if len(s) >= 3 && s[0] == 0xED && s[1] >= 0xA0 && s[1] <= 0xBF && s[2]&0xC0 == 0x80 {
		return 0xD000 | rune(s[1]&0x3F)<<6 | rune(s[2]&0x3F), 3
	}
	return utf8.DecodeRuneInString(s)
}

// encodeRune appends `r` in WTF-8.
func encodeRune(buf []byte, r rune) []byte {
	if r >= 0xD800 && r <= 0xDFFF {
		return append(buf, 0xED, byte(0x80|(r>>6)&0x3F), byte(0x80|r&0x3F))
	}
	return utf8.AppendRune(buf, r)
}

// utf16Units is the UTF-16 code units of `s`.
func utf16Units(s string) []uint16 {
	out := make([]uint16, 0, len(s))
	for len(s) > 0 {
		r, n := decode(s)
		s = s[n:]
		if r >= 0x10000 {
			r -= 0x10000
			out = append(out, uint16(0xD800+(r>>10)), uint16(0xDC00+r&0x3FF))
		} else {
			out = append(out, uint16(r))
		}
	}
	return out
}

// fromUnits is the string of UTF-16 code units, pairs joined.
func fromUnits(units []uint16) string {
	buf := make([]byte, 0, len(units))
	for i := 0; i < len(units); i++ {
		u := rune(units[i])
		if u >= 0xD800 && u <= 0xDBFF && i+1 < len(units) && units[i+1] >= 0xDC00 && units[i+1] <= 0xDFFF {
			u = 0x10000 + (u-0xD800)<<10 + rune(units[i+1]) - 0xDC00
			i++
		}
		buf = encodeRune(buf, u)
	}
	return string(buf)
}

// Concat is `++` on strings: a high surrogate at the end of `a` and a low
// one at the start of `b` become one pair.
func Concat(a, b Value) Value { return ConcatString(a.(string), b.(string)) }

// ConcatString is Concat on unboxed Go strings, preserving WTF-8 surrogate
// pair joining without boxing arguments or the result.
func ConcatString(x, y string) string {
	if len(x) >= 3 && len(y) >= 3 && x[len(x)-3] == 0xED && y[0] == 0xED {
		return concatSurrogate(x, y)
	}
	if len(x)+len(y) < growFrom {
		return x + y
	}
	return stringConcat(x, y)
}

// ConcatStringInt concatenates `prefix` with the decimal formatting of `n`
// in a single allocation for short prefixes. Decimal digits are pure ASCII, so
// they never join with a trailing surrogate in `prefix`.
func ConcatStringInt(prefix string, n int32) string {
	if len(prefix) <= 32 {
		var buf [48]byte
		k := copy(buf[:], prefix)
		out := strconv.AppendInt(buf[:k], int64(n), 10)
		return string(out)
	}
	return stringConcat(prefix, strconv.Itoa(int(n)))
}

func concatSurrogate(x, y string) string {
	hi, n := decode(x[len(x)-3:])
	lo, m := decode(y)
	if n == 3 && m == 3 && hi >= 0xD800 && hi <= 0xDBFF && lo >= 0xDC00 && lo <= 0xDFFF {
		pair := 0x10000 + (hi-0xD800)<<10 + lo - 0xDC00
		return x[:len(x)-3] + string(pair) + y[3:]
	}
	return stringConcat(x, y)
}

// CompareStrings orders strings by UTF-16 code units, as JS does.
func CompareStrings(a, b string) int {
	i := 0
	for i < len(a) && i < len(b) && a[i] == b[i] {
		i++
	}
	if i == len(a) || i == len(b) {
		return len(a) - len(b)
	}
	if a[i] < 0x80 && b[i] < 0x80 {
		return int(a[i]) - int(b[i])
	}
	// both differ inside the code point starting at the last lead byte
	for i > 0 && a[i]&0xC0 == 0x80 {
		i--
	}
	// the code points that differ decide: by their first UTF-16 unit, which
	// for one past the BMP is a high surrogate, below U+E000
	x, n := decode(a[i:])
	y, m := decode(b[i:])
	unit := func(r rune) int {
		if r >= 0x10000 {
			return int(0xD800 + ((r - 0x10000) >> 10))
		}
		return int(r)
	}
	if unit(x) != unit(y) {
		return unit(x) - unit(y)
	}
	// one high surrogate, alone in one string and of a pair in the other:
	// the unit after it decides, the low surrogate of the pair against
	// what follows the lone one, and the end of a string is the least
	second := func(rest string, r rune) int {
		if r >= 0x10000 {
			return int(0xDC00 + (r-0x10000)&0x3FF)
		}
		if rest == "" {
			return -1
		}
		next, _ := decode(rest)
		return unit(next)
	}
	return second(a[i+n:], x) - second(b[i+m:], y)
}

// QuoteJSON is JS `JSON.stringify` of a string; a lone surrogate is
// escaped.
func QuoteJSON(s string) string {
	var b strings.Builder
	quoteTo(&b, s)
	return b.String()
}

// quoteTo writes QuoteJSON of `s`.
func quoteTo(b *strings.Builder, s string) {
	b.WriteByte('"')
	if plainJSON(s) {
		b.WriteString(s)
		b.WriteByte('"')
		return
	}
	for len(s) > 0 {
		r, n := decode(s)
		switch {
		case r == '"':
			b.WriteString(`\"`)
		case r == '\\':
			b.WriteString(`\\`)
		case r == '\b':
			b.WriteString(`\b`)
		case r == '\f':
			b.WriteString(`\f`)
		case r == '\n':
			b.WriteString(`\n`)
		case r == '\r':
			b.WriteString(`\r`)
		case r == '\t':
			b.WriteString(`\t`)
		case r < 0x20 || r >= 0xD800 && r <= 0xDFFF:
			hex := strconv.FormatInt(int64(r), 16)
			b.WriteString(`\u` + strings.Repeat("0", 4-len(hex)) + hex)
		default:
			b.WriteString(s[:n])
		}
		s = s[n:]
	}
	b.WriteByte('"')
}

// plainJSON is whether `s` quotes to itself: no byte to escape and no lone
// surrogate, whose WTF-8 starts with 0xED.
func plainJSON(s string) bool {
	for i := 0; i < len(s); i++ {
		if c := s[i]; c < 0x20 || c == '"' || c == '\\' || c == 0xED {
			return false
		}
	}
	return true
}

// wellFormed is `s` with each lone surrogate replaced by U+FFFD, as Node
// writes a string to a stream.
func wellFormed(s string) string {
	if strings.IndexByte(s, 0xED) < 0 {
		return s
	}
	buf := make([]byte, 0, len(s))
	for len(s) > 0 {
		r, n := decode(s)
		if r >= 0xD800 && r <= 0xDFFF {
			r = utf8.RuneError
		}
		buf = utf8.AppendRune(buf, r)
		s = s[n:]
	}
	return string(buf)
}

// position is `i` clamped into `0..n`, negative counting from the end when
// `fromEnd`, as JS `slice` takes it.
// ascii is whether each UTF-16 unit of `s` is its byte, so that a place in
// units is a place in bytes and no copy in UTF-16 is needed.
func ascii(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] >= 0x80 {
			return false
		}
	}
	return true
}

func position(i int32, n int, fromEnd bool) int {
	k := int(i)
	if k < 0 && fromEnd {
		k += n
	}
	return max(0, min(k, n))
}

// lone is whether `s` holds a lone surrogate: its WTF-8 bytes are not in
// a string where it is half of a pair, so a search for it goes by units.
func lone(s string) bool {
	for i := 0; i+1 < len(s); i++ {
		if s[i] == 0xED && s[i+1] >= 0xA0 {
			return true
		}
	}
	return false
}

// unitIndexOf is the unit index of the first, or with `last` the last,
// occurrence of `want` in `units`, or -1 when absent.
func unitIndexOf(units, want []uint16, last bool) int {
	n := len(units) - len(want)
	for i := 0; i <= n; i++ {
		k := i
		if last {
			k = n - i
		}
		if slices.Equal(units[k:k+len(want)], want) {
			return k
		}
	}
	return -1
}

// unitIndex is the unit position of the first, or with `last` the last,
// `part` in `s`, comparing UTF-16 code units.
func unitIndex(s, part string, last bool) Opt[int32] {
	if k := unitIndexOf(utf16Units(s), utf16Units(part), last); k >= 0 {
		return Opt[int32]{Val: int32(k), Ok: true}
	}
	return Opt[int32]{}
}

// asciiChars is each ASCII byte as a one-byte string in static read-only data,
// avoiding per-character allocations and retaining no backing string on Chars.
var asciiChars = [128]string{
	"\x00", "\x01", "\x02", "\x03", "\x04", "\x05", "\x06", "\x07",
	"\x08", "\x09", "\x0a", "\x0b", "\x0c", "\x0d", "\x0e", "\x0f",
	"\x10", "\x11", "\x12", "\x13", "\x14", "\x15", "\x16", "\x17",
	"\x18", "\x19", "\x1a", "\x1b", "\x1c", "\x1d", "\x1e", "\x1f",
	" ", "!", "\"", "#", "$", "%", "&", "'",
	"(", ")", "*", "+", ",", "-", ".", "/",
	"0", "1", "2", "3", "4", "5", "6", "7",
	"8", "9", ":", ";", "<", "=", ">", "?",
	"@", "A", "B", "C", "D", "E", "F", "G",
	"H", "I", "J", "K", "L", "M", "N", "O",
	"P", "Q", "R", "S", "T", "U", "V", "W",
	"X", "Y", "Z", "[", "\\", "]", "^", "_",
	"`", "a", "b", "c", "d", "e", "f", "g",
	"h", "i", "j", "k", "l", "m", "n", "o",
	"p", "q", "r", "s", "t", "u", "v", "w",
	"x", "y", "z", "{", "|", "}", "~", "\x7f",
}

// DecodeCharLen is the byte width of the first WTF-8 code point in non-empty `s`.
func DecodeCharLen(s string) int {
	_, n := decode(s)
	return n
}

// Chars is the code points of a string, each a string.
func Chars(s string) []string {
	if len(s) == 0 {
		return []string{}
	}
	asciiOnly := true
	count := 0
	for i := 0; i < len(s); i++ {
		b := s[i]
		if b < 0x80 {
			count++
		} else {
			asciiOnly = false
			if b&0xC0 != 0x80 {
				count++
			}
		}
	}
	if asciiOnly {
		out := make([]string, len(s))
		for i := 0; i < len(s); i++ {
			out[i] = asciiChars[s[i]]
		}
		return out
	}
	out := make([]string, 0, count)
	for len(s) > 0 {
		if s[0] < 0x80 {
			out = append(out, asciiChars[s[0]])
			s = s[1:]
			continue
		}
		_, n := decode(s)
		out = append(out, s[:n])
		s = s[n:]
	}
	return out
}

// FromCharCode is the string of one code unit, as JS `String.fromCharCode`.
func FromCharCode(code Value) Value {
	return fromUnits([]uint16{uint16(code.(int32))})
}

func utf16Len(s string) int { return int(stringLength(s)) }
