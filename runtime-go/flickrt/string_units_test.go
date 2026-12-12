package flickrt

import (
	"reflect"
	"slices"
	"testing"
)

// The strings a place in UTF-16 units is tested on: of ASCII, of the BMP on
// both sides of the surrogates, past the BMP, and with a lone surrogate.
var unitStrings = []string{
	"", "a", "abc", "0123456789", "a\x00b", "é", "aéb", "\uE000", "\uFFFD", "ｚ", "😀", "a😀b", "😀😀",
	"z😀ｚ", "\xED\xA0\x80", "a\xED\xB0\x80", "\xED\xA0\x80x", "é😀\uE000z",
	// the high surrogate of 😀 alone, then nothing, a unit below and a unit above its low one
	"\xED\xA0\xBD", "\xED\xA0\xBDa", "\xED\xA0\xBD\uE000", "\xED\xA0\xBD\xED\xA0\xBD",
}

// unitsOf is the reference: the whole string in UTF-16.
func unitsOf(s string) []uint16 { return utf16Units(s) }

func TestPlacesInAStringAreItsUtf16Units(t *testing.T) {
	for _, fb := range []*Fiber{nil, &Fiber{}, rootFiber()} {
		for _, s := range unitStrings {
			units := unitsOf(s)
			for k := -2; k <= len(units)+1; k++ {
				code := NoneOpt[int32]()
				if k >= 0 && k < len(units) {
					code = SomeOpt(int32(units[k]))
				}
				if got := CharCodeAt(fb, int32(k), s); got != code {
					t.Errorf("CharCodeAt %d of %q: %v, want %v", k, s, got, code)
				}
				char := NoneOpt[string]()
				if k >= 0 && k < len(units) {
					char = SomeOpt(fromUnits(units[k : k+1]))
				}
				if got := CharAt(fb, int32(k), s); got != char {
					t.Errorf("CharAt %d of %q: %v, want %v", k, s, got, char)
				}
				for to := -2; to <= len(units)+1; to++ {
					from, end := position(int32(k), len(units), true), position(int32(to), len(units), true)
					want := ""
					if from < end {
						want = fromUnits(units[from:end])
					}
					if got := Slice(fb, int32(k), int32(to), s); got != want {
						t.Errorf("Slice %d %d of %q: %q, want %q", k, to, s, got, want)
					}
				}
			}
		}
	}
}

func TestStringsCompareByTheirUtf16Units(t *testing.T) {
	sign := func(n int) int {
		switch {
		case n < 0:
			return -1
		case n > 0:
			return 1
		}
		return 0
	}
	byUnits := func(a, b string) int {
		x, y := unitsOf(a), unitsOf(b)
		for k := 0; k < len(x) && k < len(y); k++ {
			if x[k] != y[k] {
				return int(x[k]) - int(y[k])
			}
		}
		return len(x) - len(y)
	}
	for _, a := range unitStrings {
		for _, b := range unitStrings {
			if got, want := sign(CompareStrings(a, b)), sign(byUnits(a, b)); got != want {
				t.Errorf("%q against %q: %d, want %d", a, b, got, want)
			}
		}
	}
}

func TestAsciiLiteralOrderMatchesUtf16Comparison(t *testing.T) {
	asciiLits := []string{"", "\x00", "0", "9", "A", "Z", "a", "m", "z", "~", "\x7f", "ab", "abc", "0123456789"}
	candidates := append([]string(nil), unitStrings...)
	candidates = append(candidates,
		"\uE000", "\U00010000", "a\uE000", "a\U00010000", "0\uE000", "9\U00010000",
		"a\x80\xFFb", "\x80", "\xFF", "\xED\xBF\xBF", "\xED\xA0\x80\xED\xB0\x80",
	)
	for _, lit := range asciiLits {
		for _, s := range candidates {
			if (s < lit) != (CompareStrings(s, lit) < 0) {
				t.Errorf("(%q < %q) = %v, CompareStrings = %d", s, lit, s < lit, CompareStrings(s, lit))
			}
			if (s <= lit) != (CompareStrings(s, lit) <= 0) {
				t.Errorf("(%q <= %q) = %v, CompareStrings = %d", s, lit, s <= lit, CompareStrings(s, lit))
			}
			if (s > lit) != (CompareStrings(s, lit) > 0) {
				t.Errorf("(%q > %q) = %v, CompareStrings = %d", s, lit, s > lit, CompareStrings(s, lit))
			}
			if (s >= lit) != (CompareStrings(s, lit) >= 0) {
				t.Errorf("(%q >= %q) = %v, CompareStrings = %d", s, lit, s >= lit, CompareStrings(s, lit))
			}
			if (lit < s) != (CompareStrings(lit, s) < 0) {
				t.Errorf("(%q < %q) = %v, CompareStrings = %d", lit, s, lit < s, CompareStrings(lit, s))
			}
			if (lit <= s) != (CompareStrings(lit, s) <= 0) {
				t.Errorf("(%q <= %q) = %v, CompareStrings = %d", lit, s, lit <= s, CompareStrings(lit, s))
			}
			if (lit > s) != (CompareStrings(lit, s) > 0) {
				t.Errorf("(%q > %q) = %v, CompareStrings = %d", lit, s, lit > s, CompareStrings(lit, s))
			}
			if (lit >= s) != (CompareStrings(lit, s) >= 0) {
				t.Errorf("(%q >= %q) = %v, CompareStrings = %d", lit, s, lit >= s, CompareStrings(lit, s))
			}
		}
	}
	// Non-ASCII strings U+E000 vs U+10000 diverge between UTF-8 and UTF-16 order:
	// UTF-8 has 0xEE < 0xF0, whereas UTF-16 has 0xE000 > 0xD800.
	if !("\uE000" < "\U00010000") || !(CompareStrings("\uE000", "\U00010000") > 0) {
		t.Fatal("expected U+E000 vs U+10000 to differ between UTF-8 and UTF-16")
	}
}

func TestCharsAndDecodeCharLenMatchAcrossEdgeCases(t *testing.T) {
	cases := append([]string(nil), unitStrings...)
	cases = append(cases, "\x00\x7f", "a\x80\x80\xFF😀b", "\xED\xA0\x80\xED\xBF\xBF")
	for _, s := range cases {
		got := Chars(s)
		if got == nil {
			t.Fatalf("Chars(%q) returned nil slice", s)
		}
		var stepped []string
		for i := 0; i < len(s); {
			if s[i] < 0x80 {
				stepped = append(stepped, s[i:i+1])
				i++
			} else {
				n := DecodeCharLen(s[i:])
				if n <= 0 || i+n > len(s) {
					t.Fatalf("DecodeCharLen(%q[%d:]) = %d", s, i, n)
				}
				stepped = append(stepped, s[i:i+n])
				i += n
			}
		}
		if stepped == nil {
			stepped = []string{}
		}
		if !reflect.DeepEqual(got, stepped) {
			t.Errorf("Chars(%q) = %q, DecodeCharLen loop = %q", s, got, stepped)
		}
	}
	// All 128 ASCII table entries match their single byte.
	for b := 0; b < 128; b++ {
		if len(asciiChars[b]) != 1 || asciiChars[b][0] != byte(b) {
			t.Fatalf("asciiChars[%d] = %q", b, asciiChars[b])
		}
	}
}

func TestTheHashOfAStringIsOfItsUtf16Units(t *testing.T) {
	for _, s := range unitStrings {
		units := unitsOf(s)
		h := int32(5381)
		for i := len(units) - 1; i >= 0; i-- {
			h = h*33 ^ int32(units[i])
		}
		if got := hashString(s); got != optimize(h) {
			t.Errorf("hash of %q: %d, want %d", s, got, optimize(h))
		}
	}
}

func TestStringSearchesMatchUtf16Reference(t *testing.T) {
	refIndex := func(hay, needle []uint16, last bool) int {
		n := len(hay) - len(needle)
		for i := 0; i <= n; i++ {
			k := i
			if last {
				k = n - i
			}
			if slices.Equal(hay[k:k+len(needle)], needle) {
				return k
			}
		}
		return -1
	}
	for _, s := range unitStrings {
		su := unitsOf(s)
		for _, p := range unitStrings {
			pu := unitsOf(p)
			wantIdx := refIndex(su, pu, false)
			if got := Includes(p, s); got != (wantIdx >= 0) {
				t.Errorf("Includes(%q, %q) = %v, want %v", p, s, got, wantIdx >= 0)
			}
			wantStart := len(su) >= len(pu) && slices.Equal(su[:len(pu)], pu)
			if got := StartsWith(p, s); got != wantStart {
				t.Errorf("StartsWith(%q, %q) = %v, want %v", p, s, got, wantStart)
			}
			wantEnd := len(su) >= len(pu) && slices.Equal(su[len(su)-len(pu):], pu)
			if got := EndsWith(p, s); got != wantEnd {
				t.Errorf("EndsWith(%q, %q) = %v, want %v", p, s, got, wantEnd)
			}
			if len(pu) > 0 {
				var wantSplit []Value
				start := 0
				for i := 0; i <= len(su)-len(pu); {
					if slices.Equal(su[i:i+len(pu)], pu) {
						wantSplit = append(wantSplit, fromUnits(su[start:i]))
						i += len(pu)
						start = i
						continue
					}
					i++
				}
				wantSplit = append(wantSplit, fromUnits(su[start:]))
				if got := Split(p, s); !reflect.DeepEqual(got, wantSplit) {
					t.Errorf("Split(%q, %q) = %q, want %q", p, s, got, wantSplit)
				}
				var wantRep []uint16
				repl := unitsOf("\xED\xA0\xBD")
				for i := 0; i < len(su); {
					if i+len(pu) <= len(su) && slices.Equal(su[i:i+len(pu)], pu) {
						wantRep = append(wantRep, repl...)
						i += len(pu)
						continue
					}
					wantRep = append(wantRep, su[i])
					i++
				}
				if got, want := StringReplaceAll(p, "\xED\xA0\xBD", s), fromUnits(wantRep); got != want {
					t.Errorf("StringReplaceAll(%q, hi, %q) = %q, want %q", p, s, got, want)
				}
			}
		}
	}
}
