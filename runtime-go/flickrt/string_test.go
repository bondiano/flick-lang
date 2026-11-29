package flickrt

import (
	"reflect"
	"strconv"
	"strings"
	"testing"
)

func TestStringsCountUTF16CodeUnits(t *testing.T) {
	s := "a\U0001F30Db"
	if Length(s) != int32(4) {
		t.Errorf("length %v", Length(s))
	}
	high := Slice(int32(1), int32(2), s).(string)
	low := Slice(int32(2), int32(3), s).(string)
	if Length(high) != int32(1) || Length(low) != int32(1) {
		t.Error("a half of a pair is one code unit")
	}
	if Concat(high, low) != "\U0001F30D" {
		t.Errorf("the halves join into the pair: %q", Concat(high, low))
	}
	if Concat(Concat("a", high), Concat(low, "b")) != s {
		t.Error("joining back gives the string")
	}
	if QuoteJSON(high) != `"\ud83c"` {
		t.Errorf("a lone surrogate is escaped: %s", QuoteJSON(high))
	}
	if wellFormed(high+"x") != "�x" {
		t.Error("output replaces a lone surrogate")
	}
	if CodePointAt(int32(1), s).(*Data).Fields()[0] != int32(0x1F30D) {
		t.Error("code point at a pair")
	}
	if CharCodeAt(int32(2), s).(*Data).Fields()[0] != int32(0xDF0D) {
		t.Error("code unit inside a pair")
	}
	if IndexOf("b", s).(*Data).Fields()[0] != int32(3) {
		t.Error("index counts code units")
	}
	if IndexOf(low, s).(*Data).Fields()[0] != int32(2) || IndexOf(high, s).(*Data).Fields()[0] != int32(1) {
		t.Error("a lone surrogate is found as half of a pair")
	}
	if LastIndexOf(low, Concat(s, s)).(*Data).Fields()[0] != int32(6) || IndexOf(low, "ab") != None {
		t.Error("the last half of a pair, and none")
	}
	if Substring(int32(3), int32(-1), s) != "a\U0001F30D" {
		t.Error("substring swaps its bounds and reads negative as 0")
	}
	if len(Chars(s).([]Value)) != 3 {
		t.Error("chars are code points")
	}
}

// String searches, splits, replacements, checks, and codecs must match UTF-16
// code units, including lone surrogate halves inside surrogate pairs (#1202).
func TestStringSearchesFindLoneSurrogates(t *testing.T) {
	emoji := "\U0001F600"
	s := "a" + emoji + "b"
	high := Slice(int32(1), int32(2), s).(string)
	low := Slice(int32(2), int32(3), s).(string)
	lowHigh := ConcatString(low, high)
	twoEmoji := ConcatString(emoji, emoji)

	if Includes(high, s) != true || Includes(low, s) != true {
		t.Errorf("Includes missed lone half: high=%v low=%v", Includes(high, s), Includes(low, s))
	}
	if Includes(ConcatString("a", high), s) != true || Includes(ConcatString(low, "b"), s) != true {
		t.Error("Includes missed multi-unit needle with lone half")
	}
	if Includes(lowHigh, twoEmoji) != true || Includes(high, "\U0001F30D") != false {
		t.Error("Includes across pair boundary or mismatched pair")
	}
	if StartsWith(high, emoji) != true || StartsWith(low, emoji) != false {
		t.Errorf("StartsWith: high=%v low=%v", StartsWith(high, emoji), StartsWith(low, emoji))
	}
	if StartsWith(ConcatString("a", high), s) != true || StartsWith(ConcatString(high, "b"), emoji+"b") != false {
		t.Error("StartsWith multi-unit with lone half")
	}
	if EndsWith(low, emoji) != true || EndsWith(high, emoji) != false {
		t.Errorf("EndsWith: low=%v high=%v", EndsWith(low, emoji), EndsWith(high, emoji))
	}
	if EndsWith(ConcatString(low, "b"), s) != true || EndsWith(ConcatString("a", low), "a"+emoji) != false {
		t.Error("EndsWith multi-unit with lone half")
	}
	if IndexOf(high, s).(*Data).Fields()[0] != int32(1) || IndexOf(low, s).(*Data).Fields()[0] != int32(2) {
		t.Error("IndexOf lone half")
	}
	if IndexOf(lowHigh, twoEmoji).(*Data).Fields()[0] != int32(1) {
		t.Error("IndexOf low+high across two pairs")
	}
	if LastIndexOf(high, ConcatString(s, s)).(*Data).Fields()[0] != int32(5) ||
		LastIndexOf(low, ConcatString(s, s)).(*Data).Fields()[0] != int32(6) {
		t.Error("LastIndexOf lone half")
	}
	if got, want := Split(high, s), []Value{"a", ConcatString(low, "b")}; !reflect.DeepEqual(got, want) {
		t.Errorf("Split high: got %q, want %q", got, want)
	}
	if got, want := Split(low, s), []Value{ConcatString("a", high), "b"}; !reflect.DeepEqual(got, want) {
		t.Errorf("Split low: got %q, want %q", got, want)
	}
	if got, want := Split(lowHigh, twoEmoji), []Value{high, low}; !reflect.DeepEqual(got, want) {
		t.Errorf("Split low+high: got %q, want %q", got, want)
	}
	if got, want := StringReplaceAll(high, "X", s), ConcatString("aX", ConcatString(low, "b")); got != want {
		t.Errorf("StringReplaceAll high: got %q, want %q", got, want)
	}
	if got, want := StringReplaceAll(low, "X", s), ConcatString(ConcatString("a", high), "Xb"); got != want {
		t.Errorf("StringReplaceAll low: got %q, want %q", got, want)
	}
	if got := StringReplaceAll(lowHigh, "", twoEmoji); got != emoji {
		t.Errorf("StringReplaceAll joining pairs: got %q, want %q", got, emoji)
	}
	if got, want := StringReplaceAll("x", lowHigh, "xx"), ConcatString(ConcatString(low, emoji), high); got != want {
		t.Errorf("StringReplaceAll replacement joining pairs: got %q, want %q", got, want)
	}
	if got, want := Repeat(int32(2), lowHigh), ConcatString(ConcatString(low, emoji), high); got != want {
		t.Errorf("Repeat joining pairs: got %q, want %q", got, want)
	}
	if !CheckIncludes(high).(*check).test(nil, s) {
		t.Error("CheckIncludes missed lone high half")
	}
	if !CheckStartsWith(high).(*check).test(nil, emoji) || CheckStartsWith(low).(*check).test(nil, emoji) {
		t.Error("CheckStartsWith lone surrogate half")
	}
	if !CheckEndsWith(low).(*check).test(nil, emoji) || CheckEndsWith(high).(*check).test(nil, emoji) {
		t.Error("CheckEndsWith lone surrogate half")
	}
	kv := codecOf(CodecSplitKeyValue(",", high))
	decoded, issues := kv.decode(nil, s)
	if issues != nil {
		t.Fatalf("CodecSplitKeyValue decode failed: %v", issues)
	}
	wantEntries := []Value{[]Value{"a", ConcatString(low, "b")}}
	if !reflect.DeepEqual(decoded, wantEntries) {
		t.Errorf("CodecSplitKeyValue decode: got %#v, want %#v", decoded, wantEntries)
	}
	if encoded, encIssues := kv.encode(nil, wantEntries); encIssues != nil || encoded != s {
		t.Errorf("CodecSplitKeyValue encode: got (%q, %v), want (%q, nil)", encoded, encIssues, s)
	}
}

func TestStringsOrderByCodeUnits(t *testing.T) {
	// U+FF61 is above the high surrogate of U+1F600 in UTF-16, below it in UTF-8
	if CompareStrings("｡", "\U0001F600") <= 0 {
		t.Error("UTF-16 order")
	}
	if CompareStrings("ab", "abc") >= 0 || CompareStrings("b", "abc") <= 0 || CompareStrings("x", "x") != 0 {
		t.Error("prefixes and plain order")
	}
}

// `++` onto the latest string of a buffer grows it in place; strings made
// before keep their text, and `++` onto an older one copies.
func TestConcatGrowsWithoutChangingStrings(t *testing.T) {
	base := strings.Repeat("a", 100)
	s := Concat(base, "b").(string)
	t1 := Concat(s, "c").(string)
	t2 := Concat(s, "d").(string) // s is no longer the latest: copied
	t3 := Concat(t1, "e").(string)
	if s != base+"b" || t1 != base+"bc" || t2 != base+"bd" || t3 != base+"bce" {
		t.Fatalf("got %q %q %q %q", s[100:], t1[100:], t2[100:], t3[100:])
	}
	acc := ""
	for i := 0; i < 5000; i++ {
		acc = Concat(acc, strconv.Itoa(i)+";").(string)
	}
	if !strings.HasPrefix(acc, "0;1;2;") || !strings.HasSuffix(acc, "4999;") {
		t.Fatal("a grown string lost its text")
	}
}

func BenchmarkConcatPieces(b *testing.B) {
	pieces := make([]Value, 20000)
	for i := range pieces {
		pieces[i] = strconv.Itoa(i) + ";"
	}
	for n := 0; n < b.N; n++ {
		var acc Value = ""
		for _, p := range pieces {
			acc = Concat(acc, p)
		}
	}
}
