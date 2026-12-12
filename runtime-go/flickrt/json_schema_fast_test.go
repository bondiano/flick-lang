package flickrt

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
	"testing"
)

func TestJsonStringsUnicodeSurrogatesAndErrors(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{`""`, ""},
		{`"hello world"`, "hello world"},
		{`"a\"b\\c\/d\be\ff\ng\rh\ti"`, "a\"b\\c/d\be\ff\ng\rh\ti"},
		{`"café 🚀 привет"`, "café 🚀 привет"},
		{`"\u0041\u00e9\uD83D\uDE00"`, "Aé😀"},
		{`"prefix\uD800suffix"`, "prefix\xed\xa0\x80suffix"},
		{`"prefix\uDC00suffix"`, "prefix\xed\xb0\x80suffix"},
		{`"🚀\uD83D\uDE00\n\uD800é"`, "🚀😀\n\xed\xa0\x80é"},
	}
	for _, tc := range cases {
		v, reason := parseJSON(tc.in)
		if reason != "" {
			t.Fatalf("parseJSON(%s) failed: %s", tc.in, reason)
		}
		if got := v.(string); got != tc.want {
			t.Fatalf("parseJSON(%s) = %q, want %q", tc.in, got, tc.want)
		}
		// Verify JsonReader matches parseJSON bit for bit.
		r := NewJsonReader(tc.in)
		gotR, ok := r.ReadString()
		if !ok || !r.EOF() || gotR != tc.want {
			t.Fatalf("JsonReader.ReadString(%s) = (%q, %v, eof=%v), want %q", tc.in, gotR, ok, r.EOF(), tc.want)
		}
		// Verify round-trip through JsonWriteString.
		var b strings.Builder
		JsonWriteString(&b, gotR)
		v2, reason2 := parseJSON(b.String())
		if reason2 != "" || v2.(string) != tc.want {
			t.Fatalf("round-trip %s -> %s -> (%q, %s)", tc.in, b.String(), v2, reason2)
		}
	}

	// Control characters and non-JSON whitespace must be rejected.
	bad := []string{
		"\"a\x00b\"",
		"\"a\nb\"",
		"\"a\x1fb\"",
		"\"\\x41\"",
		"\"\\u123\"",
		"\"unterminated",
		"\v1",
		"\f1",
		"\u00a01",
	}
	for _, in := range bad {
		if _, reason := parseJSON(in); reason == "" {
			t.Fatalf("parseJSON(%q) unexpectedly succeeded", in)
		}
		r := NewJsonReader(in)
		if _, ok := r.ReadString(); ok {
			t.Fatalf("JsonReader.ReadString(%q) unexpectedly succeeded", in)
		}
	}
}

func TestJsonNumbersBitExact(t *testing.T) {
	nums := []string{
		"0", "-0", "0.0", "-0.0", "1", "-1", "42", "-2147483648", "2147483647",
		"12.5", "-12.5", "0.1", "0.2", "0.3", "0.12345678901234",
		"0.00000000000001", "0.00000000000000001",
		"999999999999999", "-999999999999999", "99999999999999.9",
		"9007199254740991", "9007199254740992", "9007199254740993",
		"1234567890123456", "12345678901234567890",
		"1e0", "1e20", "1e-7", "1.5e-324", "1.7976931348623157e308",
	}
	for _, s := range nums {
		v, reason := parseJSON(s)
		if reason != "" {
			t.Fatalf("parseJSON(%s) failed: %s", s, reason)
		}
		want, _ := strconv.ParseFloat(s, 64)
		got := v.(float64)
		if math.Float64bits(got) != math.Float64bits(want) {
			t.Fatalf("parseJSON(%s) = %g (bits %x), want %g (bits %x)", s, got, math.Float64bits(got), want, math.Float64bits(want))
		}
		r := NewJsonReader(s)
		gotR, ok := r.ReadFloat64()
		if !ok || !r.EOF() || math.Float64bits(gotR) != math.Float64bits(want) {
			t.Fatalf("JsonReader.ReadFloat64(%s) = (%g, %v), want %g", s, gotR, ok, want)
		}
	}

	// Overflow to infinity parses in JsonParse (matching JS), but ReadFloat64 rejects non-finite.
	for _, inf := range []string{"1e309", "-1e309"} {
		v, reason := parseJSON(inf)
		if reason != "" || !math.IsInf(v.(float64), 0) {
			t.Fatalf("parseJSON(%s) = (%v, %s), want Inf", inf, v, reason)
		}
		r := NewJsonReader(inf)
		if _, ok := r.ReadFloat64(); ok {
			t.Fatalf("ReadFloat64(%s) unexpectedly accepted Inf", inf)
		}
	}

	// Leading zeros and malformed numbers must fail.
	for _, bad := range []string{"01", "-01", "00", "+1", ".5", "1.", "1e", "1e+", "-"} {
		if _, reason := parseJSON(bad); reason == "" {
			t.Fatalf("parseJSON(%s) unexpectedly succeeded", bad)
		}
		r := NewJsonReader(bad)
		if _, ok := r.ReadFloat64(); ok {
			t.Fatalf("ReadFloat64(%s) unexpectedly succeeded", bad)
		}
	}
}

func TestJsonObjectDuplicateKeysAndArrayIndexOrder(t *testing.T) {
	cases := []struct {
		name     string
		in       string
		wantKeys []string
		wantVals []float64
	}{
		{
			name:     "small duplicates",
			in:       `{"b":1,"a":2,"b":3,"c":4,"a":5}`,
			wantKeys: []string{"b", "a", "c"},
			wantVals: []float64{3, 5, 4},
		},
		{
			name:     "small array index order with duplicates",
			in:       `{"z":1,"10":2,"2":3,"01":4,"2":5,"0":6,"4294967294":7,"4294967295":8}`,
			wantKeys: []string{"0", "2", "10", "4294967294", "z", "01", "4294967295"},
			wantVals: []float64{6, 5, 2, 7, 1, 4, 8},
		},
		{
			name:     "large (>8) duplicates and array indices",
			in:       `{"k1":1,"k2":2,"k3":3,"k4":4,"k5":5,"k6":6,"k7":7,"k8":8,"k9":9,"10":10,"2":11,"k3":33,"2":22,"k10":100}`,
			wantKeys: []string{"2", "10", "k1", "k2", "k3", "k4", "k5", "k6", "k7", "k8", "k9", "k10"},
			wantVals: []float64{22, 10, 1, 2, 33, 4, 5, 6, 7, 8, 9, 100},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			v, reason := parseJSON(tc.in)
			if reason != "" {
				t.Fatalf("parseJSON failed: %s", reason)
			}
			rec := v.(*Record)
			if len(rec.keys) != len(tc.wantKeys) {
				t.Fatalf("keys = %v, want %v", rec.keys, tc.wantKeys)
			}
			for i, k := range tc.wantKeys {
				if rec.keys[i] != k || rec.vals[i].(float64) != tc.wantVals[i] {
					t.Fatalf("entry %d = (%q, %v), want (%q, %v)", i, rec.keys[i], rec.vals[i], k, tc.wantVals[i])
				}
			}
		})
	}
}

func TestSchemaIssueOrderingAndPositionalWrite(t *testing.T) {
	// Record with >4 fields (uses keyIndex map) AND numeric keys ("10", "2") so s.pos != nil.
	s := SchemaRecord(
		"10", SchemaNumber,
		"2", SchemaNumber,
		"a", SchemaInt,
		"b", SchemaString,
		"c", SchemaBool,
		"d", SchemaOption(SchemaString),
	)
	w := sch(s).jsonOf().(*wire)
	if w.keyIndex == nil || w.s.pos == nil {
		t.Fatalf("expected both keyIndex and s.pos to be populated")
	}

	// 1. Unknown key MUST come before missing key and per-field errors.
	_, issues := w.decode(nil, Rec("a", "wrong", "extra", 1.0))
	if len(issues) != 1 || issues[0].path != "extra" || issues[0].message != "an unknown key" {
		t.Fatalf("unknown-before-missing got %+v", issues)
	}

	// 2. Missing key MUST come before per-field errors, in UTF-16 s.labels order ("10" < "2" < "a" < "b" < "c" < "d").
	_, issues = w.decode(nil, Rec("a", "wrong", "b", 123.0, "c", true, "d", JsonNull))
	if len(issues) != 1 || issues[0].path != "10" || issues[0].message != "a missing key" {
		t.Fatalf("missing-order got %+v, want missing key at \"10\"", issues)
	}

	// 3. Per-field issue reported in UTF-16 s.labels order ("10" before "2" before "a").
	_, issues = w.decode(nil, Rec("2", "bad2", "10", "bad10", "a", "badA", "b", "ok", "c", true, "d", JsonNull))
	if len(issues) != 1 || issues[0].path != "10" {
		t.Fatalf("field-order got %+v, want issue at \"10\"", issues)
	}

	// 4. Positional record direct streaming write matches writeEncoded (JS key order: "2", "10", "a", "b", "c", "d").
	val, issues := w.decode(nil, Rec("10", 10.5, "2", 2.5, "a", 7.0, "b", "hi", "c", true, "d", JsonNull))
	if issues != nil {
		t.Fatalf("valid decode failed: %+v", issues)
	}
	var got, want strings.Builder
	gotIss, wantIss := w.write(nil, &got, val), w.writeEncoded(nil, &want, val)
	if gotIss != nil || wantIss != nil || got.String() != want.String() {
		t.Fatalf("positional write = (%v, %q), writeEncoded = (%v, %q)", gotIss, got.String(), wantIss, want.String())
	}
	expectedJSON := `{"2":2.5,"10":10.5,"a":7,"b":"hi","c":true,"d":null}`
	if got.String() != expectedJSON {
		t.Fatalf("positional write = %s, want %s", got.String(), expectedJSON)
	}

	// 5. Positional record write error order: NaN in BOTH "2" and "10" must report "10" first (UTF-16 label order)!
	badVal := Update(val, Rec("2", math.NaN(), "10", math.NaN()))
	var gotErr, wantErr strings.Builder
	gi, wi := w.write(nil, &gotErr, badVal), w.writeEncoded(nil, &wantErr, badVal)
	if fmt.Sprint(gi) != fmt.Sprint(wi) || len(gi) != 1 || gi[0].path != "10" {
		t.Fatalf("positional write error = %+v, want %+v (path \"10\")", gi, wi)
	}
}

func TestJsonReaderTypedScalars(t *testing.T) {
	// Int32 edge cases
	intOk := []struct {
		in   string
		want int32
	}{
		{"0", 0}, {"0.0", 0}, {"42", 42}, {"-42", -42}, {"1e2", 100},
		{"-2147483648", math.MinInt32}, {"2147483647", math.MaxInt32},
	}
	for _, tc := range intOk {
		r := NewJsonReader(tc.in)
		got, ok := r.ReadInt32()
		if !ok || !r.EOF() || got != tc.want {
			t.Fatalf("ReadInt32(%s) = (%d, %v), want %d", tc.in, got, ok, tc.want)
		}
	}
	for _, bad := range []string{"-0", "-0.0", "1.5", "2147483648", "-2147483649", `"42"`, "01"} {
		r := NewJsonReader(bad)
		if _, ok := r.ReadInt32(); ok {
			t.Fatalf("ReadInt32(%s) unexpectedly succeeded", bad)
		}
	}

	// Int64 / UInt64 / BigInt / Decimal string wire formats
	r64 := NewJsonReader(`"-9223372036854775808"`)
	if v, ok := r64.ReadInt64String(); !ok || v != math.MinInt64 {
		t.Fatalf("ReadInt64String min = (%d, %v)", v, ok)
	}
	ru64 := NewJsonReader(`"18446744073709551615"`)
	if v, ok := ru64.ReadUInt64String(); !ok || v != math.MaxUint64 {
		t.Fatalf("ReadUInt64String max = (%d, %v)", v, ok)
	}
	if _, ok := JsonBigIntParse("123456789012345678901234567890"); !ok {
		t.Fatalf("JsonBigIntParse failed")
	}
	if _, ok := JsonBigIntParse("+123"); ok {
		t.Fatalf("JsonBigIntParse accepted leading +")
	}
	var bb strings.Builder
	bigV, _ := new(big.Int).SetString("-99999999999999999999999", 10)
	JsonBigIntWrite(&bb, bigV)
	if bb.String() != `"-99999999999999999999999"` {
		t.Fatalf("JsonBigIntWrite = %s", bb.String())
	}
	dv, ok := JsonDecimalParse("123.4500")
	if !ok {
		t.Fatalf("JsonDecimalParse failed")
	}
	var db strings.Builder
	if !JsonDecimalWrite(&db, dv) || db.String() != `"123.45"` {
		t.Fatalf("JsonDecimalWrite = %s", db.String())
	}
}

func BenchmarkJsonParseLoadStored(b *testing.B) {
	b.ReportAllocs()
	for range b.N {
		v, reason := parseJSON(loadStored)
		if reason != "" || v == nil {
			b.Fatal(reason)
		}
	}
}

func BenchmarkSchemaDecodeLoadItem(b *testing.B) {
	parsed, _ := parseJSON(loadStored)
	w := loadItem.(*wire)
	b.ReportAllocs()
	b.ResetTimer()
	for range b.N {
		v, issues := w.decode(nil, parsed)
		if issues != nil || v == nil {
			b.Fatal(issues)
		}
	}
}

func BenchmarkSchemaWriteLoadItem(b *testing.B) {
	parsed, _ := parseJSON(loadStored)
	w := loadItem.(*wire)
	decoded, _ := w.decode(nil, parsed)
	b.ReportAllocs()
	b.ResetTimer()
	for range b.N {
		var buf strings.Builder
		if issues := w.write(nil, &buf, decoded); issues != nil {
			b.Fatal(issues)
		}
	}
}
