package flickrt

import (
	"math"
	"testing"
)

func TestOrderingBoundaryZeroAllocsAndParity(t *testing.T) {
	cases := []struct {
		ord  int8
		er   Value
		show string
	}{
		{OrdLT, LT, "LT"},
		{OrdEQ, EQ, "EQ"},
		{OrdGT, GT, "GT"},
	}

	for _, tc := range cases {
		boxed := BoxOrdering(tc.ord)
		if boxed != tc.er {
			t.Fatalf("BoxOrdering(%d) = %#v, want singleton %#v", tc.ord, boxed, tc.er)
		}
		if got := AsOrdering(boxed); got != tc.ord {
			t.Fatalf("AsOrdering(%#v) = %d, want %d", boxed, got, tc.ord)
		}
		fresh := &Data{Tag: OrderingTag(tc.ord)}
		if got := AsOrdering(fresh); got != tc.ord {
			t.Fatalf("AsOrdering(fresh %q) = %d, want %d", fresh.Tag, got, tc.ord)
		}
		if got, want := HashOrdering(tc.ord), Hash(tc.er).(int32); got != want {
			t.Fatalf("HashOrdering(%d) = %d, want %d", tc.ord, got, want)
		}
		if got, want := ShowOrdering(tc.ord), Show(tc.er).(string); got != want {
			t.Fatalf("ShowOrdering(%d) = %q, want %q", tc.ord, got, want)
		}
		opt := SomeOpt(tc.ord)
		if got := AsOptOrdering(BoxOptOrdering(opt)); got != opt {
			t.Fatalf("OptOrdering roundtrip(%v) = %v", opt, got)
		}
	}

	if got := AsOptOrdering(BoxOptOrdering(Opt[int8]{})); got != (Opt[int8]{}) {
		t.Fatalf("None OptOrdering roundtrip = %v", got)
	}
	if FieldOrdering(nil) != 0 || FieldOptOrdering(nil) != (Opt[int8]{}) {
		t.Fatal("nil field adapters must return zero values")
	}

	var sink Value
	allocs := testing.AllocsPerRun(1000, func() {
		sink = BoxOrdering(OrdInt(3, 5))
		_ = AsOrdering(sink)
	})
	if allocs != 0 {
		t.Fatalf("BoxOrdering + AsOrdering allocated %v times, want 0", allocs)
	}
}

func TestOrdHelpersMatchErasedCompare(t *testing.T) {
	floats := []float64{math.Inf(-1), -1.5, math.Copysign(0, -1), 0, 2.5, math.Inf(1), math.NaN()}
	for _, x := range floats {
		for _, y := range floats {
			got := BoxOrdering(OrdFloat(x, y))
			want := CompareFloat(x, y)
			if got != want {
				t.Fatalf("OrdFloat(%v, %v) -> %#v, want %#v", x, y, got, want)
			}
		}
	}
	strings := []string{"", "Z", "a", "z", "é", "😀", "ｚ"}
	for _, x := range strings {
		for _, y := range strings {
			got := BoxOrdering(OrdString(x, y))
			want := CompareString(x, y)
			if got != want {
				t.Fatalf("OrdString(%q, %q) -> %#v, want %#v", x, y, got, want)
			}
		}
	}
	if NumberSign(-3) != OrdLT || NumberSign(0) != OrdEQ || NumberSign(4) != OrdGT || NumberSign(math.NaN()) != OrdLT {
		t.Fatal("NumberSign mismatch")
	}
	if LocaleCompare("en", "b", "a") != OrdLT || LocaleCompare("en", "a", "a") != OrdEQ || LocaleCompare("en", "a", "b") != OrdGT {
		t.Fatal("LocaleCompare mismatch")
	}
}
