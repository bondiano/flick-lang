package flickrt

import (
	"math/big"
	"math/rand"
	"testing"
)

func TestBigIntStepAllocsPerRun(t *testing.T) {
	for _, modText := range []string{
		"1000000007",
		"18446744073709551616",
		"340282366920938463463374607431768211457",
		"115792089237316195423570985008687907853269984665640564039457584007913129639937",
	} {
		x := BigLit("1234567890123456789")
		a := BigLit("6364136223846793005")
		b := BigLit("1442695040888963407")
		m := BigLit(modText)

		var sink *big.Int
		allocs := testing.AllocsPerRun(100, func() {
			sink = RemBigIntoL(AddBigIntoL(MulBig(x, a), b), m)
		})
		if allocs != 1 {
			t.Fatalf("(x * a + b) %% %s allocated %v objects/run, want 1", modText, allocs)
		}
		want := new(big.Int).Rem(new(big.Int).Add(new(big.Int).Mul(x, a), b), m)
		if sink.Cmp(want) != 0 {
			t.Fatalf("got %s, want %s", sink, want)
		}
		if x.String() != "1234567890123456789" ||
			a.String() != "6364136223846793005" ||
			b.String() != "1442695040888963407" ||
			m.String() != modText {
			t.Fatalf("input BigInt mutated: x=%s a=%s b=%s m=%s", x, a, b, m)
		}
	}
}

func TestBigIntKnuthDivRemDifferential(t *testing.T) {
	rng := rand.New(rand.NewSource(1046))
	randWords := func(n int) *big.Int {
		w := make([]big.Word, n)
		for i := range w {
			switch rng.Intn(5) {
			case 0:
				w[i] = ^big.Word(0)
			case 1:
				w[i] = 0
			case 2:
				w[i] = 1
			default:
				w[i] = big.Word(rng.Uint64())
			}
		}
		z := newBig().SetBits(w)
		if rng.Intn(2) == 1 {
			z.Neg(z)
		}
		return z
	}

	for iter := 0; iter < 4000; iter++ {
		a := randWords(1 + rng.Intn(7))
		b := randWords(1 + rng.Intn(5))
		if b.Sign() == 0 {
			continue
		}
		wantQ := new(big.Int).Quo(a, b)
		wantR := new(big.Int).Rem(a, b)
		if gotQ := DivBig(a, b); gotQ.Cmp(wantQ) != 0 {
			t.Fatalf("DivBig(%s, %s) = %s, want %s", a, b, gotQ, wantQ)
		}
		if gotR := RemBig(a, b); gotR.Cmp(wantR) != 0 {
			t.Fatalf("RemBig(%s, %s) = %s, want %s", a, b, gotR, wantR)
		}
		if gotQL := DivBigIntoL(AddBig(a, bigZero), b); gotQL.Cmp(wantQ) != 0 {
			t.Fatalf("DivBigIntoL(%s, %s) = %s, want %s", a, b, gotQL, wantQ)
		}
		if gotQR := DivBigIntoR(a, AddBig(b, bigZero)); gotQR.Cmp(wantQ) != 0 {
			t.Fatalf("DivBigIntoR(%s, %s) = %s, want %s", a, b, gotQR, wantQ)
		}
		if gotRL := RemBigIntoL(AddBig(a, bigZero), b); gotRL.Cmp(wantR) != 0 {
			t.Fatalf("RemBigIntoL(%s, %s) = %s, want %s", a, b, gotRL, wantR)
		}
		if gotRR := RemBigIntoR(a, AddBig(b, bigZero)); gotRR.Cmp(wantR) != 0 {
			t.Fatalf("RemBigIntoR(%s, %s) = %s, want %s", a, b, gotRR, wantR)
		}
	}
}

func TestBigIntIntoHelpersMatchFreshAndPreserveInputs(t *testing.T) {
	samples := []string{
		"0",
		"1",
		"-1",
		"7",
		"-7",
		"42",
		"-42",
		"18446744073709551615",
		"-18446744073709551615",
		"18446744073709551616",
		"-18446744073709551616",
		"340282366920938463463374607431768211457",
		"-340282366920938463463374607431768211457",
		"115792089237316195423570985008687907853269984665640564039457584007913129639937",
		"-115792089237316195423570985008687907853269984665640564039457584007913129639937",
	}

	type binCase struct {
		name  string
		fresh func(a, b *big.Int) *big.Int
		intoL func(dst, b *big.Int) *big.Int
		intoR func(a, dst *big.Int) *big.Int
	}
	ops := []binCase{
		{"Add", AddBig, AddBigIntoL, AddBigIntoR},
		{"Sub", SubBig, SubBigIntoL, SubBigIntoR},
		{"Mul", MulBig, MulBigIntoL, MulBigIntoR},
		{"Div", DivBig, DivBigIntoL, DivBigIntoR},
		{"Rem", RemBig, RemBigIntoL, RemBigIntoR},
	}

	for _, sa := range samples {
		for _, sb := range samples {
			for _, op := range ops {
				a := BigLit(sa)
				b := BigLit(sb)
				want := op.fresh(a, b)
				if a.String() != sa || b.String() != sb {
					t.Fatalf("%sBig mutated input (%s, %s)", op.name, sa, sb)
				}

				gotL := op.intoL(AddBig(a, bigZero), b)
				if gotL.Cmp(want) != 0 {
					t.Fatalf("%sBigIntoL(%s, %s) = %s, want %s", op.name, sa, sb, gotL, want)
				}
				if b.String() != sb {
					t.Fatalf("%sBigIntoL mutated right operand %s -> %s", op.name, sb, b)
				}

				gotR := op.intoR(a, AddBig(b, bigZero))
				if gotR.Cmp(want) != 0 {
					t.Fatalf("%sBigIntoR(%s, %s) = %s, want %s", op.name, sa, sb, gotR, want)
				}
				if a.String() != sa {
					t.Fatalf("%sBigIntoR mutated left operand %s -> %s", op.name, sa, a)
				}
			}
		}

		// NegBig & NegBigInto
		a := BigLit(sa)
		wantNeg := NegBig(a)
		gotNeg := NegBigInto(AddBig(a, bigZero))
		if gotNeg.Cmp(wantNeg) != 0 || a.String() != sa {
			t.Fatalf("NegBigInto(%s) = %s, want %s", sa, gotNeg, wantNeg)
		}
	}
}

func TestBigIntPowAndDefects(t *testing.T) {
	bases := []string{"0", "1", "-1", "2", "-3", "18446744073709551617", "-18446744073709551617"}
	exps := []string{"0", "1", "2", "3", "5", "10"}
	for _, sb := range bases {
		for _, se := range exps {
			base := BigLit(sb)
			exp := BigLit(se)
			want := PowBig(base, exp)
			gotL := PowBigIntoL(AddBig(base, bigZero), exp)
			gotR := PowBigIntoR(base, AddBig(exp, bigZero))
			if gotL.Cmp(want) != 0 || gotR.Cmp(want) != 0 {
				t.Fatalf("Pow(%s, %s): fresh=%s intoL=%s intoR=%s", sb, se, want, gotL, gotR)
			}
			if base.String() != sb || exp.String() != se {
				t.Fatalf("Pow mutated input (%s, %s)", sb, se)
			}
		}
	}

	// Negative exponent raises RangeError defect on fresh, IntoL, and IntoR.
	for _, fn := range []func(){
		func() { _ = PowBig(BigLit("2"), BigLit("-1")) },
		func() { _ = PowBigIntoL(AddBig(BigLit("2"), bigZero), BigLit("-1")) },
		func() { _ = PowBigIntoR(BigLit("2"), SubBig(BigLit("0"), BigLit("1"))) },
	} {
		func() {
			defer func() {
				r := recover()
				d, ok := r.(Defect)
				if !ok || d.Message != "RangeError: Exponent must be non-negative" {
					t.Fatalf("expected RangeError Defect, got %#v", r)
				}
			}()
			fn()
		}()
	}
}

func TestBigIntZeroDivRemFreshnessAndNilSafety(t *testing.T) {
	// Fresh DivBig/RemBig by zero must return a distinct temporary so an outer
	// Into* mutation never corrupts shared bigZero.
	r1 := AddBigIntoL(DivBig(BigLit("42"), BigLit("0")), BigLit("9"))
	r2 := AddBigIntoL(RemBig(BigLit("42"), BigLit("0")), BigLit("11"))
	if r1.String() != "9" || r2.String() != "11" || bigZero.Sign() != 0 {
		t.Fatalf("unexpected zero div/rem reuse: r1=%s r2=%s bigZero=%s", r1, r2, bigZero)
	}

	if got := FieldBigInt(nil); got.Sign() != 0 {
		t.Fatalf("FieldBigInt(nil) = %v, want 0", got)
	}
	if !EqBigInt(nil, bigZero) || CmpBigInt(nil, big.NewInt(1)) != -1 || ShowBigInt(nil) != "0n" {
		t.Fatalf("nil BigInt helpers did not normalize to 0n")
	}

	none := Opt[*big.Int]{}
	some := SomeOpt(BigLit("99"))
	if !IsNone(BoxOptBigInt(none)) || AsOptBigInt(BoxOptBigInt(none)).Ok {
		t.Fatalf("None Opt[*big.Int] round-trip failed")
	}
	if unboxed := AsOptBigInt(BoxOptBigInt(some)); !unboxed.Ok || unboxed.Val.String() != "99" {
		t.Fatalf("Some Opt[*big.Int] round-trip failed: %+v", unboxed)
	}
	if !EqOptBigInt(some, SomeOpt(BigLit("99"))) || EqOptBigInt(some, none) {
		t.Fatalf("EqOptBigInt mismatch")
	}
}

func TestBigIntWrapConversionsMatchMask64(t *testing.T) {
	mask := new(big.Int).SetUint64(^uint64(0))
	cases := []string{
		"0", "1", "-1", "127", "-128", "255", "-256",
		"2147483647", "-2147483648", "4294967295",
		"9223372036854775807", "-9223372036854775808",
		"18446744073709551615", "-18446744073709551616",
		"340282366920938463463374607431768211459",
		"-340282366920938463463374607431768211459",
	}
	for _, s := range cases {
		x := BigLit(s)
		want := new(big.Int).And(x, mask).Uint64()
		if got := BigIntToUInt64(x); got != want {
			t.Fatalf("BigIntToUInt64(%s) = %#x, want %#x", s, got, want)
		}
		if BigIntToInt64(x) != int64(want) ||
			BigIntToInt32(x) != int32(want) ||
			BigIntToUInt32(x) != uint32(want) ||
			BigIntToInt16(x) != int16(want) ||
			BigIntToUInt16(x) != uint16(want) ||
			BigIntToInt8(x) != int8(want) ||
			BigIntToUInt8(x) != uint8(want) {
			t.Fatalf("wrapping conversion mismatch for %s", s)
		}
	}
}
