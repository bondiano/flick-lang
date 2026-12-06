package flickrt

import (
	"math/rand/v2"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"
)

func refCodePointAt(units []uint16, k int) Opt[int32] {
	if k < 0 || k >= len(units) {
		return Opt[int32]{}
	}
	u := rune(units[k])
	if u >= 0xD800 && u <= 0xDBFF && k+1 < len(units) && units[k+1] >= 0xDC00 && units[k+1] <= 0xDFFF {
		u = 0x10000 + (u-0xD800)<<10 + rune(units[k+1]) - 0xDC00
	}
	return SomeOpt(int32(u))
}

func refCharCodeAt(units []uint16, k int) Opt[int32] {
	if k < 0 || k >= len(units) {
		return Opt[int32]{}
	}
	return SomeOpt(int32(units[k]))
}

func refCharAt(units []uint16, k int) Opt[string] {
	if k < 0 || k >= len(units) {
		return Opt[string]{}
	}
	return SomeOpt(fromUnits(units[k : k+1]))
}

func refStringAt(units []uint16, i int32) Opt[string] {
	k := int(i)
	if k < 0 {
		k += len(units)
	}
	return refCharAt(units, k)
}

func refSlice(units []uint16, start, end int32) string {
	from := position(start, len(units), true)
	to := position(end, len(units), true)
	if from >= to {
		return ""
	}
	return fromUnits(units[from:to])
}

func refSubstring(units []uint16, start, end int32) string {
	from := position(start, len(units), false)
	to := position(end, len(units), false)
	if from > to {
		from, to = to, from
	}
	return fromUnits(units[from:to])
}

func checkPointOps(t *testing.T, fb *Fiber, s string, units []uint16, i int32) {
	t.Helper()
	k := int(i)
	if got, want := CharCodeAt(fb, i, s), refCharCodeAt(units, k); got != want {
		t.Fatalf("CharCodeAt(%d, %q) = %v, want %v", i, s, got, want)
	}
	if got, want := CharAt(fb, i, s), refCharAt(units, k); got != want {
		t.Fatalf("CharAt(%d, %q) = %v, want %v", i, s, got, want)
	}
	if got, want := StringAt(fb, i, s), refStringAt(units, i); got != want {
		t.Fatalf("StringAt(%d, %q) = %v, want %v", i, s, got, want)
	}
	if got, want := CodePointAt(fb, i, s), refCodePointAt(units, k); got != want {
		t.Fatalf("CodePointAt(%d, %q) = %v, want %v", i, s, got, want)
	}
}

func checkSpanOps(t *testing.T, fb *Fiber, s string, units []uint16, start, end int32) {
	t.Helper()
	if got, want := Slice(fb, start, end, s), refSlice(units, start, end); got != want {
		t.Fatalf("Slice(%d, %d, %q) = %q, want %q", start, end, s, got, want)
	}
	if got, want := Substring(fb, start, end, s), refSubstring(units, start, end); got != want {
		t.Fatalf("Substring(%d, %d, %q) = %q, want %q", start, end, s, got, want)
	}
}

func cursorCorpus() []string {
	mixed := "abcéß\uE000ｚ😀🌍\xED\xA0\x80x\xED\xB0\x80\U00010428!"
	grown := ConcatString(strings.Repeat("0123456789", 8), "😀é\xED\xA0\xBDz")
	out := make([]string, 0, len(unitStrings)+8)
	out = append(out, unitStrings...)
	out = append(out,
		strings.Repeat("abcdefghij", 12),
		strings.Repeat(mixed, 5),
		"😀🌍🚀🎉",
		"\xED\xB8\x80😀\xED\xA0\xBD",
		grown,
		// three distinct strings with identical byte length (12 bytes)
		"0123456789ab",
		"a\U0001F30Dé\uE000z!",
		"😀\xED\xA0\x80éabc",
	)
	return out
}

func TestStringCursorMatchesReferenceAcrossPatterns(t *testing.T) {
	corpus := cursorCorpus()

	for _, s := range corpus {
		units := utf16Units(s)
		n := int32(len(units))

		// 1. Forward reads before Length is known, then Length.
		fbFwd := rootFiber()
		for i := int32(-2); i <= n+2; i++ {
			checkPointOps(t, fbFwd, s, units, i)
		}
		if got := Length(fbFwd, s); got != n {
			t.Fatalf("Length(%q) after forward walk = %d, want %d", s, got, n)
		}

		// 2. Backward reads before Length is known, and after Length is known.
		for _, preLen := range []bool{false, true} {
			fbBack := rootFiber()
			if preLen {
				if got := Length(fbBack, s); got != n {
					t.Fatalf("Length(%q) = %d, want %d", s, got, n)
				}
			}
			for i := n + 2; i >= -2; i-- {
				checkPointOps(t, fbBack, s, units, i)
			}
		}

		// 3. Exhaustive Slice/Substring/TakeLeft/TakeRight on bounded strings,
		// and random jumps on longer strings.
		fbSpan := rootFiber()
		if len(units) <= 28 {
			for a := int32(-3); a <= n+3; a++ {
				if got, want := TakeLeft(fbSpan, a, s), refSlice(units, 0, max(0, a)); got != want {
					t.Fatalf("TakeLeft(%d, %q) = %q, want %q", a, s, got, want)
				}
				rightCount := min(max(0, int(a)), len(units))
				if got, want := TakeRight(fbSpan, a, s), fromUnits(units[len(units)-rightCount:]); got != want {
					t.Fatalf("TakeRight(%d, %q) = %q, want %q", a, s, got, want)
				}
				for b := int32(-3); b <= n+3; b++ {
					checkSpanOps(t, fbSpan, s, units, a, b)
				}
			}
		} else {
			rng := rand.New(rand.NewPCG(0x1047, uint64(len(s))))
			for step := 0; step < 400; step++ {
				i := int32(rng.IntN(int(n)+8)) - 4
				checkPointOps(t, fbSpan, s, units, i)
				a := int32(rng.IntN(int(n)+8)) - 4
				b := int32(rng.IntN(int(n)+8)) - 4
				checkSpanOps(t, fbSpan, s, units, a, b)
			}
		}
	}

	// 4. Alternating reads across 2 strings (cache co-residency) and 3 strings
	// of identical 12-byte length (slot eviction + replacement).
	sameLen := []string{"0123456789ab", "a\U0001F30Dé\uE000z!", "😀\xED\xA0\x80éabc"}
	sameUnits := [][]uint16{utf16Units(sameLen[0]), utf16Units(sameLen[1]), utf16Units(sameLen[2])}

	fbAlt2 := rootFiber()
	for k := int32(14); k >= -3; k-- {
		checkPointOps(t, fbAlt2, sameLen[0], sameUnits[0], k)
		checkPointOps(t, fbAlt2, sameLen[1], sameUnits[1], k)
		checkSpanOps(t, fbAlt2, sameLen[0], sameUnits[0], k-2, k+2)
		checkSpanOps(t, fbAlt2, sameLen[1], sameUnits[1], k-2, k+2)
	}

	fbAlt3 := rootFiber()
	for k := int32(-2); k <= 14; k++ {
		for idx := range sameLen {
			if got, want := Length(fbAlt3, sameLen[idx]), int32(len(sameUnits[idx])); got != want {
				t.Fatalf("Length(%q) = %d, want %d", sameLen[idx], got, want)
			}
			checkPointOps(t, fbAlt3, sameLen[idx], sameUnits[idx], k)
			checkSpanOps(t, fbAlt3, sameLen[idx], sameUnits[idx], k, k+3)
		}
	}

	// 5. Malformed raw UTF-8 bytes match decode / CharCodeAt / CharAt / Length.
	bad := "a\x80\x80\xFF😀b"
	badUnits := utf16Units(bad)
	for _, fb := range []*Fiber{nil, &Fiber{}, rootFiber()} {
		if got, want := Length(fb, bad), int32(len(badUnits)); got != want {
			t.Fatalf("Length(bad) = %d, want %d", got, want)
		}
		for i := int32(len(badUnits)); i >= 0; i-- {
			checkPointOps(t, fb, bad, badUnits, i)
		}
	}
}

func walkAllUnits(s string, callLengthFirst bool) (int32, int64) {
	fb := rootFiber()
	var sum int64
	if callLengthFirst {
		n := Length(fb, s)
		for i := int32(0); i < n; i++ {
			c := CharCodeAt(fb, i, s)
			sum += int64(c.Val)
		}
		return n, sum
	}
	var count int32
	for i := int32(0); ; i++ {
		c := CharCodeAt(fb, i, s)
		if !c.Ok {
			return count, sum
		}
		count++
		sum += int64(c.Val)
	}
}

func measureWalkPair(s1, s2 string, callLengthFirst bool) (d1, d2 time.Duration) {
	const rounds = 15
	d1, d2 = time.Hour, time.Hour
	for r := 0; r < rounds; r++ {
		t0 := preciseNow()
		_, _ = walkAllUnits(s1, callLengthFirst)
		e1 := preciseNow() - t0

		t1 := preciseNow()
		_, _ = walkAllUnits(s2, callLengthFirst)
		e2 := preciseNow() - t1

		if e1 < d1 {
			d1 = e1
		}
		if e2 < d2 {
			d2 = e2
		}
	}
	return d1, d2
}

func TestStringCursorLinearScaling(t *testing.T) {
	// A linear walk of a 4x longer string takes 4x as long, a quadratic one 16x;
	// the bound is their geometric mean. Walks of 64 and 256 KiB stay in L2 and
	// are short enough that the minimum of 15 rounds misses preemption on a busy
	// runner; `preciseNow` times them below the millisecond tick of Go's clock
	// on Windows, which made 1 vs 2 MiB walks measure 2.95x there.
	const scale, bound = 4, 8.0

	// 16-byte ASCII block -> 4096x = 64 KiB, 16384x = 256 KiB.
	const asciiBlock = "0123456789abcdef"
	asciiSmall := strings.Repeat(asciiBlock, 1<<12)
	asciiLarge := strings.Repeat(asciiBlock, scale<<12)

	// 32-byte mixed WTF-8 block with 1-byte ASCII, 2-byte BMP, 3-byte BMP,
	// 3-byte lone high & low surrogates, and 4-byte astral surrogate pairs ->
	// 2048x = 64 KiB, 8192x = 256 KiB.
	const mixedBlock = "abcéß\uE000ｚ\xED\xA0\x80x\xED\xB0\x80😀🌍0123"
	if len(mixedBlock) != 32 {
		t.Fatalf("mixedBlock len = %d, want 32", len(mixedBlock))
	}
	mixedSmall := strings.Repeat(mixedBlock, 1<<11)
	mixedLarge := strings.Repeat(mixedBlock, scale<<11)

	cases := []struct {
		name            string
		s1, s2          string
		callLengthFirst bool
	}{
		{"ascii/with-length", asciiSmall, asciiLarge, true},
		{"ascii/cursor-only", asciiSmall, asciiLarge, false},
		{"non-ascii/with-length", mixedSmall, mixedLarge, true},
		{"non-ascii/cursor-only", mixedSmall, mixedLarge, false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Warm up and check exact unit counts & sums.
			n1, sum1 := walkAllUnits(tc.s1, tc.callLengthFirst)
			n2, sum2 := walkAllUnits(tc.s2, tc.callLengthFirst)
			if n2 != scale*n1 || sum2 != scale*sum1 {
				t.Fatalf("unexpected counts/sums: small=(%d,%d) large=(%d,%d)", n1, sum1, n2, sum2)
			}

			runtime.GC()
			var d1, d2 time.Duration
			var ratio float64
			for attempt := 0; attempt < 3; attempt++ {
				d1, d2 = measureWalkPair(tc.s1, tc.s2, tc.callLengthFirst)
				ratio = float64(d2) / float64(max(d1, time.Nanosecond))
				if ratio < bound {
					break
				}
			}
			t.Logf("64 KiB: %v, 256 KiB: %v (%.2fx)", d1, d2, ratio)
			if d1 <= 0 {
				t.Fatalf("64 KiB walk measured %v: the clock is too coarse", d1)
			}
			if ratio >= bound {
				t.Fatalf("256 KiB walk (%v) took %.2fx of 64 KiB walk (%v); want < %.0fx", d2, ratio, d1, bound)
			}
		})
	}
}

func TestStringCursorConcurrentFibers(t *testing.T) {
	inputs := []string{
		strings.Repeat("ascii-0123456789-", 200),
		strings.Repeat("é😀\xED\xA0\x80ｚ\U0001F30D\xED\xB0\x80a", 150),
		strings.Repeat("привет🌍λ", 160),
		strings.Repeat("\xED\xA0\xBDx\U00010428ß", 160),
	}
	units := make([][]uint16, len(inputs))
	for i, s := range inputs {
		units[i] = utf16Units(s)
	}

	var wg sync.WaitGroup
	start := make(chan struct{})
	for worker := 0; worker < 8; worker++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			fb := rootFiber()
			derived := WithOwnerEvidence(fb, newOwner())
			sA, uA := inputs[w%len(inputs)], units[w%len(inputs)]
			sB, uB := inputs[(w+1)%len(inputs)], units[(w+1)%len(inputs)]
			<-start
			for round := 0; round < 6; round++ {
				if got := Length(fb, sA); got != int32(len(uA)) {
					t.Errorf("worker %d Length(sA) = %d, want %d", w, got, len(uA))
					return
				}
				// Forward on sA interleaved with backward on sB through a derived Fiber.
				limit := max(len(uA), len(uB))
				for i := 0; i < limit; i++ {
					if i < len(uA) {
						idx := int32(i)
						if got, want := CharCodeAt(fb, idx, sA), refCharCodeAt(uA, i); got != want {
							t.Errorf("worker %d fwd CharCodeAt(%d) = %v, want %v", w, i, got, want)
							return
						}
						if i+3 <= len(uA) {
							if got, want := Slice(derived, idx, idx+3, sA), refSlice(uA, idx, idx+3); got != want {
								t.Errorf("worker %d Slice(%d,%d) = %q, want %q", w, i, i+3, got, want)
								return
							}
						}
					}
					if i < len(uB) {
						back := len(uB) - 1 - i
						idx := int32(back)
						if got, want := CodePointAt(derived, idx, sB), refCodePointAt(uB, back); got != want {
							t.Errorf("worker %d back CodePointAt(%d) = %v, want %v", w, back, got, want)
							return
						}
						if got, want := StringAt(fb, int32(-1-i), sB), refStringAt(uB, int32(-1-i)); got != want {
							t.Errorf("worker %d StringAt(%d) = %v, want %v", w, -1-i, got, want)
							return
						}
					}
				}
			}
		}(worker)
	}
	close(start)
	wg.Wait()
}
