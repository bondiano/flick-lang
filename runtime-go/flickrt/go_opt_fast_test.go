package flickrt

import (
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"testing"
)

func TestQueueIntModeAndPromotion(t *testing.T) {
	t.Run("unbounded_range_and_take_int", func(t *testing.T) {
		fb := rootFiber()
		q := newQueue(unboundedCapacity, queueSuspend)
		left := q.offerAllRange(fb, 10, 15)
		if len(left) != 0 {
			t.Fatalf("expected empty left, got %v", left)
		}
		if !q.intMode || q.size() != 5 {
			t.Fatalf("expected intMode with size 5, got intMode=%v size=%d", q.intMode, q.size())
		}
		q.end()
		got, ok := q.takeAllChunkInt(fb)
		if !ok || !slices.Equal(got, []int32{10, 11, 12, 13, 14}) {
			t.Fatalf("unexpected chunk: ok=%v got=%v", ok, got)
		}
		if _, ok := q.takeAllChunkInt(fb); ok {
			t.Fatalf("expected closed queue")
		}
	})

	t.Run("bounded_backpressure_and_end", func(t *testing.T) {
		fb := rootFiber()
		q := newQueue(8, queueSuspend)
		done := make(chan []int32, 1)
		go func() {
			done <- q.offerAllRange(rootFiber(), 0, 100)
			q.end()
		}()
		var all []int32
		for {
			chunk, ok := q.takeAllChunkInt(fb)
			if !ok {
				break
			}
			all = append(all, chunk...)
		}
		if left := <-done; len(left) != 0 {
			t.Fatalf("expected empty left, got %v", left)
		}
		if len(all) != 100 {
			t.Fatalf("expected 100 items, got %d", len(all))
		}
		for i, v := range all {
			if v != int32(i) {
				t.Fatalf("at %d: got %d", i, v)
			}
		}
	})

	t.Run("dropping_and_sliding", func(t *testing.T) {
		fb := rootFiber()
		qd := newQueue(3, queueDropping)
		left := qd.offerAllRange(fb, 1, 7)
		if !slices.Equal(left, []int32{4, 5, 6}) {
			t.Fatalf("dropping left=%v", left)
		}
		chunk, ok := qd.takeAllChunkInt(fb)
		if !ok || !slices.Equal(chunk, []int32{1, 2, 3}) {
			t.Fatalf("dropping chunk=%v ok=%v", chunk, ok)
		}

		qs := newQueue(3, queueSliding)
		if left := qs.offerAllRange(fb, 1, 7); len(left) != 0 {
			t.Fatalf("sliding left=%v", left)
		}
		chunk, ok = qs.takeAllChunkInt(fb)
		if !ok || !slices.Equal(chunk, []int32{4, 5, 6}) {
			t.Fatalf("sliding chunk=%v ok=%v", chunk, ok)
		}
	})

	t.Run("promote_on_dynamic_offer_take_peek_clear", func(t *testing.T) {
		fb := rootFiber()
		q := newQueue(unboundedCapacity, queueSuspend)
		q.offerAllRange(fb, 1, 4)
		if got := q.peek(fb); got != int32(1) {
			t.Fatalf("peek=%v", got)
		}
		if q.intMode {
			t.Fatalf("expected promotion after peek")
		}
		if !q.offer(fb, int32(99)) {
			t.Fatalf("offer failed")
		}
		if got := q.take(fb); got != int32(1) {
			t.Fatalf("take=%v", got)
		}
		chunk, ok := q.takeAllChunkInt(fb)
		if !ok || !slices.Equal(chunk, []int32{2, 3, 99}) {
			t.Fatalf("promoted takeAllChunkInt=%v ok=%v", chunk, ok)
		}

		q2 := newQueue(unboundedCapacity, queueSuspend)
		q2.offerAllRange(fb, 5, 8)
		cleared := q2.clear()
		if len(cleared) != 3 || cleared[0] != int32(5) || cleared[2] != int32(7) {
			t.Fatalf("cleared=%v", cleared)
		}
	})

	t.Run("shutdown_returns_unoffered_int_tail", func(t *testing.T) {
		q := newQueue(2, queueSuspend)
		started := make(chan struct{})
		done := make(chan []int32, 1)
		go func() {
			close(started)
			done <- q.offerAllRange(rootFiber(), 10, 15)
		}()
		<-started
		for q.size() < 2 {
			// Wait until buffer fills and producer queues offer.
		}
		q.mu.Lock()
		for len(q.offers) == 0 {
			q.mu.Unlock()
			q.mu.Lock()
		}
		q.mu.Unlock()
		q.shutdown()
		left := <-done
		if !slices.Equal(left, []int32{12, 13, 14}) {
			t.Fatalf("shutdown left=%v", left)
		}
	})

	t.Run("promote_blocked_int_offer", func(t *testing.T) {
		fb := rootFiber()
		q := newQueue(2, queueSuspend)
		done := make(chan []int32, 1)
		go func() {
			done <- q.offerAllRange(rootFiber(), 0, 5)
		}()
		q.mu.Lock()
		for len(q.offers) == 0 {
			q.mu.Unlock()
			q.mu.Lock()
		}
		q.mu.Unlock()
		// Dynamic take promotes both buffered intMsgs and the waiting int offer.
		var got []int32
		for range 5 {
			got = append(got, q.take(fb).(int32))
		}
		if left := <-done; len(left) != 0 {
			t.Fatalf("expected empty left, got %v", left)
		}
		if !slices.Equal(got, []int32{0, 1, 2, 3, 4}) {
			t.Fatalf("got=%v", got)
		}
	})

	t.Run("taker_first_preserves_int_mode", func(t *testing.T) {
		q := newQueue(4096, queueSuspend)
		gotCh := make(chan []int32, 1)
		go func() {
			fb := rootFiber()
			var all []int32
			for {
				chunk, ok := q.takeAllChunkInt(fb)
				if !ok {
					break
				}
				all = append(all, chunk...)
			}
			gotCh <- all
		}()
		// Wait until the consumer is parked on the empty queue.
		q.mu.Lock()
		for len(q.takers) == 0 {
			q.mu.Unlock()
			q.mu.Lock()
		}
		if !q.intMode {
			q.mu.Unlock()
			t.Fatalf("expected consumer-first takeAllChunkInt to enable intMode")
		}
		q.mu.Unlock()
		fb := rootFiber()
		q.offerAllRange(fb, 1, 100)
		q.end()
		got := <-gotCh
		if len(got) != 99 || got[0] != 1 || got[98] != 99 {
			t.Fatalf("unexpected items: len=%d", len(got))
		}
		q.mu.Lock()
		intMode := q.intMode
		q.mu.Unlock()
		if !intMode {
			t.Fatalf("expected queue to remain in intMode throughout")
		}
	})
}

func TestConcatStringInt(t *testing.T) {
	prefixes := []string{
		"",
		"k",
		"item ",
		strings.Repeat("a", 32),
		strings.Repeat("b", 33),
		strings.Repeat("c", 96),
		"hi" + surrogateString(0xD83D),
	}
	nums := []int32{0, 1, -1, 42, -999, math.MaxInt32, math.MinInt32}
	for _, p := range prefixes {
		for _, n := range nums {
			got := ConcatStringInt(p, n)
			want := ConcatString(p, strconv.Itoa(int(n)))
			if got != want {
				t.Fatalf("ConcatStringInt(%q, %d) = %q, want %q", p, n, got, want)
			}
		}
	}
}

func TestStringCursorShortASCIIAndUnicode(t *testing.T) {
	fb := rootFiber()
	cases := []struct {
		s       string
		wantLen int32
		wantAt1 Opt[int32]
		wantSlc string
	}{
		{"", 0, Opt[int32]{}, ""},
		{"12.5 MB", 7, Opt[int32]{Val: '2', Ok: true}, "2.5"},
		{strings.Repeat("x", 32), 32, Opt[int32]{Val: 'x', Ok: true}, "xxx"},
		{strings.Repeat("y", 48), 48, Opt[int32]{Val: 'y', Ok: true}, "yyy"},
		{strings.Repeat("z", 96), 96, Opt[int32]{Val: 'z', Ok: true}, "zzz"},
		{"aé😀b", 5, Opt[int32]{Val: 0xE9, Ok: true}, "é😀"},
		{"a" + surrogateString(0xD800) + "b", 3, Opt[int32]{Val: 0xD800, Ok: true}, surrogateString(0xD800) + "b"},
	}
	for _, tc := range cases {
		if got := Length(fb, tc.s); got != tc.wantLen {
			t.Fatalf("Length(%q) = %d, want %d", tc.s, got, tc.wantLen)
		}
		if got := CharCodeAt(fb, 1, tc.s); got != tc.wantAt1 {
			t.Fatalf("CharCodeAt(1, %q) = %+v, want %+v", tc.s, got, tc.wantAt1)
		}
		if got := Slice(fb, 1, 4, tc.s); got != tc.wantSlc {
			t.Fatalf("Slice(1, 4, %q) = %q, want %q", tc.s, got, tc.wantSlc)
		}
	}
}

func TestOrdOptInt(t *testing.T) {
	none := Opt[int32]{}
	sMin := Opt[int32]{Val: math.MinInt32, Ok: true}
	sZero := Opt[int32]{Val: 0, Ok: true}
	sMax := Opt[int32]{Val: math.MaxInt32, Ok: true}
	pairs := []struct {
		a, b Opt[int32]
		want int8
	}{
		{none, none, 0},
		{none, sMin, -1},
		{sMin, none, 1},
		{sMin, sZero, -1},
		{sZero, sZero, 0},
		{sMax, sZero, 1},
	}
	for _, p := range pairs {
		if got := OrdOptInt(p.a, p.b); got != p.want {
			t.Fatalf("OrdOptInt(%+v, %+v) = %d, want %d", p.a, p.b, got, p.want)
		}
	}
}

func TestFlnCodecRecordFastPath(t *testing.T) {
	fb := rootFiber()
	schema := SchemaRecord("a", SchemaInt, "b", SchemaString)
	flnInt := func(n int64) Value { return Construct(flnIntTag, big.NewInt(n), None) }
	flnStr := func(s string) Value { return Construct(flnStringTag, s) }
	flnRec := func(pairs ...[]Value) Value {
		xs := make([]Value, len(pairs))
		for i, p := range pairs {
			xs[i] = p
		}
		return Construct(flnRecordTag, xs)
	}

	// In-order, out-of-order, and duplicate (last-wins) keys.
	for _, rec := range []Value{
		flnRec([]Value{"a", flnInt(1)}, []Value{"b", flnStr("ok")}),
		flnRec([]Value{"b", flnStr("ok")}, []Value{"a", flnInt(1)}),
		flnRec([]Value{"a", flnInt(9)}, []Value{"b", flnStr("ok")}, []Value{"a", flnInt(1)}),
	} {
		out, issues := decodeFlnSchema(fb, sch(schema), rec)
		if issues != nil {
			t.Fatalf("unexpected issues: %+v", issues)
		}
		r := record(out)
		if r.Get("a") != int32(1) || r.Get("b") != "ok" {
			t.Fatalf("decoded=%v", out)
		}
	}

	// Missing key takes precedence over unknown key.
	_, issues := decodeFlnSchema(fb, sch(schema), flnRec([]Value{"z", flnInt(1)}, []Value{"a", flnInt(1)}))
	if len(issues) == 0 || issues[0].message != "a missing key" {
		t.Fatalf("expected missing key first, got %+v", issues)
	}

	// Unknown empty-string key must still be rejected.
	_, issues = decodeFlnSchema(fb, sch(schema), flnRec(
		[]Value{"a", flnInt(1)},
		[]Value{"b", flnStr("ok")},
		[]Value{"", flnInt(2)},
	))
	if len(issues) == 0 || issues[0].message != "an unknown key" {
		t.Fatalf("expected unknown empty key error, got %+v", issues)
	}
}

func TestSchemaFlnEncodeText(t *testing.T) {
	fb := rootFiber()
	itemSchema := SchemaRecord(
		"active", SchemaBool,
		"id", SchemaInt,
		"name", SchemaString,
		"note", SchemaOption(SchemaString),
		"price", SchemaNumber,
		"tags", SchemaList(SchemaString),
	)
	rec := Rec(
		"active", true,
		"id", int32(7),
		"name", "a\"b\\c\n\x001\x00x\x07\x7f",
		"note", Some("hi"),
		"price", float64(10),
		"tags", []Value{"t0", "r1"},
	)
	res := SchemaFlnEncodeText(fb, itemSchema, rec)
	if !isOk(res) {
		t.Fatalf("expected Ok, got %v", res)
	}
	got := value(res).(string)
	want := `{ active = true; id = 7; name = "a\"b\\c\n\u{0}1\0x\u{7}\u{7f}"; note = Some "hi"; price = 10.0; tags = ["t0", "r1"] }`
	if got != want {
		t.Fatalf("got:\n%s\nwant:\n%s", got, want)
	}

	// Negative constructor arg needs parens; positive and -0.0 do not.
	optInt := SchemaOption(SchemaInt)
	if s := value(SchemaFlnEncodeText(fb, optInt, Some(int32(-3)))).(string); s != "Some (-3)" {
		t.Fatalf("Some (-3) got %q", s)
	}
	if s := value(SchemaFlnEncodeText(fb, optInt, Some(int32(3)))).(string); s != "Some 3" {
		t.Fatalf("Some 3 got %q", s)
	}
	optOpt := SchemaOption(SchemaOption(SchemaInt))
	if s := value(SchemaFlnEncodeText(fb, optOpt, Some(Some(int32(1))))).(string); s != "Some (Some 1)" {
		t.Fatalf("Some (Some 1) got %q", s)
	}
	if s := value(SchemaFlnEncodeText(fb, optOpt, Some(None))).(string); s != "Some None" {
		t.Fatalf("Some None got %q", s)
	}

	// Non-finite float returns Err.
	if isOk(SchemaFlnEncodeText(fb, SchemaNumber, math.NaN())) {
		t.Fatalf("expected Err for NaN")
	}
	if isOk(SchemaFlnEncodeText(fb, SchemaUnknown, Construct(flnFloatTag, math.Inf(1), None))) {
		t.Fatalf("expected Err for unknown non-finite float")
	}
}

func TestParseDurationParts(t *testing.T) {
	valid := []struct {
		in   string
		num  string
		unit string
	}{
		{"0 nanos", "0", "nanos"},
		{"1 nano", "1", "nano"},
		{"-12.5 seconds", "-12.5", "seconds"},
		{"42   millis", "42", "millis"},
		{"3.25\t hours", "3.25", "hours"},
		{"7 weeks", "7", "weeks"},
		{"1 day", "1", "day"},
		{"100 micros", "100", "micros"},
		{"5 minutes", "5", "minutes"},
	}
	for _, tc := range valid {
		num, unit, ok := parseDurationParts(tc.in)
		if !ok || num != tc.num || unit != tc.unit {
			t.Fatalf("parseDurationParts(%q) = (%q, %q, %v), want (%q, %q, true)", tc.in, num, unit, ok, tc.num, tc.unit)
		}
	}
	invalid := []string{
		"", "5s", "5 seconds ", " 5 seconds", ".5 seconds", "5. seconds",
		"--5 seconds", "+5 seconds", "5 years", "seconds", "5seconds",
	}
	for _, in := range invalid {
		if _, _, ok := parseDurationParts(in); ok {
			t.Fatalf("parseDurationParts(%q) unexpectedly succeeded", in)
		}
	}
	// Tab without ASCII space still rejected by parseDuration (matching previous check).
	if _, ok := parseDuration("5\tseconds"); ok {
		t.Fatalf("parseDuration(tab only) unexpectedly succeeded")
	}
	if d, ok := parseDuration("Infinity"); !ok || !d.infinite() {
		t.Fatalf("parseDuration(Infinity) = (%v, %v)", d, ok)
	}
	if !isOk(DurationFromInput("150 millis")) || isOk(DurationFromInput("-5 millis")) {
		t.Fatalf("DurationFromInput sign check failed")
	}
}
