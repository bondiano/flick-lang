package flickrt

import (
	"sync"
	"testing"
)

func TestAtomicSlotScalarOps(t *testing.T) {
	rec := map[string]Value{
		"b":   NewAtomicSlot(false),
		"i32": NewAtomicSlot(int32(10)),
		"i8":  NewAtomicSlot(int8(126)),
		"i16": NewAtomicSlot(int16(32766)),
		"i64": NewAtomicSlot(int64(100)),
		"u8":  NewAtomicSlot(uint8(254)),
		"u16": NewAtomicSlot(uint16(65534)),
		"u32": NewAtomicSlot(uint32(0xfffffffe)),
		"u64": NewAtomicSlot(uint64(0xfffffffffffffffe)),
	}

	if got := AtomicFieldLoad(int32(0), "b", rec); got != false {
		t.Fatalf("expected false, got %v", got)
	}
	if prev := AtomicFieldSwap(int32(0), "b", true, rec); prev != false {
		t.Fatalf("expected swap prev false, got %v", prev)
	}
	cas := AtomicFieldCompareExchange(int32(0), nil, "b", true, false, rec).([]Value)
	if cas[0] != true || cas[1] != true {
		t.Fatalf("expected (true, true), got %v", cas)
	}
	casFail := AtomicFieldCompareExchange(int32(0), nil, "b", true, true, rec).([]Value)
	if casFail[0] != false || casFail[1] != false {
		t.Fatalf("expected (false, false), got %v", casFail)
	}

	// Int8 wrapping: 126 + 3 = -127, then - 3 = 126
	if prev := AtomicFieldFetchAdd(int32(2), nil, "i8", int8(3), rec); prev != int8(126) {
		t.Fatalf("expected i8 prev 126, got %v", prev)
	}
	if cur := AtomicFieldLoad(int32(2), "i8", rec); cur != int8(-127) {
		t.Fatalf("expected i8 wrapped -127, got %v", cur)
	}
	if prev := AtomicFieldFetchSub(int32(2), nil, "i8", int8(3), rec); prev != int8(-127) {
		t.Fatalf("expected i8 sub prev -127, got %v", prev)
	}
	if cur := AtomicFieldLoad(int32(2), "i8", rec); cur != int8(126) {
		t.Fatalf("expected i8 restored 126, got %v", cur)
	}

	// UInt8 wrapping: 254 + 5 = 3
	if prev := AtomicFieldFetchAdd(int32(5), nil, "u8", uint8(5), rec); prev != uint8(254) {
		t.Fatalf("expected u8 prev 254, got %v", prev)
	}
	if cur := AtomicFieldLoad(int32(5), "u8", rec); cur != uint8(3) {
		t.Fatalf("expected u8 wrapped 3, got %v", cur)
	}

	// Int16, Int64, UInt16, UInt32, UInt64 wrapping
	AtomicFieldFetchAdd(int32(3), nil, "i16", int16(4), rec)
	if cur := AtomicFieldLoad(int32(3), "i16", rec); cur != int16(-32766) {
		t.Fatalf("expected i16 wrapped -32766, got %v", cur)
	}
	AtomicFieldFetchAdd(int32(4), nil, "i64", int64(25), rec)
	if cur := AtomicFieldLoad(int32(4), "i64", rec); cur != int64(125) {
		t.Fatalf("expected i64 125, got %v", cur)
	}
	AtomicFieldFetchAdd(int32(6), nil, "u16", uint16(4), rec)
	if cur := AtomicFieldLoad(int32(6), "u16", rec); cur != uint16(2) {
		t.Fatalf("expected u16 wrapped 2, got %v", cur)
	}
	AtomicFieldFetchAdd(int32(7), nil, "u32", uint32(4), rec)
	if cur := AtomicFieldLoad(int32(7), "u32", rec); cur != uint32(2) {
		t.Fatalf("expected u32 wrapped 2, got %v", cur)
	}
	AtomicFieldFetchAdd(int32(8), nil, "u64", uint64(4), rec)
	if cur := AtomicFieldLoad(int32(8), "u64", rec); cur != uint64(2) {
		t.Fatalf("expected u64 wrapped 2, got %v", cur)
	}
}

func TestAtomicSlotConcurrentFetchAddRaceFree(t *testing.T) {
	const workers = 4
	const perWorker = 500
	const total = workers * perWorker

	rec := map[string]Value{
		"hits": NewAtomicSlot(int32(0)),
	}

	seen := make([][]int32, workers)
	var wg sync.WaitGroup
	for w := 0; w < workers; w++ {
		seen[w] = make([]int32, perWorker)
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < perWorker; i++ {
				prev := AtomicFieldFetchAdd(int32(1), nil, "hits", int32(1), rec).(int32)
				seen[id][i] = prev
			}
		}(w)
	}
	wg.Wait()

	if final := AtomicFieldLoad(int32(1), "hits", rec).(int32); final != total {
		t.Fatalf("expected final %d, got %d", total, final)
	}

	counts := make([]int, total)
	for _, slice := range seen {
		for _, v := range slice {
			if v < 0 || v >= total {
				t.Fatalf("out-of-range previous value: %d", v)
			}
			counts[v]++
		}
	}
	for i, c := range counts {
		if c != 1 {
			t.Fatalf("expected previous value %d exactly once, got %d", i, c)
		}
	}
}
