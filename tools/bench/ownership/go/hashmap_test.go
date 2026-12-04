// From runtime-go: go test ../tools/bench/ownership/go/hashmap_test.go -bench BenchmarkOwnership -benchmem -cpu=1
package ownership_test

import (
	"strconv"
	"testing"

	rt "flick.app/flickrt"
)

const inserts = 10000

var stringWitness = rt.EqHashDirect(
	func(_ *rt.Fiber, a, b rt.Value) bool { return a.(string) == b.(string) },
	func(_ *rt.Fiber, a rt.Value) int32 { return rt.HashString(a.(string)) },
)

func entries(n int) []rt.Value {
	input := make([]rt.Value, n)
	for i := range input {
		input[i] = []rt.Value{"key-" + strconv.Itoa(i), int32(i)}
	}
	return input
}

func persistentFrom(root rt.Value, input []rt.Value) rt.Value {
	for _, entry := range input {
		pair := entry.([]rt.Value)
		root = rt.HashMapInsert(nil, pair[0], pair[1], root)
	}
	return root
}

func persistent(input []rt.Value) rt.Value {
	return persistentFrom(rt.HashMapWith(stringWitness), input)
}

func owned(input []rt.Value) rt.Value {
	// This existing builder only mutates nodes allocated by this invocation.
	return rt.HashMapFromList(nil, stringWitness, input)
}

func build(input []rt.Value, prefix func([]rt.Value) rt.Value, keepSnapshot bool) (root, snapshot rt.Value) {
	if !keepSnapshot {
		return prefix(input), nil
	}
	mid := len(input) / 2
	snapshot = prefix(input[:mid])
	// A retained root forces later updates onto the persistent path.
	return persistentFrom(snapshot, input[mid:]), snapshot
}

func checkMap(t testing.TB, root rt.Value, n int) {
	t.Helper()
	if size := rt.HashMapSize(root); int(size) != n {
		t.Fatalf("got %d entries, want %d", size, n)
	}
	for i := 0; i < n; i++ {
		key := "key-" + strconv.Itoa(i)
		got := rt.HashMapGet(nil, key, root).(*rt.Data)
		if got.Tag != "Some" || got.Fields()[0] != int32(i) {
			t.Fatalf("key %q: got %v, want %d", key, got, i)
		}
	}
}

func TestOwnershipRetainedVersion(t *testing.T) {
	input := []rt.Value{
		[]rt.Value{"key-0", int32(0)}, []rt.Value{"key-1", int32(1)},
		[]rt.Value{"key-0", int32(9)}, []rt.Value{"key-2", int32(2)},
	}
	for _, prefix := range []func([]rt.Value) rt.Value{persistent, owned} {
		root, snapshot := build(input, prefix, true)
		checkMap(t, snapshot, 2)
		if rt.HashMapSize(root) != 3 || rt.HashMapHas(nil, "key-2", snapshot).(bool) {
			t.Fatal("expected only the final root to contain key-2")
		}
		value := rt.HashMapGet(nil, "key-0", root).(*rt.Data)
		if value.Tag != "Some" || value.Fields()[0] != int32(9) {
			t.Fatal("expected replacement in final root")
		}
	}
}

func BenchmarkOwnership(b *testing.B) {
	input := entries(inserts)
	for _, mode := range []struct {
		name         string
		prefix       func([]rt.Value) rt.Value
		keepSnapshot bool
	}{
		{"persistent", persistent, false}, {"owned", owned, false},
		{"shared-persistent", persistent, true}, {"shared-owned", owned, true},
	} {
		b.Run(mode.name, func(b *testing.B) {
			var root, snapshot rt.Value
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				root, snapshot = build(input, mode.prefix, mode.keepSnapshot)
			}
			b.StopTimer()
			checkMap(b, root, inserts)
			if mode.keepSnapshot {
				checkMap(b, snapshot, inserts/2)
			}
		})
	}
}
