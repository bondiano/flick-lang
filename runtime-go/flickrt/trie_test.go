package flickrt

import (
	"slices"
	"strconv"
	"testing"
)

func TestTrieUTF16OrderAndPrefixQueries(t *testing.T) {
	sess := TrieBegin[int32](TrieEmptyTyped[int32]())
	defer sess.Abort()
	items := []struct {
		k string
		v int32
	}{
		{"ｚ", 1}, {"😀", 2}, {"é", 3}, {"z", 4}, {"", 5}, {"zz", 6}, {"Z", 7},
	}
	for _, it := range items {
		sess.Set(it.k, it.v)
	}
	tr := sess.Finish()

	wantKeys := []string{"", "Z", "z", "zz", "é", "😀", "ｚ"}
	gotKeys := TrieKeysSlice(tr)
	if !slices.Equal(gotKeys, wantKeys) {
		t.Fatalf("UTF-16 keys = %q, want %q", gotKeys, wantKeys)
	}
	if TrieSize(tr) != 7 {
		t.Fatalf("size = %d, want 7", TrieSize(tr))
	}
	if g := TrieGetTyped[int32]("", tr); !g.Ok || g.Val != 5 {
		t.Fatalf("get(\"\") = %+v, want 5", g)
	}
	tr2 := TrieInsertTyped[int32]("😀!", 8, tr)
	if got := TrieKeysWithPrefixSlice("😀", tr2); !slices.Equal(got, []string{"😀", "😀!"}) {
		t.Fatalf("prefix(😀) = %q, want [😀 😀!]", got)
	}
	if got := TrieGetTyped[int32]("😀!", tr); got.Ok {
		t.Fatalf("original trie mutated: %+v", got)
	}
	type pair struct {
		k string
		v int32
	}
	lp := TrieLongestPrefixOfTyped("zzz", tr, func(k string, v int32) pair { return pair{k, v} }, nil)
	if !lp.Ok || lp.Val != (pair{"zz", 6}) {
		t.Fatalf("longestPrefix(zzz) = %+v, want {zz 6}", lp)
	}
	lpEmpty := TrieLongestPrefixOfTyped("q", tr, func(k string, v int32) pair { return pair{k, v} }, nil)
	if !lpEmpty.Ok || lpEmpty.Val != (pair{"", 5}) {
		t.Fatalf("longestPrefix(q) = %+v, want { 5}", lpEmpty)
	}
}

func TestTrieTransientAllocsPersistenceAndAbort(t *testing.T) {
	const n = 20_000
	words := make([]string, n)
	for i := range n {
		words[i] = "w" + strconv.Itoa(i%997) + "-" + strconv.Itoa(i)
	}
	emptyT := TrieEmptyTyped[int32]()
	var built Value
	allocs := testing.AllocsPerRun(3, func() {
		sess := TrieBegin[int32](emptyT)
		defer sess.Abort()
		for i, w := range words {
			sess.Set(w, int32(i))
		}
		built = sess.Finish()
	})
	allocsPerInsert := allocs / float64(n)
	t.Logf("TrieSession 20,000 inserts: %.1f total allocs (%.4f allocs/insert)", allocs, allocsPerInsert)
	if allocsPerInsert >= 1.0 {
		t.Fatalf("expected < 1.0 alloc/insert, got %.4f", allocsPerInsert)
	}
	if TrieSize(built) != n {
		t.Fatalf("size = %d, want %d", TrieSize(built), n)
	}

	// Abort mid-session leaves `built` completely untouched.
	func() {
		sess := TrieBegin[int32](built)
		defer sess.Abort()
		for i := range 500 {
			sess.Remove(words[i])
		}
		sess.Set("extra-aborted", 999)
	}()
	if TrieSize(built) != n {
		t.Fatalf("built size mutated after abort: %d", TrieSize(built))
	}
	if g := TrieGetTyped[int32](words[0], built); !g.Ok || g.Val != 0 {
		t.Fatalf("built[0] mutated after abort: %+v", g)
	}
	if g := TrieGetTyped[int32]("extra-aborted", built); g.Ok {
		t.Fatalf("aborted key leaked into built: %+v", g)
	}

	// Remove half in a second session; built stays intact.
	half := TrieRemoveManySlice[int32](words[:n/2], built)
	if TrieSize(built) != n || TrieSize(half) != n/2 {
		t.Fatalf("sizes built=%d half=%d", TrieSize(built), TrieSize(half))
	}
	if g := TrieGetTyped[int32](words[0], half); g.Ok {
		t.Fatalf("words[0] should be removed from half")
	}
	if g := TrieGetTyped[int32](words[0], built); !g.Ok || g.Val != 0 {
		t.Fatalf("words[0] missing from built")
	}
}
