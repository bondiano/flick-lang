package flickrt

import (
	"strconv"
	"testing"
)

func TestHashRingSessionEquivalenceAndAbort(t *testing.T) {
	type node struct {
		name string
		rack int32
	}
	keyFn := func(_ *Fiber, n node) string { return n.name }
	emptyRing := HashRingMakeTyped(Opt[int32]{}, keyFn, nil, nil)

	nodes := make([]node, 40)
	for i := int32(0); i < 40; i++ {
		nodes[i] = node{name: "node-" + strconv.Itoa(int(i*7919%1009)), rack: i % 4}
	}

	// Persistent build.
	persist := emptyRing
	for _, n := range nodes {
		w := Opt[float64]{Val: float64(n.rack+1) / 2.0, Ok: true}
		persist = HashRingAddTyped(nil, w, n, persist)
	}

	// Single transient session build.
	sess := HashRingBegin[node](emptyRing)
	defer sess.Abort()
	for _, n := range nodes {
		w := Opt[float64]{Val: float64(n.rack+1) / 2.0, Ok: true}
		sess.Add(nil, w, n)
	}
	trans := sess.Finish()

	// Verify 1000 lookups and 200 shards match identically.
	for i := int32(0); i < 1000; i++ {
		k := strconv.Itoa(int(i*104729%99991)) + "/" + strconv.Itoa(int(i))
		gp := HashRingGetTyped[node](k, persist, nil)
		gt := HashRingGetTyped[node](k, trans, nil)
		if gp != gt {
			t.Fatalf("get(%q): persist=%+v, transient=%+v", k, gp, gt)
		}
	}
	sp := HashRingGetShardsTyped[node](200, persist, nil)
	st := HashRingGetShardsTyped[node](200, trans, nil)
	if !sp.Ok || !st.Ok || len(sp.Val) != len(st.Val) {
		t.Fatalf("getShards mismatch: persist=%v, transient=%v", sp.Ok, st.Ok)
	}
	for i := range sp.Val {
		if sp.Val[i] != st.Val[i] {
			t.Fatalf("shard[%d]: persist=%+v, transient=%+v", i, sp.Val[i], st.Val[i])
		}
	}

	// Abort mid-removal preserves `trans` untouched.
	func() {
		remSess := HashRingBegin[node](trans)
		defer remSess.Abort()
		for _, n := range nodes[:20] {
			remSess.Remove(nil, n)
		}
	}()
	if !HashRingHasTyped(nil, nodes[0], trans) {
		t.Fatalf("aborted removal mutated starting ring")
	}

	// Real transient removal matches persistent removal and preserves `trans`.
	persistSmall := persist
	for _, n := range nodes[:20] {
		persistSmall = HashRingRemoveTyped(nil, n, persistSmall)
	}
	remSess := HashRingBegin[node](trans)
	defer remSess.Abort()
	for _, n := range nodes[:20] {
		remSess.Remove(nil, n)
	}
	transSmall := remSess.Finish()
	if !HashRingHasTyped(nil, nodes[0], trans) {
		t.Fatalf("removal mutated starting ring")
	}
	if HashRingHasTyped(nil, nodes[0], transSmall) {
		t.Fatalf("removed node still present")
	}
	for i := int32(0); i < 500; i++ {
		k := strconv.Itoa(int(i*104729%99991)) + "/" + strconv.Itoa(int(i))
		gp := HashRingGetTyped[node](k, persistSmall, nil)
		gt := HashRingGetTyped[node](k, transSmall, nil)
		if gp != gt {
			t.Fatalf("after remove get(%q): persist=%+v, transient=%+v", k, gp, gt)
		}
	}
}
