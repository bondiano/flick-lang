// Hand-written Go counterpart of tools/bench/hashring.fl.
// Algorithm differences: Go has no standard `HashRing` package, so the same
// persistent consistent-hashing ring is written over Go slices and
// `slices.SortStableFunc` (preserving persistent ring updates on `add` and
// `remove`).
package main

import (
	"cmp"
	"fmt"
	"math"
	"slices"
	"strconv"
)

type node struct {
	name string
	rack int32
}

type ringNode struct {
	name   string
	node   node
	weight float64
}

type ringPoint struct {
	hash   int32
	name   string
	node   node
	weight float64
}

type hashRing struct {
	key    func(node) string
	base   float64
	nodes  []ringNode
	points []ringPoint
}

func optimizeHash(n int32) int32 {
	return n&-0x40000001 | int32(uint32(n)>>1)&0x40000000
}

func hashString(s string) int32 {
	h := int32(5381)
	for i := len(s) - 1; i >= 0; i-- {
		h = h*33 ^ int32(s[i])
	}
	return optimizeHash(h)
}

func placed(name string, n node, weight float64, nodes []ringNode) []ringNode {
	for _, cur := range nodes {
		if cur.name == name {
			out := make([]ringNode, len(nodes))
			for i, item := range nodes {
				if item.name == name {
					out[i] = ringNode{name: name, node: n, weight: weight}
				} else {
					out[i] = item
				}
			}
			return out
		}
	}
	out := make([]ringNode, len(nodes)+1)
	copy(out, nodes)
	out[len(nodes)] = ringNode{name: name, node: n, weight: weight}
	return out
}

func pointsOf(base float64, rn ringNode) []ringPoint {
	count := int(int32(math.Round(rn.weight * base)))
	if count <= 0 {
		return nil
	}
	out := make([]ringPoint, count)
	for at := 0; at < count; at++ {
		h := hashString(rn.name + ":" + strconv.Itoa(at+1))
		out[at] = ringPoint{hash: h, name: rn.name, node: rn.node, weight: rn.weight}
	}
	return out
}

func beforePoint(a, b ringPoint) int {
	if a.hash != b.hash {
		return cmp.Compare(a.hash, b.hash)
	}
	return cmp.Compare(a.name, b.name)
}

func totalOf(nodes []ringNode) float64 {
	sorted := slices.Clone(nodes)
	slices.SortStableFunc(sorted, func(a, b ringNode) int {
		return cmp.Compare(a.name, b.name)
	})
	var sum float64
	for _, n := range sorted {
		sum += n.weight
	}
	return sum
}

func distance(points []ringPoint, h int32, at int) float64 {
	var pHash int32
	if at >= 0 && at < len(points) {
		pHash = points[at].hash
	}
	return math.Abs(float64(pHash) - float64(h))
}

func lowerBound(points []ringPoint, h int32) int {
	low, high := 0, len(points)-1
	for low <= high {
		mid := (low + high) / 2
		if points[mid].hash >= h {
			high = mid - 1
		} else {
			low = mid + 1
		}
	}
	return low
}

func containsStr(xs []string, target string) bool {
	return slices.Contains(xs, target)
}

func around(points []ringPoint, excluded []string, low int) int {
	length := len(points)
	limit := max(low, length-low)
	for step := 1; step <= limit; step++ {
		left := low - step
		right := low + step
		if left >= 0 && left < length && !containsStr(excluded, points[left].name) {
			return left
		}
		if right >= 0 && right < length && !containsStr(excluded, points[right].name) {
			return right
		}
	}
	if low == length {
		return low - 1
	}
	return low
}

func nearest(points []ringPoint, h int32, excluded []string, hasExcluded bool) int {
	length := len(points)
	low := lowerBound(points, h)
	first := low
	if low == length {
		first = low - 1
	}
	if !hasExcluded {
		if low-1 < 0 || distance(points, h, first) <= distance(points, h, low-1) {
			return first
		}
		return low - 1
	}
	if containsStr(excluded, points[first].name) {
		return around(points, excluded, low)
	}
	return first
}

func makeRing(baseWeight *int32, key func(node) string) hashRing {
	bw := int32(128)
	if baseWeight != nil {
		bw = *baseWeight
	}
	base := max(float64(bw), 1.0)
	return hashRing{key: key, base: base}
}

func addMany(weightOpt *float64, addNodes []node, self hashRing) hashRing {
	w := 1.0
	if weightOpt != nil {
		w = *weightOpt
	}
	weight := max(w, 0.1)
	var added []ringNode
	for _, n := range addNodes {
		added = placed(self.key(n), n, weight, added)
	}
	names := make([]string, len(added))
	for i, a := range added {
		names[i] = a.name
	}
	var kept []ringPoint
	for _, p := range self.points {
		if !containsStr(names, p.name) {
			kept = append(kept, p)
		}
	}
	var fresh []ringPoint
	for _, a := range added {
		fresh = append(fresh, pointsOf(self.base, a)...)
	}
	mergedNodes := self.nodes
	for _, a := range added {
		mergedNodes = placed(a.name, a.node, a.weight, mergedNodes)
	}
	allPoints := make([]ringPoint, 0, len(kept)+len(fresh))
	allPoints = append(allPoints, kept...)
	allPoints = append(allPoints, fresh...)
	slices.SortStableFunc(allPoints, beforePoint)
	return hashRing{key: self.key, base: self.base, nodes: mergedNodes, points: allPoints}
}

func addNode(weight float64, n node, self hashRing) hashRing {
	return addMany(&weight, []node{n}, self)
}

func removeNode(n node, self hashRing) hashRing {
	gone := self.key(n)
	var nextNodes []ringNode
	for _, item := range self.nodes {
		if item.name != gone {
			nextNodes = append(nextNodes, item)
		}
	}
	var nextPoints []ringPoint
	for _, p := range self.points {
		if p.name != gone {
			nextPoints = append(nextPoints, p)
		}
	}
	return hashRing{key: self.key, base: self.base, nodes: nextNodes, points: nextPoints}
}

func hasNode(n node, self hashRing) bool {
	wanted := self.key(n)
	for _, item := range self.nodes {
		if item.name == wanted {
			return true
		}
	}
	return false
}

func getRing(input string, self hashRing) (node, bool) {
	if len(self.points) == 0 {
		return node{}, false
	}
	at := nearest(self.points, hashString(input), nil, false)
	if at < 0 || at >= len(self.points) {
		return node{}, false
	}
	return self.points[at].node, true
}

type countEntry struct {
	name  string
	count int32
}

type spreadState struct {
	counts []countEntry
	full   []string
}

type planState struct {
	points []ringPoint
	total  float64
	nodes  int
	count  int32
}

type shardCand struct {
	shard int32
	at    int
	dist  float64
}

type shardPick struct {
	shard int32
	node  node
	ok    bool
}

func countOf(name string, counts []countEntry) int32 {
	for _, c := range counts {
		if c.name == name {
			return c.count
		}
	}
	return 0
}

func given(plan planState, sp spreadState, shard int32, at int) (spreadState, shardPick) {
	if at < 0 || at >= len(plan.points) {
		return sp, shardPick{shard: shard}
	}
	pt := plan.points[at]
	has := countOf(pt.name, sp.counts) + 1
	share := max(1.0, math.Floor(float64(plan.count)*(pt.weight/plan.total)))
	nextCounts := make([]countEntry, 0, len(sp.counts)+1)
	for _, c := range sp.counts {
		if c.name != pt.name {
			nextCounts = append(nextCounts, c)
		}
	}
	nextCounts = append(nextCounts, countEntry{name: pt.name, count: has})
	nextFull := sp.full
	if float64(has) >= share && !containsStr(sp.full, pt.name) {
		nextFull = make([]string, len(sp.full)+1)
		copy(nextFull, sp.full)
		nextFull[len(sp.full)] = pt.name
	}
	return spreadState{counts: nextCounts, full: nextFull}, shardPick{shard: shard, node: pt.node, ok: true}
}

func getShards(requested int32, self hashRing) ([]node, bool) {
	if len(self.points) == 0 {
		return nil, false
	}
	count := max(requested, 0)
	plan := planState{
		points: self.points,
		total:  totalOf(self.nodes),
		nodes:  len(self.nodes),
		count:  count,
	}
	closest := make([]shardCand, count)
	for s := int32(0); s < count; s++ {
		spot := hashString("shard-" + strconv.Itoa(int(s)))
		at := nearest(self.points, spot, nil, false)
		closest[s] = shardCand{shard: s, at: at, dist: distance(self.points, spot, at)}
	}
	slices.SortStableFunc(closest, func(a, b shardCand) int {
		return cmp.Compare(a.dist, b.dist)
	})

	sp := spreadState{}
	near := make([]shardPick, len(closest))
	for i, c := range closest {
		if containsStr(sp.full, plan.points[c.at].name) {
			near[i] = shardPick{shard: c.shard}
		} else {
			sp, near[i] = given(plan, sp, c.shard, c.at)
		}
	}

	var left []int32
	for _, p := range near {
		if !p.ok {
			left = append(left, p.shard)
		}
	}
	slices.Sort(left)

	far := make([]shardPick, len(left))
	for i, s := range left {
		hasExcl := len(sp.full) != plan.nodes
		at := nearest(plan.points, hashString("shard-"+strconv.Itoa(int(s))), sp.full, hasExcl)
		sp, far[i] = given(plan, sp, s, at)
	}

	var combined []shardPick
	for _, p := range near {
		if p.ok {
			combined = append(combined, p)
		}
	}
	for _, p := range far {
		if p.ok {
			combined = append(combined, p)
		}
	}
	slices.SortStableFunc(combined, func(a, b shardPick) int {
		return cmp.Compare(a.shard, b.shard)
	})
	out := make([]node, len(combined))
	for i, p := range combined {
		out[i] = p.node
	}
	return out, true
}

func main() {
	names := make([]node, 40)
	for i := int32(0); i < 40; i++ {
		names[i] = node{
			name: "node-" + strconv.Itoa(int(i*7919%1009)),
			rack: i % 4,
		}
	}
	r := makeRing(nil, func(n node) string { return n.name })
	for _, n := range names {
		r = addNode(float64(n.rack+1)/2.0, n, r)
	}

	var landed int32
	for i := int32(0); i < 100000; i++ {
		key := strconv.Itoa(int(i*104729%99991)) + "/" + strconv.Itoa(int(i))
		if got, ok := getRing(key, r); ok {
			landed += got.rack
		}
	}

	var spread int32
	if nodes, ok := getShards(2000, r); ok {
		for _, n := range nodes {
			spread += n.rack
		}
	}

	smaller := r
	for _, n := range names[:20] {
		smaller = removeNode(n, smaller)
	}
	fmt.Printf("(%d, %d, %t)\n", landed, spread, hasNode(node{name: "node-0", rack: 0}, smaller))
}
