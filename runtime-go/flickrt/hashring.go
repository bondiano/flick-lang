package flickrt

import (
	"cmp"
	"math"
	"slices"
	"strconv"
)

// Persistent consistent-hashing ring (`HashRing a`) with typed Go slices and
// editToken-scoped transient sessions. Point ordering and shard allocation
// match `packages/std/src/HashRing.fl` identically.

type ringNode[V any] struct {
	name   string
	node   V
	weight float64
}

type ringPoint[V any] struct {
	hash   int32
	name   string
	node   V
	weight float64
}

type typedHashRing[V any] struct {
	keyFn  func(*Fiber, V) string
	boxV   func(V) Value
	unboxV func(Value) V
	base   float64
	nodes  []ringNode[V]
	points []ringPoint[V]
	hashes []int32
}

type hashRingAny interface {
	ringAdd(fb *Fiber, weight Opt[float64], node Value) Value
	ringAddMany(fb *Fiber, weight Opt[float64], nodes []Value) Value
	ringRemove(fb *Fiber, node Value) Value
	ringHas(fb *Fiber, node Value) bool
	ringGet(input string) (Value, bool)
	ringGetShards(requested int32) ([]Value, bool)
	ringToDynamic() *typedHashRing[Value]
}

func ringFmax(a, b float64) float64 {
	if a >= b {
		return a
	}
	return b
}

func ringOptIntField(opts Value, label string) Opt[int32] {
	v := Field(opts, label)
	if IsSome(v) {
		return Opt[int32]{Val: AsInt(UnwrapSome(v)), Ok: true}
	}
	return Opt[int32]{}
}

func ringOptFloatField(opts Value, label string) Opt[float64] {
	v := Field(opts, label)
	if IsSome(v) {
		return Opt[float64]{Val: AsFloat(UnwrapSome(v)), Ok: true}
	}
	return Opt[float64]{}
}

// HashRingBaseWeight extracts the optional `baseWeight` Int field from an options record.
func HashRingBaseWeight(opts Value) Opt[int32] {
	return ringOptIntField(opts, "baseWeight")
}

// HashRingWeightOpt extracts the optional `weight` Float field from an options record.
func HashRingWeightOpt(opts Value) Opt[float64] {
	return ringOptFloatField(opts, "weight")
}

func ringPlaced[V any](nodes []ringNode[V], name string, node V, weight float64) ([]ringNode[V], bool) {
	for i := range nodes {
		if nodes[i].name == name {
			out := make([]ringNode[V], len(nodes))
			copy(out, nodes)
			out[i] = ringNode[V]{name: name, node: node, weight: weight}
			return out, true
		}
	}
	out := make([]ringNode[V], len(nodes)+1)
	copy(out, nodes)
	out[len(nodes)] = ringNode[V]{name: name, node: node, weight: weight}
	return out, false
}

func ringAppendPoints[V any](dst []ringPoint[V], base float64, rn ringNode[V]) []ringPoint[V] {
	count := int(IntTruncate(FloatRound(rn.weight * base)))
	if count <= 0 {
		return dst
	}
	prefix := rn.name + ":"
	for at := range count {
		h := hashString(prefix + strconv.Itoa(at+1))
		dst = append(dst, ringPoint[V]{hash: h, name: rn.name, node: rn.node, weight: rn.weight})
	}
	return dst
}

func ringComparePoints[V any](a, b ringPoint[V]) int {
	if a.hash != b.hash {
		return cmp.Compare(a.hash, b.hash)
	}
	return cmp.Compare(a.name, b.name)
}

func ringHashesOf[V any](points []ringPoint[V]) []int32 {
	if len(points) == 0 {
		return nil
	}
	hashes := make([]int32, len(points))
	for i := range points {
		hashes[i] = points[i].hash
	}
	return hashes
}

func ringLower(hashes []int32, target int32) int {
	low, high := 0, len(hashes)-1
	for low <= high {
		mid := (low + high) / 2
		if hashes[mid] >= target {
			high = mid - 1
		} else {
			low = mid + 1
		}
	}
	return low
}

func ringNearestAny(hashes []int32, target int32) int {
	length := len(hashes)
	low := ringLower(hashes, target)
	first := low
	if low == length {
		first = low - 1
	}
	if low-1 < 0 {
		return first
	}
	targetF := float64(target)
	if math.Abs(float64(hashes[first])-targetF) <= math.Abs(float64(hashes[low-1])-targetF) {
		return first
	}
	return low - 1
}

func ringAround[V any](points []ringPoint[V], counts map[string]int32, low int) int {
	length := len(points)
	limit := low
	if length-low > limit {
		limit = length - low
	}
	for step := 1; step <= limit; step++ {
		left := low - step
		if left >= 0 && left < length && counts[points[left].name] >= 0 {
			return left
		}
		right := low + step
		if right >= 0 && right < length && counts[points[right].name] >= 0 {
			return right
		}
	}
	if low == length {
		return low - 1
	}
	return low
}

func ringNearestExcluding[V any](points []ringPoint[V], hashes []int32, target int32, counts map[string]int32) int {
	length := len(hashes)
	low := ringLower(hashes, target)
	first := low
	if low == length {
		first = low - 1
	}
	if first >= 0 && first < len(points) && counts[points[first].name] < 0 {
		return ringAround(points, counts, low)
	}
	return first
}

func ringTotalWeight[V any](nodes []ringNode[V]) float64 {
	sorted := make([]ringNode[V], len(nodes))
	copy(sorted, nodes)
	slices.SortStableFunc(sorted, func(a, b ringNode[V]) int {
		return cmp.Compare(a.name, b.name)
	})
	var sum float64
	for i := range sorted {
		sum += sorted[i].weight
	}
	return sum
}

func (r *typedHashRing[V]) addTyped(fb *Fiber, weightOpt Opt[float64], node V) *typedHashRing[V] {
	w := 1.0
	if weightOpt.Ok {
		w = weightOpt.Val
	}
	weight := ringFmax(w, 0.1)
	name := r.keyFn(fb, node)
	nextNodes, exists := ringPlaced(r.nodes, name, node, weight)
	freshCount := int(IntTruncate(FloatRound(weight * r.base)))
	if freshCount < 0 {
		freshCount = 0
	}
	allPoints := make([]ringPoint[V], 0, len(r.points)+freshCount)
	if exists {
		for _, p := range r.points {
			if p.name != name {
				allPoints = append(allPoints, p)
			}
		}
	} else {
		allPoints = append(allPoints, r.points...)
	}
	allPoints = ringAppendPoints(allPoints, r.base, ringNode[V]{name: name, node: node, weight: weight})
	slices.SortStableFunc(allPoints, ringComparePoints[V])
	return &typedHashRing[V]{
		keyFn:  r.keyFn,
		boxV:   r.boxV,
		unboxV: r.unboxV,
		base:   r.base,
		nodes:  nextNodes,
		points: allPoints,
		hashes: ringHashesOf(allPoints),
	}
}

func (r *typedHashRing[V]) addManyTyped(fb *Fiber, weightOpt Opt[float64], addNodes []V) *typedHashRing[V] {
	w := 1.0
	if weightOpt.Ok {
		w = weightOpt.Val
	}
	weight := ringFmax(w, 0.1)
	added := make([]ringNode[V], 0, len(addNodes))
	addedNames := make(map[string]struct{}, len(addNodes))
	for _, n := range addNodes {
		name := r.keyFn(fb, n)
		added, _ = ringPlaced(added, name, n, weight)
		addedNames[name] = struct{}{}
	}
	nextNodes := r.nodes
	for _, a := range added {
		nextNodes, _ = ringPlaced(nextNodes, a.name, a.node, a.weight)
	}
	perNode := int(IntTruncate(FloatRound(weight * r.base)))
	if perNode < 0 {
		perNode = 0
	}
	allPoints := make([]ringPoint[V], 0, len(r.points)+len(added)*perNode)
	for _, p := range r.points {
		if _, replaced := addedNames[p.name]; !replaced {
			allPoints = append(allPoints, p)
		}
	}
	for _, a := range added {
		allPoints = ringAppendPoints(allPoints, r.base, a)
	}
	slices.SortStableFunc(allPoints, ringComparePoints[V])
	return &typedHashRing[V]{
		keyFn:  r.keyFn,
		boxV:   r.boxV,
		unboxV: r.unboxV,
		base:   r.base,
		nodes:  nextNodes,
		points: allPoints,
		hashes: ringHashesOf(allPoints),
	}
}

func (r *typedHashRing[V]) removeTyped(fb *Fiber, node V) *typedHashRing[V] {
	gone := r.keyFn(fb, node)
	nextNodes := make([]ringNode[V], 0, len(r.nodes))
	for _, rn := range r.nodes {
		if rn.name != gone {
			nextNodes = append(nextNodes, rn)
		}
	}
	nextPoints := make([]ringPoint[V], 0, len(r.points))
	for _, p := range r.points {
		if p.name != gone {
			nextPoints = append(nextPoints, p)
		}
	}
	return &typedHashRing[V]{
		keyFn:  r.keyFn,
		boxV:   r.boxV,
		unboxV: r.unboxV,
		base:   r.base,
		nodes:  nextNodes,
		points: nextPoints,
		hashes: ringHashesOf(nextPoints),
	}
}

func (r *typedHashRing[V]) hasTyped(fb *Fiber, node V) bool {
	wanted := r.keyFn(fb, node)
	for i := range r.nodes {
		if r.nodes[i].name == wanted {
			return true
		}
	}
	return false
}

func (r *typedHashRing[V]) getTyped(input string) (V, bool) {
	if len(r.points) == 0 {
		var zero V
		return zero, false
	}
	at := ringNearestAny(r.hashes, hashString(input))
	return r.points[at].node, true
}

type ringShardCand struct {
	shard int32
	at    int
	dist  float64
}

type ringShardPick[V any] struct {
	shard int32
	node  V
	ok    bool
}

func (r *typedHashRing[V]) getShardsTyped(requested int32) ([]V, bool) {
	if len(r.points) == 0 {
		return nil, false
	}
	count := int(requested)
	if count < 0 {
		count = 0
	}
	total := ringTotalWeight(r.nodes)
	nodeCount := len(r.nodes)
	closest := make([]ringShardCand, count)
	for s := range count {
		spot := hashString("shard-" + strconv.Itoa(s))
		at := ringNearestAny(r.hashes, spot)
		dist := math.Abs(float64(r.hashes[at]) - float64(spot))
		closest[s] = ringShardCand{shard: int32(s), at: at, dist: dist}
	}
	slices.SortStableFunc(closest, func(a, b ringShardCand) int {
		return cmp.Compare(a.dist, b.dist)
	})

	counts := make(map[string]int32, nodeCount)
	fullCount := 0
	near := make([]ringShardPick[V], count)
	left := make([]int32, 0)
	countF := float64(count)

	for i, c := range closest {
		pt := r.points[c.at]
		prev := counts[pt.name]
		if prev < 0 {
			near[i] = ringShardPick[V]{shard: c.shard}
			left = append(left, c.shard)
			continue
		}
		has := prev + 1
		share := ringFmax(1.0, FloatFloor(countF*(pt.weight/total)))
		if float64(has) >= share {
			counts[pt.name] = -1
			fullCount++
		} else {
			counts[pt.name] = has
		}
		near[i] = ringShardPick[V]{shard: c.shard, node: pt.node, ok: true}
	}

	slices.Sort(left)
	far := make([]ringShardPick[V], len(left))
	for i, s := range left {
		spot := hashString("shard-" + strconv.Itoa(int(s)))
		var at int
		if fullCount == nodeCount {
			at = ringNearestAny(r.hashes, spot)
		} else {
			at = ringNearestExcluding(r.points, r.hashes, spot, counts)
		}
		pt := r.points[at]
		prev := counts[pt.name]
		if prev < 0 {
			far[i] = ringShardPick[V]{shard: s, node: pt.node, ok: true}
			continue
		}
		has := prev + 1
		share := ringFmax(1.0, FloatFloor(countF*(pt.weight/total)))
		if float64(has) >= share {
			counts[pt.name] = -1
			fullCount++
		} else {
			counts[pt.name] = has
		}
		far[i] = ringShardPick[V]{shard: s, node: pt.node, ok: true}
	}

	combined := make([]ringShardPick[V], 0, count)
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
	slices.SortStableFunc(combined, func(a, b ringShardPick[V]) int {
		return cmp.Compare(a.shard, b.shard)
	})
	out := make([]V, len(combined))
	for i := range combined {
		out[i] = combined[i].node
	}
	return out, true
}
