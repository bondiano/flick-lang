package flickrt

import "slices"

// Dynamic interop, exported HashRing entry points, and editToken-scoped
// transient sessions that defer point generation and sorting until Finish.

func (r *typedHashRing[V]) toVal(v V) Value {
	if r.boxV != nil {
		return r.boxV(v)
	}
	return v
}

func (r *typedHashRing[V]) fromVal(v Value) (V, bool) {
	if r.unboxV != nil {
		return r.unboxV(v), true
	}
	tv, ok := unboxValAny[V](v)
	return tv, ok
}

func (r *typedHashRing[V]) ringAdd(fb *Fiber, weight Opt[float64], node Value) Value {
	tv, ok := r.fromVal(node)
	if !ok {
		return r.ringToDynamic().addTyped(fb, weight, node)
	}
	return r.addTyped(fb, weight, tv)
}

func (r *typedHashRing[V]) ringAddMany(fb *Fiber, weight Opt[float64], nodes []Value) Value {
	typed := make([]V, len(nodes))
	for i, n := range nodes {
		tv, ok := r.fromVal(n)
		if !ok {
			return r.ringToDynamic().addManyTyped(fb, weight, nodes)
		}
		typed[i] = tv
	}
	return r.addManyTyped(fb, weight, typed)
}

func (r *typedHashRing[V]) ringRemove(fb *Fiber, node Value) Value {
	tv, ok := r.fromVal(node)
	if !ok {
		return r.ringToDynamic().removeTyped(fb, node)
	}
	return r.removeTyped(fb, tv)
}

func (r *typedHashRing[V]) ringHas(fb *Fiber, node Value) bool {
	tv, ok := r.fromVal(node)
	if !ok {
		return r.ringToDynamic().hasTyped(fb, node)
	}
	return r.hasTyped(fb, tv)
}

func (r *typedHashRing[V]) ringGet(input string) (Value, bool) {
	v, ok := r.getTyped(input)
	if !ok {
		return nil, false
	}
	return r.toVal(v), true
}

func (r *typedHashRing[V]) ringGetShards(requested int32) ([]Value, bool) {
	xs, ok := r.getShardsTyped(requested)
	if !ok {
		return nil, false
	}
	out := make([]Value, len(xs))
	for i, x := range xs {
		out[i] = r.toVal(x)
	}
	return out, true
}

func (r *typedHashRing[V]) ringToDynamic() *typedHashRing[Value] {
	if dr, ok := any(r).(*typedHashRing[Value]); ok {
		return dr
	}
	nodes := make([]ringNode[Value], len(r.nodes))
	for i, rn := range r.nodes {
		nodes[i] = ringNode[Value]{name: rn.name, node: r.toVal(rn.node), weight: rn.weight}
	}
	points := make([]ringPoint[Value], len(r.points))
	for i, p := range r.points {
		points[i] = ringPoint[Value]{hash: p.hash, name: p.name, node: r.toVal(p.node), weight: p.weight}
	}
	return &typedHashRing[Value]{
		keyFn: func(fb *Fiber, v Value) string {
			tv, _ := r.fromVal(v)
			return r.keyFn(fb, tv)
		},
		base:   r.base,
		nodes:  nodes,
		points: points,
		hashes: r.hashes,
	}
}

// Exported erased functions wired in `packages/std/src/go/runtime.txt`.

func HashRingMake(opts, keyFn Value) Value {
	bw := ringOptIntField(opts, "baseWeight")
	baseVal := int32(128)
	if bw.Ok {
		baseVal = bw.Val
	}
	return &typedHashRing[Value]{
		keyFn: func(fb *Fiber, v Value) string { return AsString(Apply(fb, keyFn, v)) },
		base:  ringFmax(float64(baseVal), 1.0),
	}
}

func HashRingAdd(fb *Fiber, opts, node, ring Value) Value {
	return ring.(hashRingAny).ringAdd(fb, ringOptFloatField(opts, "weight"), node)
}

func HashRingAddMany(fb *Fiber, opts, nodes, ring Value) Value {
	return ring.(hashRingAny).ringAddMany(fb, ringOptFloatField(opts, "weight"), List(nodes))
}

func HashRingRemove(fb *Fiber, node, ring Value) Value {
	return ring.(hashRingAny).ringRemove(fb, node)
}

func HashRingHas(fb *Fiber, node, ring Value) bool {
	return ring.(hashRingAny).ringHas(fb, node)
}

func HashRingGet(input string, ring Value) Value {
	if v, ok := ring.(hashRingAny).ringGet(input); ok {
		return Some(v)
	}
	return None
}

func HashRingGetShards(requested int32, ring Value) Value {
	if xs, ok := ring.(hashRingAny).ringGetShards(requested); ok {
		return Some(xs)
	}
	return None
}

// Exported typed functions for Go release codegen.

func HashRingMakeTyped[V any](
	baseWeight Opt[int32],
	keyFn func(*Fiber, V) string,
	boxV func(V) Value,
	unboxV func(Value) V,
) Value {
	baseVal := int32(128)
	if baseWeight.Ok {
		baseVal = baseWeight.Val
	}
	return &typedHashRing[V]{
		keyFn:  keyFn,
		boxV:   boxV,
		unboxV: unboxV,
		base:   ringFmax(float64(baseVal), 1.0),
	}
}

func HashRingAddTyped[V any](fb *Fiber, weight Opt[float64], node V, ring Value) Value {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		return tr.addTyped(fb, weight, node)
	}
	return ring.(hashRingAny).ringAdd(fb, weight, node)
}

func HashRingAddManyTyped[V any](fb *Fiber, weight Opt[float64], nodes []V, ring Value) Value {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		return tr.addManyTyped(fb, weight, nodes)
	}
	vals := make([]Value, len(nodes))
	for i, n := range nodes {
		vals[i] = n
	}
	return ring.(hashRingAny).ringAddMany(fb, weight, vals)
}

func HashRingRemoveTyped[V any](fb *Fiber, node V, ring Value) Value {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		return tr.removeTyped(fb, node)
	}
	return ring.(hashRingAny).ringRemove(fb, node)
}

func HashRingHasTyped[V any](fb *Fiber, node V, ring Value) bool {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		return tr.hasTyped(fb, node)
	}
	return ring.(hashRingAny).ringHas(fb, node)
}

func HashRingGetTyped[V any](input string, ring Value, unboxV func(Value) V) Opt[V] {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		if v, found := tr.getTyped(input); found {
			return Opt[V]{Val: v, Ok: true}
		}
		return Opt[V]{}
	}
	v, ok := ring.(hashRingAny).ringGet(input)
	if !ok {
		return Opt[V]{}
	}
	if unboxV != nil {
		return Opt[V]{Val: unboxV(v), Ok: true}
	}
	return optFromLookup[V](v, true)
}

func HashRingGetBool(input string, ring Value) OptBool {
	if tr, ok := ring.(*typedHashRing[bool]); ok {
		if v, found := tr.getTyped(input); found {
			return SomeBool(v)
		}
		return OptBoolNone
	}
	if v, ok := ring.(hashRingAny).ringGet(input); ok {
		return SomeBool(AsBool(v))
	}
	return OptBoolNone
}

func HashRingGetRef(input string, ring Value) OptRef {
	if v, ok := ring.(hashRingAny).ringGet(input); ok {
		return SomeRef(v)
	}
	return NoneRef
}

func HashRingGetShardsTyped[V any](requested int32, ring Value, unboxV func(Value) V) Opt[[]V] {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		if xs, found := tr.getShardsTyped(requested); found {
			return Opt[[]V]{Val: xs, Ok: true}
		}
		return Opt[[]V]{}
	}
	xs, ok := ring.(hashRingAny).ringGetShards(requested)
	if !ok {
		return Opt[[]V]{}
	}
	out := make([]V, len(xs))
	for i, x := range xs {
		if unboxV != nil {
			out[i] = unboxV(x)
		} else if x != nil {
			out[i] = x.(V)
		}
	}
	return Opt[[]V]{Val: out, Ok: true}
}

// editToken-scoped transient sessions for HashRing.
//
// Add and Remove update an unshared node slice owned by `token` and track
// touched node names. Finish closes `token` in O(1), retains untouched points
// from the starting ring, generates points for added/updated nodes, and runs
// SortStableFunc once instead of per update.

type ringSessionCore[V any] struct {
	orig        *typedHashRing[V]
	nodes       []ringNode[V]
	indexByName map[string]int
	touched     map[string]struct{}
	owned       bool
	changed     bool
	token       *editToken
}

func newRingSessionCore[V any](orig *typedHashRing[V]) ringSessionCore[V] {
	return ringSessionCore[V]{
		orig:  orig,
		nodes: orig.nodes,
		token: newEditToken(),
	}
}

func (s *ringSessionCore[V]) ensureOwned() {
	if s.token == nil || s.token.done {
		panic(Defect{"transient session already finished"})
	}
	if s.owned {
		return
	}
	s.token.recordCopy(s.orig)
	s.nodes = make([]ringNode[V], len(s.orig.nodes))
	copy(s.nodes, s.orig.nodes)
	s.indexByName = make(map[string]int, len(s.nodes)+8)
	for i, rn := range s.nodes {
		s.indexByName[rn.name] = i
	}
	s.touched = make(map[string]struct{}, 8)
	s.owned = true
}

func (s *ringSessionCore[V]) add(fb *Fiber, weightOpt Opt[float64], node V) {
	w := 1.0
	if weightOpt.Ok {
		w = weightOpt.Val
	}
	weight := ringFmax(w, 0.1)
	name := s.orig.keyFn(fb, node)
	s.ensureOwned()
	s.changed = true
	s.touched[name] = struct{}{}
	if idx, exists := s.indexByName[name]; exists {
		s.nodes[idx] = ringNode[V]{name: name, node: node, weight: weight}
		return
	}
	s.indexByName[name] = len(s.nodes)
	s.nodes = append(s.nodes, ringNode[V]{name: name, node: node, weight: weight})
}

func (s *ringSessionCore[V]) remove(fb *Fiber, node V) {
	gone := s.orig.keyFn(fb, node)
	s.ensureOwned()
	idx, exists := s.indexByName[gone]
	if !exists {
		return
	}
	s.changed = true
	s.touched[gone] = struct{}{}
	copy(s.nodes[idx:], s.nodes[idx+1:])
	var zero ringNode[V]
	s.nodes[len(s.nodes)-1] = zero
	s.nodes = s.nodes[:len(s.nodes)-1]
	delete(s.indexByName, gone)
	for i := idx; i < len(s.nodes); i++ {
		s.indexByName[s.nodes[i].name] = i
	}
}

func (s *ringSessionCore[V]) finish() *typedHashRing[V] {
	s.token.finish()
	if !s.changed {
		return s.orig
	}
	base := s.orig.base
	allPoints := make([]ringPoint[V], 0, len(s.orig.points)+len(s.touched)*int(base))
	needsSort := false
	for _, p := range s.orig.points {
		if _, dirty := s.touched[p.name]; !dirty {
			allPoints = append(allPoints, p)
		}
	}
	for _, rn := range s.nodes {
		if _, dirty := s.touched[rn.name]; dirty {
			allPoints = ringAppendPoints(allPoints, base, rn)
			needsSort = true
		}
	}
	if needsSort {
		slices.SortStableFunc(allPoints, ringComparePoints[V])
	}
	return &typedHashRing[V]{
		keyFn:  s.orig.keyFn,
		boxV:   s.orig.boxV,
		unboxV: s.orig.unboxV,
		base:   base,
		nodes:  s.nodes,
		points: allPoints,
		hashes: ringHashesOf(allPoints),
	}
}

func (s *ringSessionCore[V]) abort() {
	s.token.finish()
	s.nodes = nil
	s.indexByName = nil
	s.touched = nil
}

// HashRingSession drives a compiler-inserted transient session over a typed HashRing[V].
type HashRingSession[V any] struct {
	typed bool
	ts    ringSessionCore[V]
	ds    ringSessionCore[Value]
	orig  Value
}

func HashRingBegin[V any](ring Value) HashRingSession[V] {
	if tr, ok := ring.(*typedHashRing[V]); ok {
		return HashRingSession[V]{typed: true, ts: newRingSessionCore(tr), orig: ring}
	}
	return HashRingSession[V]{typed: false, ds: newRingSessionCore(ring.(hashRingAny).ringToDynamic()), orig: ring}
}

func (s *HashRingSession[V]) Add(fb *Fiber, weight Opt[float64], node V) {
	if s.typed {
		s.ts.add(fb, weight, node)
		return
	}
	s.ds.add(fb, weight, node)
}

func (s *HashRingSession[V]) Remove(fb *Fiber, node V) {
	if s.typed {
		s.ts.remove(fb, node)
		return
	}
	s.ds.remove(fb, node)
}

func (s *HashRingSession[V]) Finish() Value {
	if s.typed {
		out := s.ts.finish()
		if !s.ts.changed {
			return s.orig
		}
		return out
	}
	out := s.ds.finish()
	if !s.ds.changed {
		return s.orig
	}
	return out
}

func (s *HashRingSession[V]) Abort() {
	if s.typed {
		s.ts.abort()
		return
	}
	s.ds.abort()
}

// HashRingDynSession drives a transient session over an erased/polymorphic HashRing.
type HashRingDynSession struct {
	ds   ringSessionCore[Value]
	orig Value
}

func HashRingBeginDyn(ring Value) HashRingDynSession {
	if dr, ok := ring.(*typedHashRing[Value]); ok {
		return HashRingDynSession{ds: newRingSessionCore(dr), orig: ring}
	}
	return HashRingDynSession{ds: newRingSessionCore(ring.(hashRingAny).ringToDynamic()), orig: ring}
}

func (s *HashRingDynSession) Add(fb *Fiber, opts, node Value) {
	s.ds.add(fb, ringOptFloatField(opts, "weight"), node)
}

func (s *HashRingDynSession) Remove(fb *Fiber, node Value) {
	s.ds.remove(fb, node)
}

func (s *HashRingDynSession) Finish() Value {
	out := s.ds.finish()
	if !s.ds.changed {
		return s.orig
	}
	return out
}

func (s *HashRingDynSession) Abort() { s.ds.abort() }
