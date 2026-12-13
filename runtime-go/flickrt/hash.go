package flickrt

// HashSet and HashMap: the elements or keys are kept in the order the JS
// target walks them, by the witness's hash five bits at a time from the
// lowest, and by insertion among equal hashes; a HAMT of their own keeps
// them so (hamt.go).

type witnessKind uint8

const (
	witnessDynamic witnessKind = iota
	witnessInt
	witnessString
	witnessComparable
)

// Witness is `EqHash w a`: the equality and hash of a collection.
type Witness struct {
	eq     Value
	hash   Value
	eqFn   func(*Fiber, Value, Value) bool
	hashFn func(*Fiber, Value) int32
	kind   witnessKind
	codec  any
}

func eqIntVal(_ *Fiber, a, b Value) bool    { return a.(int32) == b.(int32) }
func hashIntVal(_ *Fiber, a Value) int32    { return optimize(a.(int32)) }
func eqStringVal(_ *Fiber, a, b Value) bool { return a.(string) == b.(string) }
func hashStringVal(_ *Fiber, a Value) int32 { return hashString(a.(string)) }

var (
	eqHashIntWitness    = &Witness{eqFn: eqIntVal, hashFn: hashIntVal, kind: witnessInt}
	eqHashStringWitness = &Witness{eqFn: eqStringVal, hashFn: hashStringVal, kind: witnessString}
	// EqHashInt and EqHashString are canonical witnesses for int32 and string keys.
	EqHashInt    Value = eqHashIntWitness
	EqHashString Value = eqHashStringWitness
)

func (w *Witness) equal(fb *Fiber, a, b Value) bool {
	if w.eqFn != nil {
		return w.eqFn(fb, a, b)
	}
	return Bool(Apply2(fb, w.eq, a, b))
}

func (w *Witness) of(fb *Fiber, a Value) int32 {
	if w.hashFn != nil {
		return w.hashFn(fb, a)
	}
	return Apply(fb, w.hash, a).(int32)
}

// EqHashWith is `EqHash.with eq hash body`: `body` gets a fresh witness.
func EqHashWith(fb *Fiber, eq, hash, body Value) Value {
	return Apply(fb, body, &Witness{eq: eq, hash: hash})
}

// EqHashCanonical is the witness of a `Hash` instance.
func EqHashCanonical(fb *Fiber, d Value) Value {
	return &Witness{eq: Method(fb, Super(fb, d, "Eq"), "eq"), hash: Method(fb, d, "hash")}
}

// EqHashDirect builds a canonical witness from direct Go equality and hash callbacks.
func EqHashDirect(eqFn func(*Fiber, Value, Value) bool, hashFn func(*Fiber, Value) int32) Value {
	return &Witness{eqFn: eqFn, hashFn: hashFn}
}

type entry struct {
	key, value Value
	hash       int32
}

// walk is where a hash puts an entry in the HAMT's walk: its five-bit
// chunks from the lowest, most significant first.
func walk(h int32) uint64 {
	u, key := uint32(h), uint64(0)
	for shift := 0; shift < 35; shift += 5 {
		key = key<<5 | uint64(u>>shift&31)
	}
	return key
}

// table is the entries of a set or map; never mutated.
type table struct {
	w    *Witness
	root *hnode
	size int32
}

// set puts `k` and `v`: a new key replaces an equal one in its place, and
// with `keep` the old entry stays.
func (t *table) set(fb *Fiber, k, v Value, h int32, keep bool) *table {
	root, added := t.root.with(fb, t.w, entry{k, v, h}, 0, keep)
	if root == t.root {
		return t
	}
	size := t.size
	if added {
		size++
	}
	return &table{t.w, root, size}
}

// tableSession runs a sequence of updates over a dynamic HAMT `*table` using a
// single editToken. Nodes created in this session mutate in place; shared nodes
// from the starting table are copied at most once. Calling finish closes the
// token in O(1) so all its nodes become shared and immutable.
type tableSession struct {
	w     *Witness
	root  *hnode
	size  int32
	orig  *table
	token *editToken
}

func (t *table) transient() tableSession {
	return tableSession{
		w:     t.w,
		root:  t.root,
		size:  t.size,
		orig:  t,
		token: newEditToken(),
	}
}

func (s *tableSession) checkOpen() {
	if s.token.done {
		panic(Defect{"transient session already finished"})
	}
}

func (s *tableSession) set(fb *Fiber, k, v Value, h int32, keep bool) {
	s.checkOpen()
	var added bool
	s.root, added = s.root.withTransient(fb, s.w, entry{k, v, h}, 0, keep, s.token)
	if added {
		s.size++
	}
}

// putUnique inserts an entry whose key is known not to exist in the session yet.
func (s *tableSession) putUnique(e entry) {
	s.checkOpen()
	s.root, _ = s.root.withTransient(nil, nil, e, 0, false, s.token)
	s.size++
}

func (s *tableSession) deleteKey(fb *Fiber, k Value, h int32) {
	s.checkOpen()
	var removed bool
	s.root, removed = s.root.withoutTransient(fb, s.w, k, h, 0, s.token)
	if removed {
		s.size--
	}
}

func (s *tableSession) modify(fb *Fiber, k Value, h int32, f func(*Fiber, Value) Value) bool {
	s.checkOpen()
	var found bool
	s.root, found = s.root.modifyTransient(fb, s.w, k, h, 0, f, s.token)
	return found
}

// finish closes the session in O(1) and returns a persistent *table.
func (s *tableSession) finish() *table {
	s.token.finish()
	if s.orig != nil && s.root == s.orig.root && s.size == s.orig.size {
		return s.orig
	}
	return &table{w: s.w, root: s.root, size: s.size}
}

func (t *table) deleteKey(fb *Fiber, k Value) *table {
	root, removed := t.root.without(fb, t.w, k, t.w.of(fb, k), 0)
	if !removed {
		return t
	}
	return &table{t.w, root, t.size - 1}
}

func (t *table) get(fb *Fiber, k Value, h int32) (Value, bool) {
	e, found := t.root.find(fb, t.w, k, h, 0)
	return e.value, found
}

func (t *table) has(fb *Fiber, k Value) bool {
	_, found := t.root.find(fb, t.w, k, t.w.of(fb, k), 0)
	return found
}

// all is the entries in walk order.
func (t *table) all() []entry {
	out := make([]entry, 0, t.size)
	t.root.each(func(e entry) bool { out = append(out, e); return true })
	return out
}

// kept is the table of the entries `keep` keeps, each as it gives it, in
// the same order.
func (t *table) kept(keep func(entry) (entry, bool)) *table {
	s := empty(t.w).transient()
	t.root.each(func(e entry) bool {
		if e, ok := keep(e); ok {
			s.putUnique(e)
		}
		return true
	})
	return s.finish()
}

func empty(w Value) *table { return &table{w: w.(*Witness)} }

// hashMapAny is implemented by typed HAMT HashMap representations for seamless
// dynamic interoperability without eager conversion.
type hashMapAny interface {
	mapSize() int32
	mapWitness() *Witness
	mapEmptyLike() Value
	mapGet(fb *Fiber, k Value) (Value, bool)
	mapGetHash(fb *Fiber, k Value, h int32) (Value, bool)
	mapInsert(fb *Fiber, k, v Value) Value
	mapRemove(fb *Fiber, k Value) Value
	mapUnion(fb *Fiber, other Value) Value
	mapRemoveMany(fb *Fiber, keys []Value) Value
	mapRemoveManyIter(fb *Fiber, n int, at func(int) Value) Value
	mapSetMany(fb *Fiber, items []Value) Value
	mapSetManyIter(fb *Fiber, n int, at func(int) (Value, Value)) Value
	mapFilter(fb *Fiber, f Value) Value
	mapEach(f func(k, v Value, h int32) bool) bool
	mapToTable() *table
}

// hashSetAny is implemented by typed HAMT HashSet representations for seamless
// dynamic interoperability without eager conversion.
type hashSetAny interface {
	setSize() int32
	setWitness() *Witness
	setEmptyLike() Value
	setMember(fb *Fiber, x Value) bool
	setInsert(fb *Fiber, x Value) Value
	setRemove(fb *Fiber, x Value) Value
	setUnion(fb *Fiber, other Value) Value
	setFilter(keep func(Value) bool) Value
	setEach(f func(k Value, h int32) bool) bool
	setToTable() *table
}

// HashSet is `HashSet w a`.
type HashSet struct{ *table }

// HashMap is `HashMap w k v`.
type HashMap struct{ *table }

func setOf(t *table) Value { return HashSet{t} }
func mapOf(t *table) Value { return HashMap{t} }

func set(s Value) *table {
	if hs, ok := s.(HashSet); ok {
		return hs.table
	}
	return s.(hashSetAny).setToTable()
}

func hmap(m Value) *table {
	if hm, ok := m.(HashMap); ok {
		return hm.table
	}
	return m.(hashMapAny).mapToTable()
}

func mapSize(m Value) int32 {
	if hm, ok := m.(HashMap); ok {
		return hm.size
	}
	return m.(hashMapAny).mapSize()
}

func mapWitness(m Value) *Witness {
	if hm, ok := m.(HashMap); ok {
		return hm.w
	}
	return m.(hashMapAny).mapWitness()
}

func mapEmptyLike(m Value) Value {
	if hm, ok := m.(HashMap); ok {
		return mapOf(empty(hm.w))
	}
	return m.(hashMapAny).mapEmptyLike()
}

func mapEach(m Value, f func(k, v Value, h int32) bool) bool {
	if hm, ok := m.(HashMap); ok {
		return hm.root.each(func(e entry) bool { return f(e.key, e.value, e.hash) })
	}
	return m.(hashMapAny).mapEach(f)
}

func hashMapLookup(fb *Fiber, k, m Value) (Value, bool) {
	if hm, ok := m.(HashMap); ok {
		return hm.get(fb, k, hm.w.of(fb, k))
	}
	return m.(hashMapAny).mapGet(fb, k)
}

func hashMapLookupHash(fb *Fiber, k Value, h int32, m Value) (Value, bool) {
	if hm, ok := m.(HashMap); ok {
		return hm.get(fb, k, h)
	}
	return m.(hashMapAny).mapGetHash(fb, k, h)
}

func setSize(s Value) int32 {
	if hs, ok := s.(HashSet); ok {
		return hs.size
	}
	return s.(hashSetAny).setSize()
}

func setEmptyLike(s Value) Value {
	if hs, ok := s.(HashSet); ok {
		return setOf(empty(hs.w))
	}
	return s.(hashSetAny).setEmptyLike()
}

func setEach(s Value, f func(k Value, h int32) bool) bool {
	if hs, ok := s.(HashSet); ok {
		return hs.root.each(func(e entry) bool { return f(e.key, e.hash) })
	}
	return s.(hashSetAny).setEach(f)
}

func setMemberBool(fb *Fiber, x, s Value) bool {
	if hs, ok := s.(HashSet); ok {
		return hs.has(fb, x)
	}
	return s.(hashSetAny).setMember(fb, x)
}

func HashSetWith(w Value) Value             { return setOf(empty(w)) }
func HashSetEmpty(fb *Fiber, d Value) Value { return HashSetWith(EqHashCanonical(fb, d)) }
func HashSetEmptyDirect(eqFn func(*Fiber, Value, Value) bool, hashFn func(*Fiber, Value) int32) Value {
	return HashSetWith(EqHashDirect(eqFn, hashFn))
}
func HashSetSize(s Value) int32   { return setSize(s) }
func HashSetIsEmpty(s Value) bool { return setSize(s) == 0 }

// HashSetInsert adds an element; an equal one already there stays.
func HashSetInsert(fb *Fiber, x, s Value) Value {
	if hs, ok := s.(HashSet); ok {
		return setOf(hs.set(fb, x, Unit, hs.w.of(fb, x), true))
	}
	return s.(hashSetAny).setInsert(fb, x)
}

func HashSetFromList(fb *Fiber, w, xs Value) Value {
	s := empty(w).transient()
	for _, x := range List(xs) {
		s.set(fb, x, Unit, s.w.of(fb, x), true)
	}
	return setOf(s.finish())
}

// HashSetFromSeq consumes a finite sequence once in order without a temporary list.
func HashSetFromSeq(fb *Fiber, w, xs Value) Value {
	s := empty(w).transient()
	for x := range Iter(fb, xs) {
		s.set(fb, x, Unit, s.w.of(fb, x), true)
	}
	return setOf(s.finish())
}

func HashSetRemove(fb *Fiber, x, s Value) Value {
	if hs, ok := s.(HashSet); ok {
		return setOf(hs.deleteKey(fb, x))
	}
	return s.(hashSetAny).setRemove(fb, x)
}

func HashSetMember(fb *Fiber, x, s Value) Value {
	return setMemberBool(fb, x, s)
}

func HashSetToList(s Value) Value {
	out := make([]Value, 0, setSize(s))
	setEach(s, func(k Value, _ int32) bool { out = append(out, k); return true })
	return out
}

// HashSetToSeq returns a lazy, restartable sequence of elements in HAMT walk order.
func HashSetToSeq(s Value) Value {
	return seq(func(_ *Fiber, yield func(Value) bool) {
		setEach(s, func(k Value, _ int32) bool {
			return yield(k)
		})
	})
}

// HashSetUnion is the elements of `a`, then those of `b` it lacks.
func HashSetUnion(fb *Fiber, a, b Value) Value {
	hs, ok := a.(HashSet)
	if !ok {
		return a.(hashSetAny).setUnion(fb, b)
	}
	s := hs.table.transient()
	setEach(b, func(k Value, _ int32) bool {
		s.set(fb, k, Unit, s.w.of(fb, k), true)
		return true
	})
	out := s.finish()
	if out == hs.table {
		return a
	}
	return setOf(out)
}

func HashSetRehash(fb *Fiber, w, s Value) Value {
	sess := empty(w).transient()
	setEach(s, func(k Value, _ int32) bool {
		sess.set(fb, k, Unit, sess.w.of(fb, k), true)
		return true
	})
	return setOf(sess.finish())
}

func filterSet(s Value, keep func(Value) bool) Value {
	if hs, ok := s.(HashSet); ok {
		return setOf(hs.kept(func(e entry) (entry, bool) { return e, keep(e.key) }))
	}
	return s.(hashSetAny).setFilter(keep)
}

func HashSetIntersection(fb *Fiber, that, s Value) Value {
	return filterSet(s, func(x Value) bool { return setMemberBool(fb, x, that) })
}

func HashSetDifference(fb *Fiber, that, s Value) Value {
	return filterSet(s, func(x Value) bool { return !setMemberBool(fb, x, that) })
}

func HashSetIsSubset(fb *Fiber, that, s Value) Value {
	ok := true
	setEach(s, func(k Value, _ int32) bool {
		if !setMemberBool(fb, k, that) {
			ok = false
			return false
		}
		return true
	})
	return ok
}

func HashSetMap(fb *Fiber, w, f, s Value) Value {
	sess := empty(w).transient()
	setEach(s, func(k Value, _ int32) bool {
		y := Apply(fb, f, k)
		sess.set(fb, y, Unit, sess.w.of(fb, y), true)
		return true
	})
	return setOf(sess.finish())
}

func HashSetFilter(fb *Fiber, f, s Value) Value {
	return filterSet(s, func(x Value) bool { return Bool(Apply(fb, f, x)) })
}

func HashSetSome(fb *Fiber, f, s Value) Value {
	found := false
	setEach(s, func(k Value, _ int32) bool {
		if Bool(Apply(fb, f, k)) {
			found = true
			return false
		}
		return true
	})
	return found
}

func HashSetEvery(fb *Fiber, f, s Value) Value {
	all := true
	setEach(s, func(k Value, _ int32) bool {
		if !Bool(Apply(fb, f, k)) {
			all = false
			return false
		}
		return true
	})
	return all
}

func HashSetReduce(fb *Fiber, zero, f, s Value) Value {
	acc := zero
	setEach(s, func(k Value, _ int32) bool {
		acc = Apply2(fb, f, acc, k)
		return true
	})
	return acc
}

// Redacted is a value `show` does not reveal.
type Redacted struct{ value Value }

func RedactedMake(v Value) Value   { return &Redacted{v} }
func RedactedReveal(r Value) Value { return r.(*Redacted).value }
func RedactedEquivalent(fb *Fiber, eq, a, b Value) Value {
	return Apply2(fb, eq, a.(*Redacted).value, b.(*Redacted).value)
}

var continueTag = Tag("Loop.Step.Continue")

// Loop is `Loop.loop step state`: runs until `Done`, in constant stack.
func Loop(fb *Fiber, step, state Value) Value {
	for s := state; ; {
		next := Apply(fb, step, s).(*Data)
		if next.Tag != continueTag {
			return next.Fields()[0]
		}
		s = next.Fields()[0]
	}
}

// A Trampoline: its value when done, else the thunk of its next step.
type trampoline struct {
	done  bool
	value Value
}

func TrampolineDone(v Value) Value        { return &trampoline{true, v} }
func TrampolineSuspend(thunk Value) Value { return &trampoline{false, thunk} }

// TrampolineRun runs the steps until one is done, in constant stack.
func TrampolineRun(fb *Fiber, t Value) Value {
	cur := t.(*trampoline)
	for !cur.done {
		cur = Apply(fb, cur.value, Unit).(*trampoline)
	}
	return cur.value
}

// ValidationMap2 is `map2` of a `Validation`: the errors of both, combined,
// or `f` of both values.
func ValidationMap2(fb *Fiber, combine, f, x, y Value) Value {
	a, b := x.(*Data), y.(*Data)
	switch {
	case a.Tag == "Failure" && b.Tag == "Failure":
		return Err(Apply2(fb, combine, a.Fields()[0], b.Fields()[0]))
	case a.Tag == "Failure":
		return a
	case b.Tag == "Failure":
		return b
	}
	return Ok(Apply2(fb, f, a.Fields()[0], b.Fields()[0]))
}
