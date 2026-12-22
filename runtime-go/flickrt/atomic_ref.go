package flickrt

import "sync/atomic"

// AtomicRefSnapshot is an immutable publication node. Because Go's GC keeps
// any snapshot pointer held by a caller live until released, pointer identity
// on `*AtomicRefSnapshot` distinguishes publications across A -> B -> A,
// across int64 version wrap, and across distinct AtomicRef instances without
// payload equality.
type AtomicRefSnapshot struct {
	owner   *AtomicRef
	version int64
	value   Value
}

// AtomicRef publishes coherent DeepImmutable snapshots using a lock-free
// atomic.Pointer swap.
type AtomicRef struct {
	current     atomic.Pointer[AtomicRefSnapshot]
	nextVersion atomic.Int64
}

func AtomicRefMake(initial Value) Value {
	r := &AtomicRef{}
	snap := &AtomicRefSnapshot{
		owner:   r,
		version: 0,
		value:   initial,
	}
	r.current.Store(snap)
	return r
}

func AtomicRefLoad(ref Value) Value {
	return ref.(*AtomicRef).current.Load()
}

func AtomicRefValue(snap Value) Value {
	return snap.(*AtomicRefSnapshot).value
}

func AtomicRefVersion(snap Value) Value {
	return snap.(*AtomicRefSnapshot).version
}

func AtomicRefSamePublication(a, b Value) Value {
	return a.(*AtomicRefSnapshot) == b.(*AtomicRefSnapshot)
}

func AtomicRefStore(next Value, ref Value) Value {
	r := ref.(*AtomicRef)
	snap := &AtomicRefSnapshot{
		owner:   r,
		version: r.nextVersion.Add(1),
		value:   next,
	}
	r.current.Store(snap)
	return snap
}

func AtomicRefSwap(next Value, ref Value) Value {
	r := ref.(*AtomicRef)
	snap := &AtomicRefSnapshot{
		owner:   r,
		version: r.nextVersion.Add(1),
		value:   next,
	}
	return r.current.Swap(snap)
}

func AtomicRefCompareExchange(expected, desired, ref Value) Value {
	r := ref.(*AtomicRef)
	exp := expected.(*AtomicRefSnapshot)
	if exp.owner != r {
		return []Value{false, r.current.Load()}
	}
	if cur := r.current.Load(); cur != exp {
		return []Value{false, cur}
	}
	next := &AtomicRefSnapshot{
		owner:   r,
		version: r.nextVersion.Add(1),
		value:   desired,
	}
	if r.current.CompareAndSwap(exp, next) {
		return []Value{true, next}
	}
	return []Value{false, r.current.Load()}
}
