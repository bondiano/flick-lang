package flickrt

import (
	"math"
	"sync"
	"sync/atomic"
)

const (
	refKindValue uint32 = iota
	refKindInt
	refKindInt64
	refKindFloat
	refKindBool
	// Single-fiber variants emitted only when the Go compiler proves no second
	// goroutine can ever run in the program.
	refKindLocalValue
	refKindLocalInt
	refKindLocalInt64
	refKindLocalFloat
	refKindLocalBool
)

// Ref is a mutable cell that fibers share: every concurrent read and write is a
// single lock-free atomic access (no mutex, no defer), and `modify` runs a
// linearizable CAS loop. Scalar cells store their unboxed payload in `u64`
// (atomic) or `p64` (single-fiber); generic cells store an immutable `*Value`
// pointer in `val` (atomic) or `pval` (single-fiber). If an erased `RefSet`
// writes a mismatched dynamic type into a scalar cell, `kind` downgrades
// monotonically to `refKindValue` after storing into `val`.
type Ref struct {
	val  atomic.Pointer[Value]
	u64  atomic.Uint64
	pval Value
	p64  uint64
	kind atomic.Uint32
}

func makeRefKind(k uint32) *Ref {
	r := &Ref{}
	r.kind.Store(k)
	return r
}

func RefMake(v Value) Value {
	switch x := v.(type) {
	case int32:
		return RefMakeInt(x)
	case int64:
		return RefMakeInt64(x)
	default:
		r := makeRefKind(refKindValue)
		r.val.Store(&v)
		return r
	}
}

func RefMakeInt(v int32) Value {
	r := makeRefKind(refKindInt)
	r.u64.Store(uint64(uint32(v)))
	return r
}

func RefMakeInt64(v int64) Value {
	r := makeRefKind(refKindInt64)
	r.u64.Store(uint64(v))
	return r
}

func RefMakeFloat(v float64) Value {
	r := makeRefKind(refKindFloat)
	r.u64.Store(math.Float64bits(v))
	return r
}

func RefMakeBool(v bool) Value {
	r := makeRefKind(refKindBool)
	if v {
		r.u64.Store(1)
	}
	return r
}

func RefMakeLocal(v Value) Value {
	r := makeRefKind(refKindLocalValue)
	r.pval = v
	return r
}

func RefMakeIntLocal(v int32) Value {
	r := makeRefKind(refKindLocalInt)
	r.p64 = uint64(uint32(v))
	return r
}

func RefMakeInt64Local(v int64) Value {
	r := makeRefKind(refKindLocalInt64)
	r.p64 = uint64(v)
	return r
}

func RefMakeFloatLocal(v float64) Value {
	r := makeRefKind(refKindLocalFloat)
	r.p64 = math.Float64bits(v)
	return r
}

func RefMakeBoolLocal(v bool) Value {
	r := makeRefKind(refKindLocalBool)
	if v {
		r.p64 = 1
	}
	return r
}

func RefSame(a, b Value) Value { return a.(*Ref) == b.(*Ref) }

func RefGet(r Value) Value {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindInt:
		return int32(cell.u64.Load())
	case refKindInt64:
		return int64(cell.u64.Load())
	case refKindFloat:
		return math.Float64frombits(cell.u64.Load())
	case refKindBool:
		return cell.u64.Load() != 0
	case refKindLocalInt:
		return int32(cell.p64)
	case refKindLocalInt64:
		return int64(cell.p64)
	case refKindLocalFloat:
		return math.Float64frombits(cell.p64)
	case refKindLocalBool:
		return cell.p64 != 0
	case refKindLocalValue:
		return cell.pval
	default:
		return *cell.val.Load()
	}
}

func RefGetLocal(r Value) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalValue {
		return cell.pval
	}
	return RefGet(r)
}

func refGetIntSlow(cell *Ref) int32 {
	switch cell.kind.Load() {
	case refKindLocalInt:
		return int32(cell.p64)
	case refKindLocalValue:
		return cell.pval.(int32)
	case refKindInt:
		return int32(cell.u64.Load())
	default:
		return (*cell.val.Load()).(int32)
	}
}

func RefGetInt(r Value) int32 {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindInt {
		return int32(cell.u64.Load())
	}
	return refGetIntSlow(cell)
}

func RefGetIntLocal(r Value) int32 {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalInt {
		return int32(cell.p64)
	}
	return refGetIntSlow(cell)
}

func RefGetInt64(r Value) int64 {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindInt64:
		return int64(cell.u64.Load())
	case refKindLocalInt64:
		return int64(cell.p64)
	case refKindLocalValue:
		return cell.pval.(int64)
	default:
		return (*cell.val.Load()).(int64)
	}
}

func RefGetInt64Local(r Value) int64 {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalInt64 {
		return int64(cell.p64)
	}
	return RefGetInt64(r)
}

func RefGetFloat(r Value) float64 {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindFloat:
		return math.Float64frombits(cell.u64.Load())
	case refKindLocalFloat:
		return math.Float64frombits(cell.p64)
	case refKindLocalValue:
		return cell.pval.(float64)
	default:
		return (*cell.val.Load()).(float64)
	}
}

func RefGetFloatLocal(r Value) float64 {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalFloat {
		return math.Float64frombits(cell.p64)
	}
	return RefGetFloat(r)
}

func RefGetBool(r Value) bool {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindBool:
		return cell.u64.Load() != 0
	case refKindLocalBool:
		return cell.p64 != 0
	case refKindLocalValue:
		return cell.pval.(bool)
	default:
		return (*cell.val.Load()).(bool)
	}
}

func RefGetBoolLocal(r Value) bool {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalBool {
		return cell.p64 != 0
	}
	return RefGetBool(r)
}

func RefSet(r, v Value) Value {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindInt:
		if n, ok := v.(int32); ok {
			cell.u64.Store(uint64(uint32(n)))
			return Unit
		}
		cell.val.Store(&v)
		cell.kind.Store(refKindValue)
	case refKindInt64:
		if n, ok := v.(int64); ok {
			cell.u64.Store(uint64(n))
			return Unit
		}
		cell.val.Store(&v)
		cell.kind.Store(refKindValue)
	case refKindFloat:
		if n, ok := v.(float64); ok {
			cell.u64.Store(math.Float64bits(n))
			return Unit
		}
		cell.val.Store(&v)
		cell.kind.Store(refKindValue)
	case refKindBool:
		if b, ok := v.(bool); ok {
			var bits uint64
			if b {
				bits = 1
			}
			cell.u64.Store(bits)
			return Unit
		}
		cell.val.Store(&v)
		cell.kind.Store(refKindValue)
	case refKindLocalInt:
		if n, ok := v.(int32); ok {
			cell.p64 = uint64(uint32(n))
			return Unit
		}
		cell.pval = v
		cell.kind.Store(refKindLocalValue)
	case refKindLocalInt64:
		if n, ok := v.(int64); ok {
			cell.p64 = uint64(n)
			return Unit
		}
		cell.pval = v
		cell.kind.Store(refKindLocalValue)
	case refKindLocalFloat:
		if n, ok := v.(float64); ok {
			cell.p64 = math.Float64bits(n)
			return Unit
		}
		cell.pval = v
		cell.kind.Store(refKindLocalValue)
	case refKindLocalBool:
		if b, ok := v.(bool); ok {
			if b {
				cell.p64 = 1
			} else {
				cell.p64 = 0
			}
			return Unit
		}
		cell.pval = v
		cell.kind.Store(refKindLocalValue)
	case refKindLocalValue:
		cell.pval = v
	default:
		cell.val.Store(&v)
	}
	return Unit
}

func RefSetLocal(r, v Value) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalValue {
		cell.pval = v
		return Unit
	}
	return RefSet(r, v)
}

func refSetIntSlow(cell *Ref, v int32) Value {
	switch cell.kind.Load() {
	case refKindLocalInt:
		cell.p64 = uint64(uint32(v))
	case refKindLocalValue:
		cell.pval = v
	case refKindInt:
		cell.u64.Store(uint64(uint32(v)))
	default:
		var boxed Value = v
		cell.val.Store(&boxed)
	}
	return Unit
}

func RefSetInt(r Value, v int32) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindInt {
		cell.u64.Store(uint64(uint32(v)))
		return Unit
	}
	return refSetIntSlow(cell, v)
}

func RefSetIntLocal(r Value, v int32) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalInt {
		cell.p64 = uint64(uint32(v))
		return Unit
	}
	return refSetIntSlow(cell, v)
}

func RefSetInt64(r Value, v int64) Value {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindInt64:
		cell.u64.Store(uint64(v))
	case refKindLocalInt64:
		cell.p64 = uint64(v)
	case refKindLocalValue:
		cell.pval = v
	default:
		var boxed Value = v
		cell.val.Store(&boxed)
	}
	return Unit
}

func RefSetInt64Local(r Value, v int64) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalInt64 {
		cell.p64 = uint64(v)
		return Unit
	}
	return RefSetInt64(r, v)
}

func RefSetFloat(r Value, v float64) Value {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindFloat:
		cell.u64.Store(math.Float64bits(v))
	case refKindLocalFloat:
		cell.p64 = math.Float64bits(v)
	case refKindLocalValue:
		cell.pval = v
	default:
		var boxed Value = v
		cell.val.Store(&boxed)
	}
	return Unit
}

func RefSetFloatLocal(r Value, v float64) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalFloat {
		cell.p64 = math.Float64bits(v)
		return Unit
	}
	return RefSetFloat(r, v)
}

func RefSetBool(r Value, v bool) Value {
	cell := r.(*Ref)
	switch cell.kind.Load() {
	case refKindBool:
		var bits uint64
		if v {
			bits = 1
		}
		cell.u64.Store(bits)
	case refKindLocalBool:
		if v {
			cell.p64 = 1
		} else {
			cell.p64 = 0
		}
	case refKindLocalValue:
		cell.pval = v
	default:
		var boxed Value = v
		cell.val.Store(&boxed)
	}
	return Unit
}

func RefSetBoolLocal(r Value, v bool) Value {
	cell := r.(*Ref)
	if cell.kind.Load() == refKindLocalBool {
		if v {
			cell.p64 = 1
		} else {
			cell.p64 = 0
		}
		return Unit
	}
	return RefSetBool(r, v)
}

func RefModify(fb *Fiber, r, f Value) Value {
	cell := r.(*Ref)
	for {
		switch cell.kind.Load() {
		case refKindInt:
			old := cell.u64.Load()
			pair := Apply(fb, f, int32(old)).([]Value)
			if n, ok := pair[1].(int32); ok {
				if cell.kind.Load() != refKindInt {
					continue
				}
				if cell.u64.CompareAndSwap(old, uint64(uint32(n))) {
					return pair[0]
				}
			} else {
				next := pair[1]
				cell.val.Store(&next)
				cell.kind.Store(refKindValue)
				return pair[0]
			}
		case refKindInt64:
			old := cell.u64.Load()
			pair := Apply(fb, f, int64(old)).([]Value)
			if n, ok := pair[1].(int64); ok {
				if cell.kind.Load() != refKindInt64 {
					continue
				}
				if cell.u64.CompareAndSwap(old, uint64(n)) {
					return pair[0]
				}
			} else {
				next := pair[1]
				cell.val.Store(&next)
				cell.kind.Store(refKindValue)
				return pair[0]
			}
		case refKindFloat:
			old := cell.u64.Load()
			pair := Apply(fb, f, math.Float64frombits(old)).([]Value)
			if n, ok := pair[1].(float64); ok {
				if cell.kind.Load() != refKindFloat {
					continue
				}
				if cell.u64.CompareAndSwap(old, math.Float64bits(n)) {
					return pair[0]
				}
			} else {
				next := pair[1]
				cell.val.Store(&next)
				cell.kind.Store(refKindValue)
				return pair[0]
			}
		case refKindBool:
			old := cell.u64.Load()
			pair := Apply(fb, f, old != 0).([]Value)
			if b, ok := pair[1].(bool); ok {
				var next uint64
				if b {
					next = 1
				}
				if cell.kind.Load() != refKindBool {
					continue
				}
				if cell.u64.CompareAndSwap(old, next) {
					return pair[0]
				}
			} else {
				next := pair[1]
				cell.val.Store(&next)
				cell.kind.Store(refKindValue)
				return pair[0]
			}
		case refKindLocalInt:
			pair := Apply(fb, f, int32(cell.p64)).([]Value)
			if n, ok := pair[1].(int32); ok {
				cell.p64 = uint64(uint32(n))
			} else {
				cell.pval = pair[1]
				cell.kind.Store(refKindLocalValue)
			}
			return pair[0]
		case refKindLocalInt64:
			pair := Apply(fb, f, int64(cell.p64)).([]Value)
			if n, ok := pair[1].(int64); ok {
				cell.p64 = uint64(n)
			} else {
				cell.pval = pair[1]
				cell.kind.Store(refKindLocalValue)
			}
			return pair[0]
		case refKindLocalFloat:
			pair := Apply(fb, f, math.Float64frombits(cell.p64)).([]Value)
			if n, ok := pair[1].(float64); ok {
				cell.p64 = math.Float64bits(n)
			} else {
				cell.pval = pair[1]
				cell.kind.Store(refKindLocalValue)
			}
			return pair[0]
		case refKindLocalBool:
			pair := Apply(fb, f, cell.p64 != 0).([]Value)
			if b, ok := pair[1].(bool); ok {
				if b {
					cell.p64 = 1
				} else {
					cell.p64 = 0
				}
			} else {
				cell.pval = pair[1]
				cell.kind.Store(refKindLocalValue)
			}
			return pair[0]
		case refKindLocalValue:
			pair := Apply(fb, f, cell.pval).([]Value)
			cell.pval = pair[1]
			return pair[0]
		default:
			oldPtr := cell.val.Load()
			pair := Apply(fb, f, *oldPtr).([]Value)
			next := pair[1]
			if cell.val.CompareAndSwap(oldPtr, &next) {
				return pair[0]
			}
		}
	}
}

// Deferred is a value set once that fibers wait for: its outcome is a task
// each await runs.
type Deferred struct {
	mu      sync.Mutex
	outcome Value
	done    chan struct{}
}

func DeferredMake(*Fiber) Value { return &Deferred{done: make(chan struct{})} }

// settle completes the deferred with `outcome` unless it is done.
func settle(d Value, outcome Value) Value {
	x := d.(*Deferred)
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.outcome != nil {
		return false
	}
	x.outcome = outcome
	close(x.done)
	return true
}

func failing(c *Cause) Value { return Eff(func(*Fiber) Value { panic(&Failure{c}) }) }

func DeferredAwait(fb *Fiber, d Value) Value {
	x := d.(*Deferred)
	wait(fb, x.done)
	return Run(fb, x.outcome)
}

func DeferredIsDone(_ *Fiber, d Value) Value {
	select {
	case <-d.(*Deferred).done:
		return true
	default:
		return false
	}
}

func DeferredPoll(_ *Fiber, d Value) Value {
	x := d.(*Deferred)
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.outcome == nil {
		return None
	}
	return Some(x.outcome)
}

func DeferredSucceed(_ *Fiber, v, d Value) Value         { return settle(d, Succeed(v)) }
func DeferredSync(fb *Fiber, f, d Value) Value           { return settle(d, Succeed(Apply(fb, f, Unit))) }
func DeferredCompleteWith(_ *Fiber, task, d Value) Value { return settle(d, task) }

func DeferredFail(_ *Fiber, err, d Value) Value {
	return settle(d, failing(&Cause{kind: causeFail, err: err}))
}

func DeferredFailSync(fb *Fiber, f, d Value) Value {
	return settle(d, failing(&Cause{kind: causeFail, err: Apply(fb, f, Unit)}))
}

func DeferredFailCause(_ *Fiber, f, d Value) Value { return settle(d, failing(f.(*Supervised).cause)) }

func DeferredFailCauseSync(fb *Fiber, f, d Value) Value {
	return settle(d, failing(Apply(fb, f, Unit).(*Supervised).cause))
}

func DeferredInterrupt(fb *Fiber, d Value) Value {
	return settle(d, failing(&Cause{kind: causeInterrupt, fiber: fb.state.id}))
}

func DeferredInterruptWith(_ *Fiber, id, d Value) Value {
	return settle(d, failing(&Cause{kind: causeInterrupt, fiber: int64(id.(float64))}))
}

// DeferredInto runs `task` and completes the deferred with how it ended.
func DeferredInto(fb *Fiber, d, task Value) Value {
	return masked(fb, fb.state.mask+1, func() Value {
		v, c := catch(func() Value { return Run(fb, task) })
		if c != nil {
			return settle(d, failing(c))
		}
		return settle(d, Succeed(v))
	})
}

// DeferredComplete is `into` unless the deferred is done, without running
// the task then.
func DeferredComplete(fb *Fiber, task, d Value) Value {
	if Bool(DeferredIsDone(fb, d)) {
		return false
	}
	return DeferredInto(fb, d, task)
}

// Latch is a gate fibers wait at: open, it lets them through; `release`
// wakes those waiting without opening it.
type Latch struct {
	mu   sync.Mutex
	open bool
	wake chan struct{} // closed to wake the fibers waiting now
}

func LatchMake(_ *Fiber, open Value) Value {
	return &Latch{open: Bool(open), wake: make(chan struct{})}
}

// wakeAll wakes the waiters; the caller holds the lock.
func (l *Latch) wakeAll() {
	close(l.wake)
	l.wake = make(chan struct{})
}

func LatchOpen(_ *Fiber, latch Value) Value {
	l := latch.(*Latch)
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.open {
		return false
	}
	l.open = true
	l.wakeAll()
	return true
}

func LatchRelease(_ *Fiber, latch Value) Value {
	l := latch.(*Latch)
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.open {
		return false
	}
	l.wakeAll()
	return true
}

func LatchClose(_ *Fiber, latch Value) Value {
	l := latch.(*Latch)
	l.mu.Lock()
	defer l.mu.Unlock()
	was := l.open
	l.open = false
	return was
}

func LatchIsOpen(latch Value) Value {
	l := latch.(*Latch)
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.open
}

func LatchAwait(fb *Fiber, latch Value) Value {
	l := latch.(*Latch)
	l.mu.Lock()
	if l.open {
		l.mu.Unlock()
		return Unit
	}
	wake := l.wake
	l.mu.Unlock()
	wait(fb, wake)
	return Unit
}

func LatchWhenOpen(fb *Fiber, latch, task Value) Value {
	LatchAwait(fb, latch)
	return Run(fb, task)
}
