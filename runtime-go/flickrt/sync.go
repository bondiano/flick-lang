package flickrt

import (
	"sync"
	"sync/atomic"
)

// Ref is a mutable cell that fibers share: each operation is atomic, and
// `modify` runs its pure function under the lock. When `isInt` is 1, `iv`
// holds the authoritative int32 value for lock-free typed reads (`RefGetInt`)
// and unboxed writes (`RefSetInt`); transitions of `isInt` happen under `mu`.
type Ref struct {
	mu    sync.Mutex
	value Value
	isInt atomic.Uint32
	iv    atomic.Int32
}

func RefMake(v Value) Value    { return &Ref{value: v} }
func RefSame(a, b Value) Value { return a.(*Ref) == b.(*Ref) }

func RefGet(r Value) Value {
	cell := r.(*Ref)
	if cell.isInt.Load() == 1 {
		return cell.iv.Load()
	}
	cell.mu.Lock()
	if cell.isInt.Load() == 1 {
		v := cell.iv.Load()
		cell.mu.Unlock()
		return v
	}
	v := cell.value
	cell.mu.Unlock()
	return v
}

func RefGetInt(r Value) int32 {
	cell := r.(*Ref)
	if cell.isInt.Load() == 1 {
		return cell.iv.Load()
	}
	cell.mu.Lock()
	if cell.isInt.Load() == 1 {
		v := cell.iv.Load()
		cell.mu.Unlock()
		return v
	}
	v := cell.value.(int32)
	cell.iv.Store(v)
	cell.isInt.Store(1)
	cell.mu.Unlock()
	return v
}

func RefSet(r, v Value) Value {
	cell := r.(*Ref)
	cell.mu.Lock()
	if cell.isInt.Load() == 1 {
		if n, ok := v.(int32); ok {
			cell.iv.Store(n)
			cell.mu.Unlock()
			return Unit
		}
		cell.value = v
		cell.isInt.Store(0)
		cell.mu.Unlock()
		return Unit
	}
	cell.value = v
	cell.mu.Unlock()
	return Unit
}

func RefSetInt(r Value, v int32) Value {
	cell := r.(*Ref)
	cell.mu.Lock()
	cell.iv.Store(v)
	if cell.isInt.Load() == 0 {
		cell.value = nil
		cell.isInt.Store(1)
	}
	cell.mu.Unlock()
	return Unit
}

func RefModify(fb *Fiber, r, f Value) Value {
	cell := r.(*Ref)
	cell.mu.Lock()
	defer cell.mu.Unlock()
	var cur Value
	if cell.isInt.Load() == 1 {
		cur = cell.iv.Load()
	} else {
		cur = cell.value
	}
	pair := Apply(fb, f, cur).([]Value)
	if cell.isInt.Load() == 1 {
		if n, ok := pair[1].(int32); ok {
			cell.iv.Store(n)
			return pair[0]
		}
		cell.value = pair[1]
		cell.isInt.Store(0)
		return pair[0]
	}
	cell.value = pair[1]
	return pair[0]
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
