package flickrt

import (
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"
)

// Each fiber is a goroutine. A child ends with its value or the cause it
// failed with; interruption is cooperative, at checkpoints and blocking
// waits.
type child struct {
	state     *fiberState
	done      chan struct{}
	value     Value
	cause     *Cause
	mu        sync.Mutex
	ended     bool
	observers []func(*child) // run when it ends, before anyone awaiting it resumes
}

// observe runs `f` when the child ends, or now if it has.
func (c *child) observe(f func(*child)) {
	c.mu.Lock()
	if !c.ended {
		c.observers = append(c.observers, f)
		c.mu.Unlock()
		return
	}
	c.mu.Unlock()
	f(c)
}

// fork runs `task` as a child of `fb` in `owner`, calling `ended` when it
// ends.
// concurrent tells whether a fiber or worker goroutine has run beside main.
// stdoutSingle is true only inside Main before markConcurrent() is called,
// letting single-fiber stdout writes skip outMu; markConcurrent() clears it
// before spawning any goroutine so the go statement establishes happens-before.
var (
	concurrent       atomic.Bool
	stdoutSingle     atomic.Bool
	fiberMetricsHook atomic.Pointer[func(*Fiber) func(*Cause)]
)

func markConcurrent() {
	stdoutSingle.Store(false)
	concurrent.Store(true)
}

func fork(fb *Fiber, owner *Owner, task Value, ended func(*child)) *child {
	return forkAs(newState(), fb, owner, task, ended)
}

// forkAs is `fork` of a fiber with the state given.
func forkAs(state *fiberState, fb *Fiber, owner *Owner, task Value, ended func(*child)) *child {
	markConcurrent()
	c := &child{state: state, done: make(chan struct{})}
	forked(fb.state, c.state)
	inner := *fb
	inner.state, inner.owner = c.state, owner
	tc := counted(fb)
	if tc != nil {
		c.state.clock = tc
		tc.addRunning(1)
	}
	var recorded func(*Cause)
	if record := fiberMetricsHook.Load(); record != nil {
		recorded = (*record)(&inner)
	}
	armSignals()
	go func() {
		if stressing {
			stress()
		}
		if tc != nil {
			defer tc.addRunning(-1)
		}
		c.value, c.cause = catch(func() Value { return Run(&inner, task) })
		if recorded != nil {
			recorded(c.cause)
		}
		suspended(c.state)
		c.mu.Lock()
		c.ended = true
		observers := c.observers
		c.mu.Unlock()
		for _, f := range observers {
			f(c)
		}
		close(c.done)
		if ended != nil {
			ended(c)
		}
	}()
	return c
}

// stop interrupts children and awaits them.
func stop(fb *Fiber, children ...*child) {
	for _, c := range children {
		c.state.interrupt(fb.state.id)
	}
	if tc := parking(fb); tc != nil {
		defer tc.park(func() bool {
			for _, c := range children {
				if !isClosed(c.done) {
					return false
				}
			}
			return true
		})()
	}
	for _, c := range children {
		<-c.done
	}
}

// nextEnded is the next child to end, nil when `signal` comes first.
func nextEnded(fb *Fiber, ended chan *child, signal <-chan struct{}) *child {
	if tc := parking(fb); tc != nil {
		defer tc.park(func() bool { return len(ended) > 0 || isClosed(signal) })()
	}
	select {
	case c := <-ended:
		return c
	case <-signal:
		return nil
	}
}

// firstClosed is the index of the first of the channels, which are only ever
// closed, to close.
func firstClosed(fb *Fiber, a, b, c <-chan struct{}) int {
	if tc := parking(fb); tc != nil {
		defer tc.park(func() bool { return isClosed(a) || isClosed(b) || isClosed(c) })()
	}
	select {
	case <-a:
		return 0
	case <-b:
		return 1
	case <-c:
		return 2
	}
}

func (c *child) result() Value {
	if c.cause != nil {
		panic(&Failure{c.cause})
	}
	return c.value
}

func (c *child) exit() *Exit { return &Exit{c.value, c.cause} }

// Supervised is the `Failure` a supervisor sees: the cause of a child, and
// whether its owner's closing interrupted it.
type Supervised struct {
	cause    *Cause
	shutdown bool
}

// FailurePrimary is the first typed error of a failure without defects.
func FailurePrimary(f Value) Value {
	c := f.(*Supervised).cause
	if c.hasRealDie() || unwinds(c) {
		return None
	}
	for _, r := range c.reasons() {
		if r.kind == causeFail {
			return Some(r.err)
		}
	}
	return None
}

// FiberSpawn is `Fiber.spawn owner supervisor task`: runs `task` as a child
// of `owner`. A failure of the child, its interruption by a closing owner
// included, goes to `supervisor`; a failure of the supervisor goes to the
// root reporter.
func FiberSpawn(fb *Fiber, owner, supervisor, task Value) Value {
	o := owner.(*Owner)
	o.mu.Lock()
	defer o.mu.Unlock()
	if !o.open {
		if tracing && o.trace != 0 {
			traceEvent("refuse", "o", o.trace)
		}
		panic(Defect{"Error: the owner is closing: it admits no new children"})
	}
	o.hadChild = true
	o.watchers.Add(1)
	watcher := *fb
	watcher.state, watcher.owner, watcher.candidate = newState(), o, o
	watcher.state.mask = 1
	var c *child
	traced := tracing && o.trace != 0
	// it reaches its first wait whatever happens, so the cleanup of what it was given is in place by then
	state := newState()
	state.firstTurn = true
	c = forkAs(state, WithOwnerEvidence(fb, o), o, task, func(c *child) {
		defer o.watchers.Done()
		o.mu.Lock()
		if traced {
			// under the lock, so after the spawn's own event
			id := traceChild(c)
			traceEvent("end", "o", o.trace, "f", id, "x", traceExit(c.cause))
			defer traceEvent("watched", "o", o.trace, "f", id)
		}
		delete(o.children, c)
		shutdown := !o.open && !c.cause.has(causeFail) && !c.cause.has(causeDie)
		o.mu.Unlock()
		if c.cause == nil {
			return
		}
		if traced {
			traceEvent("sup", "o", o.trace, "f", traceChild(c))
		}
		_, failed := catch(func() Value { return Run(&watcher, Apply(&watcher, supervisor, &Supervised{c.cause, shutdown})) })
		if failed != nil {
			o.report(failed)
		}
	})
	if o.children == nil {
		o.children = map[*child]struct{}{}
	}
	o.children[c] = struct{}{}
	if traced {
		traceEvent("spawn", "o", o.trace, "f", traceChild(c))
	}
	return c
}

// FiberJoin is the result of a child, or its failure with the original cause.
func FiberJoin(fb *Fiber, f Value) Value {
	c := f.(*child)
	wait(fb, c.done)
	return c.result()
}

// FiberInterrupt interrupts a child and awaits its end.
func FiberInterrupt(fb *Fiber, f Value) Value {
	stop(fb, f.(*child))
	return Unit
}

// all runs the tasks concurrently, at most `limit` at a time when it is
// positive: their results in order, or the first failure, the others
// interrupted and awaited.
func all(fb *Fiber, tasks []Value, limit int) []Value {
	var permits chan struct{}
	if limit > 0 {
		permits = make(chan struct{}, limit)
	}
	ended := make(chan *child, len(tasks))
	children := make([]*child, len(tasks))
	if len(tasks) > 0 { // no task, no wait: nothing would release the hold
		holdForks(fb.state)
	}
	for i, t := range tasks {
		if permits != nil {
			task := t
			t = Eff(func(fb *Fiber) Value {
				takePermit(fb, permits)
				defer func() { <-permits }()
				return Run(fb, task)
			})
		}
		children[i] = fork(fb, fb.owner, t, func(c *child) { ended <- c })
	}
	signal := signalOf(fb)
	for pending := len(tasks); pending > 0; pending-- {
		c := nextEnded(fb, ended, signal)
		if c == nil {
			stop(fb, children...)
			panic(fb.state.stopped())
		}
		if c.cause == nil {
			continue
		}
		// the others are interrupted, and what they fail with besides that
		// interruption joins the first failure
		failed := c.cause
		for _, other := range children {
			other.state.interrupt(fb.state.id)
		}
		for pending--; pending > 0; pending-- {
			if rest := withoutInterrupts(nextEnded(fb, ended, nil).cause); rest != nil {
				failed = Sequential(failed, rest).electDefects() // joined, its defects elected
			}
		}
		panic(&Failure{failed})
	}
	out := make([]Value, len(tasks))
	for i, c := range children {
		out[i] = c.value
	}
	return out
}

// takePermit takes one of the permits, or fails with the fiber's interruption.
func takePermit(fb *Fiber, permits chan struct{}) {
	signal := fb.state.signalChan()
	if tc := parking(fb); tc != nil {
		defer tc.park(func() bool { return len(permits) < cap(permits) || isClosed(signal) })()
	}
	select {
	case permits <- struct{}{}:
	case <-signal:
		panic(fb.state.stopped())
	}
}

// ParallelPair is `parallel a b`: both results, or the first failure.
func ParallelPair(fb *Fiber, a, b Value) Value { return all(fb, []Value{a, b}, 0) }

// ParallelAll is `parallel_all limit tasks`: at most `limit` at a time.
func ParallelAll(fb *Fiber, limit, tasks Value) Value {
	n := limit.(int32)
	if n <= 0 {
		panic(Defect{"RangeError: parallel_all needs a positive finite integer limit, not " + strconv.Itoa(int(n))})
	}
	return all(fb, List(tasks), int(n))
}

// ParallelResults is each branch's typed failure as an `Err`; a defect or
// an interruption still stops the group.
func ParallelResults(fb *Fiber, tasks Value) Value {
	in := List(tasks)
	wrapped := make([]Value, len(in))
	for i, t := range in {
		wrapped[i] = Eff(func(fb *Fiber) Value {
			v, c := caught(fb, func() Value { return Run(fb, t) })
			if c == nil {
				return Ok(v)
			}
			if !c.hasRealDie() && !unwinds(c) {
				for _, r := range c.reasons() {
					if r.kind == causeFail {
						return Err(r.err)
					}
				}
			}
			panic(&Failure{cleanCause(c)})
		})
	}
	return all(fb, wrapped, 0)
}

// race runs both tasks: the first to end wins, or with `success` the first
// to succeed, both failures when neither does. The loser is interrupted
// and awaited.
func race(fb *Fiber, a, b Value, success bool) Value {
	ended := make(chan *child, 2)
	holdForks(fb.state)
	children := []*child{
		fork(fb, fb.owner, a, func(c *child) { ended <- c }),
		fork(fb, fb.owner, b, func(c *child) { ended <- c }),
	}
	var failed *Cause
	signal := signalOf(fb)
	for range children {
		c := nextEnded(fb, ended, signal)
		if c == nil {
			stop(fb, children...)
			panic(fb.state.stopped())
		}
		if c.cause == nil || !success {
			stop(fb, children...)
			return c.result()
		}
		failed = concat(failed, c.cause)
	}
	panic(&Failure{failed.electDefects()}) // every branch failed
}

func RaceSuccess(fb *Fiber, a, b Value) Value { return race(fb, a, b, true) }
func RaceFirst(fb *Fiber, a, b Value) Value   { return race(fb, a, b, false) }

func EffectNever(fb *Fiber) Value {
	wait(fb, nil)
	return Unit
}

func EffectYieldNow(fb *Fiber) Value {
	suspended(fb.state)
	runtime.Gosched()
	Check(fb)
	return Unit
}

// EffectInterrupt fails with the fiber's own interruption: a recovery
// handles it, the fiber goes on.
func EffectInterrupt(fb *Fiber) Value {
	panic(&Failure{&Cause{kind: causeInterrupt, fiber: fb.state.id}})
}

func Uninterruptible(fb *Fiber, task Value) Value {
	v := uninterruptible(fb, task)
	// a request that came in while masked interrupts as the mask ends
	Check(fb)
	return v
}

// uninterruptible runs `task` masked, leaving a pending interruption to the
// next checkpoint.
func uninterruptible(fb *Fiber, task Value) Value {
	return masked(fb, fb.state.mask+1, func() Value { return Run(fb, task) })
}

func Interruptible(fb *Fiber, task Value) Value {
	return masked(fb, 0, func() Value { return Run(fb, task) })
}

// regionMask runs `f restore` with interruptibility `mask`; `restore` gives
// a task the interruptibility around the call.
func regionMask(fb *Fiber, mask int, f Value) Value {
	outer := fb.state.mask
	restore := Fn(func(fb *Fiber, task Value) Value {
		return Eff(func(fb *Fiber) Value { return masked(fb, outer, func() Value { return Run(fb, task) }) })
	})
	v := masked(fb, mask, func() Value { return Run(fb, Apply(fb, f, restore)) })
	Check(fb)
	return v
}

func UninterruptibleMask(fb *Fiber, f Value) Value { return regionMask(fb, fb.state.mask+1, f) }
func InterruptibleMask(fb *Fiber, f Value) Value   { return regionMask(fb, 0, f) }

// EffectEnsuring runs `finalizer`, uninterruptibly, however `task` ends.
func EffectEnsuring(fb *Fiber, finalizer, task Value) Value {
	v, c := catch(func() Value { return Run(fb, task) })
	f := cleanupAfter(fb, c, func() Value { return uninterruptible(fb, finalizer) })
	if c = finalized(c, f); c != nil {
		panic(&Failure{c})
	}
	return v
}
