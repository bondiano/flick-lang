package flickrt

import (
	"context"
	"sync"
	"sync/atomic"
)

// A Fiber is what effectful code runs in: the generated code threads it
// through every effectful call. Its derivations (another environment of
// services, another owner) share the fiber's state.
type Fiber struct {
	state     *fiberState
	env       *env   // the services provided, by key
	owner     *Owner // the innermost scope's
	candidate Value  // inert lexical owner evidence, independent of owner
}

// An env is the services and fiber-local settings in effect, innermost
// first; a derived fiber adds to it without copying.
type env struct {
	key     string
	v       Value
	next    *env
	partial bool // a handler's arms, not a complete service implementation
	root    bool // the live Host.* services, built on first lookup
}

func (e *env) get(key string) (Value, bool) {
	for ; e != nil; e = e.next {
		if e.root {
			if r := hostRecord(key); r != nil {
				return r, true
			}
			continue
		}
		if e.key == key {
			return e.v, true
		}
	}
	return nil, false
}

func (e *env) with(key string, v Value) *env { return &env{key: key, v: v, next: e} }

func (e *env) withHandler(key string, arms *Record) *env {
	return &env{key: key, v: arms, next: e, partial: true}
}

const clockKey = "$clock"

// fiberClock is implemented by a test clock so fiber and concurrency operations
// count running and parked fibers without linking the test clock into every program.
type fiberClock interface {
	park(ready func() bool) func()
	addRunning(delta int64)
}

// testClocks counts the test clocks in use: with none, a blocking wait only
// flushes stdout.
var testClocks atomic.Int64

// counted is the test clock a fiber forked by `fb` runs under, which counts
// it as running until it ends.
func counted(fb *Fiber) fiberClock {
	if testClocks.Load() == 0 {
		return nil
	}
	if v, ok := fb.env.get(clockKey); ok {
		c, _ := v.(fiberClock)
		return c
	}
	return nil
}

type fiberState struct {
	id          int64
	requested   atomic.Bool
	by          atomic.Int64 // the fiber that asked for the interruption
	cancelArmed atomic.Bool
	sigMu       sync.Mutex
	signal      chan struct{}          // lazily allocated on first blocking wait; closed when interruption is asked for
	cancelCtx   context.Context        // external cancellation source (e.g. HTTP request context), if any
	cancelStop  func() bool            // stops AfterFunc on cancelCtx once armed
	firstTurn   bool                   // it has not waited yet: an interruption is held until then (FiberSpawn); its goroutine writes it, under sigMu
	held        bool                   // an interruption is held, under sigMu
	mask        int                    // depth of uninterruptible regions; only the fiber's goroutine touches it
	checks      uint32                 // checkpoints run on this fiber's goroutine
	clock       fiberClock             // the test clock that counts the fiber as running, if any
	cohort      *cohort                // a forked fiber's until it first suspends (startup.go)
	forks       atomic.Pointer[cohort] // the cohort its forks join until it suspends (startup.go)
	coro        *coroutine             // the body of a `control` handler the fiber runs now, if any (handle.go)
	cut         uint64                 // the newest handler a cleanup off the normal path cuts off (handle.go)
	ops         opCache                // the implementations its operations found last (service.go)
	str         stringCache            // the last strings its UTF-16 operations indexed (string_cursor.go)
	site        string                 // in a traced run, the site of what it acquires (trace.go)
}

var fibers atomic.Int64

func newState() *fiberState {
	return &fiberState{id: fibers.Add(1)}
}

// interrupt asks the fiber to stop at its next checkpoint.
func (s *fiberState) interrupt(by int64) {
	if s.requested.Load() {
		return
	}
	s.sigMu.Lock()
	defer s.sigMu.Unlock()
	if s.held {
		return
	}
	if s.firstTurn {
		s.held = true
		s.by.Store(by)
		return
	}
	s.request(by)
}

// request makes the fiber see the interruption; the caller holds sigMu.
func (s *fiberState) request(by int64) {
	if s.requested.Load() {
		return
	}
	s.by.Store(by)
	s.requested.Store(true)
	if s.signal != nil {
		close(s.signal)
	}
}

// endFirstTurn lets an interruption held until now reach the fiber, which
// calls it on its own goroutine.
func (s *fiberState) endFirstTurn() {
	s.sigMu.Lock()
	defer s.sigMu.Unlock()
	s.firstTurn = false
	if s.held {
		s.held = false
		s.request(s.by.Load())
	}
}

// isRequested reports whether an interruption has been requested on `s`,
// observing a lazily attached external context without allocating.
func (s *fiberState) isRequested() bool {
	if s.requested.Load() {
		return true
	}
	if s.cancelCtx != nil && s.cancelCtx.Err() != nil {
		s.interrupt(0)
		return true
	}
	return false
}

// signalChan returns the channel closed when `s` is asked to stop, lazily
// creating the channel and arming cancellation observation on `cancelCtx`.
func (s *fiberState) signalChan() <-chan struct{} {
	if s.requested.Load() {
		return closedChannel()
	}
	s.sigMu.Lock()
	if s.requested.Load() {
		s.sigMu.Unlock()
		return closedChannel()
	}
	if s.cancelCtx != nil && s.cancelStop == nil {
		if s.cancelCtx.Err() != nil {
			s.request(0)
			s.sigMu.Unlock()
			return closedChannel()
		}
		s.cancelStop = context.AfterFunc(s.cancelCtx, func() { s.interrupt(0) })
		s.cancelArmed.Store(true)
	}
	if s.signal == nil {
		s.signal = make(chan struct{})
	}
	ch := s.signal
	s.sigMu.Unlock()
	return ch
}

// detachCancel unregisters any lazily armed external cancellation callback.
func (s *fiberState) detachCancel() {
	if !s.cancelArmed.Load() {
		s.cancelCtx = nil
		return
	}
	s.sigMu.Lock()
	stop := s.cancelStop
	s.cancelStop = nil
	s.cancelCtx = nil
	s.sigMu.Unlock()
	if stop != nil {
		stop()
	}
}

func (s *fiberState) stopped() *Failure {
	return &Failure{&Cause{kind: causeInterrupt, fiber: s.by.Load()}}
}

// Eff is a task: a computation run each time it is awaited, in the fiber
// that awaits it.
type Eff func(*Fiber) Value

// Check is an interruption checkpoint: an interruptible fiber asked to stop
// fails with the interruption.
func Check(fb *Fiber) {
	if stressing {
		stress()
	}
	s := fb.state
	if s.checks < 1024 {
		s.checks++
		if s.checks == 1024 {
			armSignals()
			if s.firstTurn { // it runs long without a wait
				s.endFirstTurn()
			}
		}
	}
	if s.isRequested() && s.mask == 0 {
		panic(s.stopped())
	}
}

// Run runs a task in a fiber, after a checkpoint; under unified effects a
// pure callback may return its value directly instead of an Eff thunk.
func Run(fb *Fiber, task Value) Value {
	Check(fb)
	if eff, ok := task.(Eff); ok {
		return eff(fb)
	}
	return task
}

// wait blocks until `ch` is closed, or fails with the fiber's interruption
// when it is interruptible.
func wait(fb *Fiber, ch <-chan struct{}) {
	if f := waitOrFailure(fb, ch); f != nil {
		panic(f)
	}
}

// waitOrFailure blocks until `ch` is closed or the fiber is interrupted,
// returning the interruption failure without a panic/recover round-trip.
func waitOrFailure(fb *Fiber, ch <-chan struct{}) *Failure {
	signal := signalOf(fb)
	if c := parking(fb); c != nil {
		defer c.park(func() bool { return isClosed(ch) || isClosed(signal) })()
	}
	select {
	case <-ch:
		return nil
	case <-signal:
		return fb.state.stopped()
	}
}

// signalOf is the channel closed when the fiber is asked to stop, nil
// while it is uninterruptible.
func signalOf(fb *Fiber) <-chan struct{} {
	if fb.state.mask > 0 {
		return nil
	}
	return fb.state.signalChan()
}

// isClosed is whether a channel that is only ever closed is.
func isClosed(ch <-chan struct{}) bool {
	select {
	case <-ch:
		return true
	default:
		return false
	}
}

// parking is called as a fiber blocks: it flushes stdout, and gives the
// test clock that counts the fiber, nil without one. Under one, the
// blocking wait is bracketed by `defer c.park(ready)()`, `ready` telling
// whether what it waits for has come; the closure is only made then.
func parking(fb *Fiber) fiberClock {
	armSignals()
	idle()
	suspended(fb.state)
	if testClocks.Load() == 0 {
		return nil
	}
	return fb.state.clock
}

// park is `parking` for a wait on I/O, which a test clock never waits for:
// call the function it gives when the wait ends.
func park(fb *Fiber, ready func() bool) func() {
	if c := parking(fb); c != nil {
		return c.park(ready)
	}
	return func() {}
}

// masked runs `f` with the fiber's interruptibility set by `mask`.
func masked(fb *Fiber, mask int, f func() Value) Value {
	saved := fb.state.mask
	fb.state.mask = mask
	defer func() { fb.state.mask = saved }()
	return f()
}

// rootFiber is the fiber `main` runs in.
func rootFiber() *Fiber { return &Fiber{state: newState()} }

// LocalStateContext supplies the synchronous calling convention inside a pure
// local-state block. Pure globals can enter without a caller; nested helpers
// share the caller's interruption and service context.
func LocalStateContext(fb *Fiber) *Fiber {
	if fb == nil {
		return rootFiber()
	}
	return fb
}

// LiftStage adapts a function of one stage where one of another is
// expected: effectful stages (Sync and Runtime) give a task, pure ones a
// value; `result`, when given, adapts what the function returns.
func LiftStage(fromEff, toEff bool, result func(Value) Value) func(Value) Value {
	return LiftStageParam(nil, fromEff, toEff, result)
}

// LiftStageParam adapts a function whose parameter also lifts contravariantly.
func LiftStageParam(param func(Value) Value, fromEff, toEff bool, result func(Value) Value) func(Value) Value {
	adaptArg := func(x Value) Value {
		if param != nil {
			return param(x)
		}
		return x
	}
	lifted := func(v Value) Value {
		if result != nil {
			return result(v)
		}
		return v
	}
	return func(f Value) Value {
		switch {
		case fromEff && toEff && (result != nil || param != nil):
			return DirectOp1(func(fb *Fiber, x Value) Value {
				x = adaptArg(x)
				if g, ok := f.(DirectOp1); ok {
					return lifted(g(fb, x))
				}
				return lifted(Run(fb, Apply(fb, f, x)))
			})
		case fromEff && toEff:
			if _, ok := f.(DirectOp1); ok {
				return f
			}
			return Fn(func(fb *Fiber, x Value) Value { return Apply(fb, f, x) })
		case toEff:
			return DirectOp1(func(fb *Fiber, x Value) Value { return lifted(Apply(fb, f, adaptArg(x))) })
		case fromEff:
			return Fn(func(fb *Fiber, x Value) Value {
				if fb == nil {
					fb = rootFiber()
				}
				x = adaptArg(x)
				if g, ok := f.(DirectOp1); ok {
					Check(fb)
					return lifted(g(fb, x))
				}
				return lifted(Run(fb, Apply(fb, f, x)))
			})
		}
		return Fn(func(fb *Fiber, x Value) Value { return lifted(Apply(fb, f, adaptArg(x))) })
	}
}

// LiftEff adapts the result of a task.
func LiftEff(inner func(Value) Value) func(Value) Value {
	return func(task Value) Value {
		return Eff(func(fb *Fiber) Value { return inner(Run(fb, task)) })
	}
}

// ReadOwnerEvidence reads the inert lexical candidate. Absence is Unit, not
// the default owner. Reading or transporting evidence never activates an owner.
func ReadOwnerEvidence(fb *Fiber) Value {
	if fb.candidate == nil {
		return Unit
	}
	return fb.candidate
}

// WithOwnerEvidence derives a fiber changing only its lexical candidate.
// In particular, closed owners can be transported without reopening them.
func WithOwnerEvidence(fb *Fiber, owner Value) *Fiber {
	// a traced run notes where a Flick call passed the evidence, in place:
	// a fiber that keeps its owner stays the same one
	if tracing {
		if site := traceCaller(); site != "" {
			fb.state.site = site
		}
	}
	// Opaque host evidence can be non-comparable. Only native owner tokens
	// and absence (nil internally, Unit at the value boundary) participate
	// in the context-preserving fast path.
	same := owner == nil && fb.candidate == nil
	if native, ok := owner.(*Owner); ok {
		same = fb.candidate == native
	}
	if _, ok := owner.(UnitType); ok {
		_, same = fb.candidate.(UnitType)
		same = same || fb.candidate == nil
	}
	if same {
		return fb
	}
	inner := *fb
	inner.candidate = owner
	return &inner
}
