package flickrt

import "sync"

// Lexical owners. Each `scope` has one: the fibers spawned into it, the
// foreign calls they left running, hooks that stop its fiber groups and
// the finalizers of what was acquired into it. Closing it is two-phase
// (docs/formal/runtime.md §3.3): admission of children ends, the hooks
// run, children are interrupted and each one awaited, supervisors
// included, the foreign calls end, and only then the finalizers run, last
// first, each seeing how the body ended; arena storage is retired after
// every finalizer, and their failures join the body's.
type Owner struct {
	mu   sync.Mutex
	open bool // admits children; finalizers are admitted until `finalizing`
	// finalizing is set when the finalizers start: one added later runs at once, seeing `exit`
	finalizing bool
	exit       *Cause
	children   map[*child]struct{}
	hadChild   bool // true once FiberSpawn has registered a child/watcher on this owner
	watchers   sync.WaitGroup
	pending    []<-chan struct{} // foreign calls still running after an interruption
	hooks      []closingHook
	finalizers []finalizer
	defects    *defects // where failures of supervisors go; the root's when nil
	trace      int64    // its id in the trace; 0 when it is not traced (trace.go)
	fins       int64    // the finalizers added through Flick so far, for the trace
	calls      []int64  // the trace ids of `pending`, when traced

	// Arena storage is not on the ordinary LIFO finalizer stack.
	arenas       []scopeStorage
	arenasClosed bool
}

// scopeStorage is what an owner retires after its finalizers: an arena, or
// the slots it holds of a pool.
type scopeStorage interface{ close() }

// defects collects failures of supervisors: the root's fail the program,
// a test's fail the test.
type defects struct {
	mu     sync.Mutex
	causes []*Cause
}

var rootDefects = &defects{}

func (d *defects) add(c *Cause) {
	d.mu.Lock()
	d.causes = append(d.causes, c)
	d.mu.Unlock()
}

func (d *defects) all() *Cause {
	d.mu.Lock()
	defer d.mu.Unlock()
	var out *Cause
	for _, c := range d.causes {
		out = Sequential(out, c)
	}
	return out
}

// report sends the failure of a supervisor to the owner's root.
func (o *Owner) report(c *Cause) {
	if o == nil || o.defects == nil {
		rootDefects.add(c)
		return
	}
	o.defects.add(c)
}

// track makes the owner wait, before it releases resources, for a foreign
// call that ends when `done` is closed.
func (o *Owner) track(done <-chan struct{}) {
	armSignals()
	o.mu.Lock()
	o.pending = append(o.pending, done)
	if tracing && o.trace != 0 {
		o.calls = append(o.calls, traceID())
		traceEvent("track", "o", o.trace, "t", o.calls[len(o.calls)-1])
	}
	o.mu.Unlock()
}

// settle waits for the foreign calls still running, and those they leave.
func (o *Owner) settle() {
	for {
		o.mu.Lock()
		pending, calls := o.pending, o.calls
		o.pending, o.calls = nil, nil
		o.mu.Unlock()
		if len(pending) == 0 {
			return
		}
		for i, done := range pending {
			<-done
			if i < len(calls) {
				traceEvent("settle", "o", o.trace, "t", calls[i])
			}
		}
	}
}

// A hook the owner runs when it closes, and its id in the trace: 0 when it is
// not traced.
type closingHook struct {
	run   func(fb *Fiber)
	trace int64
}

// A finalizer runs in the closing fiber, with the services of the fiber
// that added it.
type finalizer struct {
	added *Fiber
	run   func(fb *Fiber, exit *Cause) Value
	owner *Owner // and its place among the owner's: traced when set
	place int64
}

func newOwner() *Owner { return &Owner{open: true} }

func (o *Owner) closeArenas() {
	o.mu.Lock()
	o.arenasClosed = true
	arenas := o.arenas
	o.arenas = nil
	o.mu.Unlock()
	// A pool lease registers after its own arena. Reclaim it while the block is live.
	for i := len(arenas) - 1; i >= 0; i-- {
		arenas[i].close()
	}
}

// catch is the result of `f`, or the cause it failed with.
func catch(f func() Value) (out Value, cause *Cause) {
	defer func() {
		if r := recover(); r != nil {
			cause = causeOf(r)
		}
	}()
	return f(), nil
}

// add runs `finalizer` in `fb` when the owner closes, or at once when its
// finalizers have started. A child still running while the owner closes
// adds to the stack, released after it ended.
func (o *Owner) add(fb *Fiber, run func(fb *Fiber, exit *Cause) Value) {
	o.addTraced(fb, run, "")
}

// addTraced is [Owner.add] that writes the finalizer to the trace when
// `api`, the binding that adds it, is one Flick calls, as the JS runtime
// sees them; with the site of the acquisition when it is known.
func (o *Owner) addTraced(fb *Fiber, run func(fb *Fiber, exit *Cause) Value, api string) {
	armSignals()
	f := finalizer{added: fb, run: run}
	o.mu.Lock()
	if api != "" && tracing && o.trace != 0 {
		o.fins++
		f.owner, f.place = o, o.fins
		event := "fin"
		if o.finalizing {
			event = "now"
		}
		if site := traceSite(fb); site != "" {
			traceEvent(event, "o", o.trace, "i", f.place, "api", api, "at", site)
		} else {
			traceEvent(event, "o", o.trace, "i", f.place, "api", api)
		}
	}
	if !o.finalizing {
		o.finalizers = append(o.finalizers, f)
		o.mu.Unlock()
		return
	}
	exit := o.exit
	o.mu.Unlock()
	if cause := f.call(fb, exit); cause != nil {
		panic(&Failure{cause})
	}
}

// addIfOpen is [Owner.add] only while the owner admits finalizers, `then`
// running with it still admitting them; whether it did.
func (o *Owner) addIfOpen(fb *Fiber, run func(fb *Fiber, exit *Cause) Value, then func()) bool {
	armSignals()
	o.mu.Lock()
	defer o.mu.Unlock()
	if o.finalizing {
		return false
	}
	then()
	o.finalizers = append(o.finalizers, finalizer{added: fb, run: run})
	return true
}

func (f finalizer) call(closer *Fiber, exit *Cause) *Cause {
	if f.owner != nil {
		traceEvent("run", "o", f.owner.trace, "i", f.place)
	}
	fb := *f.added
	fb.state = closer.state
	_, cause := catch(func() Value { return masked(&fb, closer.state.mask+1, func() Value { return f.run(&fb, exit) }) })
	return cause
}

// close closes the owner, uninterruptibly, after its body ended with `exit`
// (nil on success): the cause the region ends with, the body's joined with
// its finalizers'.
func (o *Owner) close(fb *Fiber, exit *Cause) *Cause {
	return finalized(exit, o.closeFinalizers(fb, exit))
}

// onClose adds a hook the owner runs when it begins to close, before it
// interrupts its children; at once when its finalizers have started.
func (o *Owner) onClose(fb *Fiber, hook func(fb *Fiber)) {
	armSignals()
	o.mu.Lock()
	if !o.finalizing {
		added := closingHook{run: hook}
		if tracing && o.trace != 0 {
			added.trace = traceID()
			traceEvent("hook", "o", o.trace, "h", added.trace)
		}
		o.hooks = append(o.hooks, added)
		o.mu.Unlock()
		return
	}
	o.mu.Unlock()
	hook(fb)
}

// runHooks runs the hooks added so far, and those they add, uninterruptibly,
// and gives `cause` with their failures.
// It returns with `o.mu` held and no hook left, so what the caller does before
// it unlocks comes before any other hook.
func (o *Owner) runHooks(fb *Fiber, cause *Cause) *Cause {
	for {
		o.mu.Lock()
		hooks := o.hooks
		o.hooks = nil
		if len(hooks) == 0 {
			return cause
		}
		o.mu.Unlock()
		for _, hook := range hooks {
			if hook.trace != 0 {
				traceEvent("hooked", "o", o.trace, "h", hook.trace)
			}
			_, c := catch(func() Value { return masked(fb, fb.state.mask+1, func() Value { hook.run(fb); return Unit }) })
			cause = Sequential(cause, c)
		}
	}
}

// closeFinalizers closes the owner with the exit its finalizers observe:
// the cause they fail with, without the body's.
func (o *Owner) closeFinalizers(fb *Fiber, exit *Cause) (cause *Cause) {
	o.mu.Lock()
	if !o.hadChild && len(o.hooks) == 0 && len(o.children) == 0 && len(o.pending) == 0 &&
		len(o.finalizers) == 0 && len(o.arenas) == 0 && (!tracing || o.trace == 0) {
		o.open = false
		o.finalizing, o.exit = true, exit
		o.arenasClosed = true
		o.mu.Unlock()
		suspended(fb.state)
		return nil
	}
	o.open = false
	o.tracePhase("C0")
	o.mu.Unlock()
	o.tracePhase("C1")
	cause = o.runHooks(fb, cause)
	children := make([]*child, 0, len(o.children))
	for c := range o.children {
		children = append(children, c)
	}
	// traced under the lock a child ends under, so a child that ends meanwhile
	// is either not taken or ends after its interrupt
	o.tracePhase("C2")
	if tracing && o.trace != 0 {
		for _, c := range children {
			traceEvent("interrupt", "o", o.trace, "f", traceChild(c))
		}
	}
	o.mu.Unlock()
	for _, c := range children {
		c.state.interrupt(fb.state.id)
	}
	suspended(fb.state)
	o.watchers.Wait()
	o.tracePhase("C3")
	// a supervisor may have made a fiber group while the children ended, a
	// settling foreign call may add a hook, and a hook may leave a call: repeat
	// until neither (`docs/formal/runtime.md#a-hook-added-during-c4-does-not-run`)
	for {
		cause = o.runHooks(fb, cause)
		if len(o.pending) == 0 {
			break // still locked: a hook added from now on runs at once
		}
		o.mu.Unlock()
		o.settle()
	}
	o.tracePhase("C4")
	o.finalizing, o.exit = true, exit
	o.tracePhase("C5")
	finalizers := o.finalizers
	o.finalizers = nil
	o.mu.Unlock()
	var released *Cause
	for i := len(finalizers) - 1; i >= 0; i-- {
		released = concat(released, finalizers[i].call(fb, exit))
	}
	o.closeArenas()
	o.tracePhase("C6")
	return Sequential(cause, released)
}

// owned runs `body` in a fiber whose owner is a fresh one, then closes it.
func owned(fb *Fiber, body func(fb *Fiber, owner *Owner) Value) Value {
	return ownedWith(fb, (*Owner).close, body)
}

// ownedAs is [owned] for an owner the trace names by `kind`: a request or a
// launched layer, which no lexical region opens.
func ownedAs(fb *Fiber, kind string, body func(fb *Fiber, owner *Owner) Value) Value {
	parent := fb.owner
	return owned(fb, func(fb *Fiber, owner *Owner) Value {
		if tracing {
			traceOpen(owner, parent, kind)
		}
		return body(fb, owner)
	})
}

// region is `owned` for a lexical region of Flick (`scope`, `provide`,
// `main`): its owner's close joins the body's cause and the finalizers'
// with `Cause.combine`, as owner.ts does, electing no defect.
func region(fb *Fiber, body func(fb *Fiber, owner *Owner) Value) Value {
	return ownedWith(fb, func(o *Owner, fb *Fiber, exit *Cause) *Cause {
		cause := Sequential(exit, o.closeFinalizers(fb, exit))
		// (Unmask): the close ran masked, and a request that came in during it
		// is delivered on leaving it, at depth zero
		if s := fb.state; s.isRequested() && s.mask == 0 && !causeInterrupted(cause) {
			cause = Sequential(cause, s.stopped().Cause)
		}
		return cause
	}, body)
}

func ownedWith(fb *Fiber, close func(*Owner, *Fiber, *Cause) *Cause, body func(fb *Fiber, owner *Owner) Value) Value {
	owner := newOwner()
	if fb.owner != nil {
		owner.defects = fb.owner.defects
	}
	inner := *fb
	inner.owner = owner
	out, cause := catch(func() Value { return body(&inner, owner) })
	if cause = close(owner, fb, cause); cause != nil {
		panic(&Failure{cause})
	}
	return out
}

// Scope is `scope [s] { body }`: `body` receives the owner `s` and the one
// around it.
func Scope(fb *Fiber, body func(fb *Fiber, owner, outer Value) Value) Value {
	return region(fb, func(inner *Fiber, owner *Owner) Value {
		if tracing {
			traceOpen(owner, fb.owner, "scope")
		}
		return body(inner, owner, fb.owner)
	})
}

// ScopeRun is `Scope.run f`, which `scope s { body }` stands for.
func ScopeRun(fb *Fiber, f Value) Value {
	return Scope(fb, func(inner *Fiber, owner, _ Value) Value {
		inner = WithOwnerEvidence(inner, owner)
		return Run(inner, Apply(inner, f, owner))
	})
}

// ScopeCurrent is `Scope.current ()`: the owner around, which a nested
// `scope` may acquire into.
func ScopeCurrent(fb *Fiber, _ Value) Value { return fb.owner }

// Within is `fb` acquiring into `owner`, an outer region's, not the
// innermost one's.
func Within(fb *Fiber, owner Value) *Fiber {
	if fb.owner == owner.(*Owner) {
		return fb
	}
	inner := *fb
	inner.owner = owner.(*Owner)
	return &inner
}

// AcquireRelease is a resource released when the owner of the call closes.
func AcquireRelease(fb *Fiber, acquire, release Value) Value {
	v := masked(fb, fb.state.mask+1, func() Value { return Run(fb, acquire) })
	fb.owner.addTraced(fb, func(fb *Fiber, _ *Cause) Value { return Run(fb, Apply(fb, release, v)) }, "acquire_release")
	return v
}

// Bracket runs `use` and then `release`, even when `use` fails.
func Bracket(fb *Fiber, acquire, use, release Value) Value {
	inside := fb.state.mask
	v := masked(fb, inside+1, func() Value { return Run(fb, acquire) })
	out, cause := catch(func() Value { return Run(fb, Apply(fb, use, v)) })
	released := cleanupAfter(fb, cause, func() Value {
		return masked(fb, inside+1, func() Value { return Run(fb, Apply(fb, release, v)) })
	})
	if cause = finalized(cause, released); cause != nil { // then the failure of the release
		panic(&Failure{cause})
	}
	return out
}

// AddFinalizer is `Scope.add_finalizer`: `finalizer` runs when the
// innermost owner closes.
func AddFinalizer(fb *Fiber, finalizer Value) Value {
	fb.owner.addTraced(fb, func(fb *Fiber, _ *Cause) Value { return Run(fb, finalizer) }, "add_finalizer")
	return Unit
}

// AddFinalizerExit is `Scope.add_finalizer_exit`: the finalizer sees the
// cause of a failure.
func AddFinalizerExit(fb *Fiber, finalizer Value) Value {
	fb.owner.addTraced(fb, func(fb *Fiber, exit *Cause) Value {
		var o Value = None
		if exit != nil {
			o = Some(exit)
		}
		return Run(fb, Apply(fb, finalizer, o))
	}, "add_finalizer_exit")
	return Unit
}

// AddClose is what `Resource.own` adds: the finalizer sees how the body of
// the owner ended, as an `Exit` whose value it cannot read.
func AddClose(fb *Fiber, finalizer Value) Value {
	fb.owner.addTraced(fb, func(fb *Fiber, exit *Cause) Value {
		return Run(fb, Apply(fb, finalizer, &Exit{value: Unit, cause: exit}))
	}, "add_close")
	return Unit
}
