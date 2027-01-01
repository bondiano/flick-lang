package flickrt

import (
	"runtime"
	"sync/atomic"
	"testing"
	"time"
)

// A hook a supervisor adds while its owner closes still runs before the
// finalizers (docs/formal/runtime.md §3.3, C1).
func TestAHookAddedWhileClosingRuns(t *testing.T) {
	var order []string
	Run(rootFiber(), Eff(func(fb *Fiber) Value {
		return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
			o := owner.(*Owner)
			o.add(fb, func(*Fiber, *Cause) Value { order = append(order, "finalizer"); return Unit })
			supervisor := Fn(func(fb *Fiber, _ Value) Value {
				o.onClose(fb, func(*Fiber) { order = append(order, "hook") })
				return Unit
			})
			return FiberSpawn(fb, owner, supervisor, Eff(func(fb *Fiber) Value { wait(fb, make(chan struct{})); return Unit }))
		})
	}))
	if len(order) != 2 || order[0] != "hook" || order[1] != "finalizer" {
		t.Errorf("the hook runs, before the finalizers: %v", order)
	}
}

// A hook added while the foreign calls settle (C4) still runs before the
// finalizers (`docs/formal/runtime.md#a-hook-added-during-c4-does-not-run`).
func TestAHookAddedWhileCallsSettleRuns(t *testing.T) {
	var order []string
	Run(rootFiber(), Eff(func(fb *Fiber) Value {
		return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
			o := owner.(*Owner)
			o.add(fb, func(*Fiber, *Cause) Value { order = append(order, "finalizer"); return Unit })
			done := make(chan struct{})
			o.track(done)
			go func() {
				// the closing takes the call when it settles, after the hooks of C3
				for {
					o.mu.Lock()
					taken := len(o.pending) == 0
					o.mu.Unlock()
					if taken {
						break
					}
					runtime.Gosched()
				}
				o.onClose(fb, func(*Fiber) { order = append(order, "hook") })
				close(done)
			}()
			return Unit
		})
	}))
	if len(order) != 2 || order[0] != "hook" || order[1] != "finalizer" {
		t.Errorf("the hook runs, before the finalizers: %v", order)
	}
}

// A call that starts after the last one settled, while the close looks at what
// is left, is waited for like any other (docs/formal/runtime.md §3.3, C4).
func TestACallThatStartsAsTheLastOneSettlesIsAwaited(t *testing.T) {
	// on one processor each close waits for the spinning goroutines
	limit := time.Now().Add(5 * time.Second)
	for n := 0; n < 2000 && time.Now().Before(limit); n++ {
		var running atomic.Int64 // the calls that the owner tracked and that have not settled
		var early bool
		Run(rootFiber(), Eff(func(fb *Fiber) Value {
			return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
				o := owner.(*Owner)
				o.add(fb, func(*Fiber, *Cause) Value { early = running.Load() > 0; return Unit })
				awake := make(chan struct{}, 4)
				for range cap(awake) {
					go func() {
						for call := 0; ; call++ {
							done := make(chan struct{})
							o.mu.Lock()
							if o.finalizing {
								o.mu.Unlock()
								return
							}
							running.Add(1)
							o.pending = append(o.pending, done)
							o.mu.Unlock()
							if call == 0 {
								awake <- struct{}{}
							}
							running.Add(-1)
							close(done)
							for range (n + call) % 300 {
								_ = running.Load()
							}
						}
					}()
				}
				<-awake
				return Unit
			})
		}))
		if early {
			t.Fatalf("close %d: a finalizer ran before a call that the owner tracked had settled", n)
		}
	}
}

// A failing supervisor of an event listener reaches the owner's root.
func TestAFailingListenerSupervisorIsReported(t *testing.T) {
	broken := Fn(func(*Fiber, Value) Value { panic(Defect{"Error: broken"}) })
	owner := newOwner()
	owner.defects = &defects{}
	fb := &Fiber{state: newState(), owner: owner}
	l := EventsListen(fb, owner, 1, broken, Fn(func(*Fiber, Value) Value { return Succeed(Unit) })).(*listener)
	l.fail(&Cause{kind: causeDie, defect: "Error: handler"})
	owner.close(fb, nil)
	if owner.defects.all() == nil {
		t.Error("the supervisor's failure is reported")
	}
}

// A child interrupted before it ran reaches its first wait, so the cleanup it
// registers before that runs.
func TestAnInterruptedChildReachesItsFirstWait(t *testing.T) {
	for range 100 {
		closed := 0
		Run(rootFiber(), Eff(func(fb *Fiber) Value {
			return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
				ignore := Fn(func(*Fiber, Value) Value { return Unit })
				child := FiberSpawn(fb, owner, ignore, Eff(func(fb *Fiber) Value {
					return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
						owner.(*Owner).add(fb, func(*Fiber, *Cause) Value { closed++; return Unit })
						return EffectNever(fb)
					})
				}))
				return FiberInterrupt(fb, child)
			})
		}))
		if closed != 1 {
			t.Fatalf("the child's scope closed %d times", closed)
		}
	}
}

func TestAChildThatNeverWaitsIsInterrupted(t *testing.T) {
	Run(rootFiber(), Eff(func(fb *Fiber) Value {
		return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
			ignore := Fn(func(*Fiber, Value) Value { return Unit })
			return FiberInterrupt(fb, FiberSpawn(fb, owner, ignore, Eff(func(fb *Fiber) Value {
				for {
					Check(fb)
				}
			})))
		})
	}))
}
