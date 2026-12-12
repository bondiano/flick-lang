package flickrt

// Services and layers. A service is its key, `Module.S`; an operation looks
// its service up in the environment of the fiber it runs in.

import (
	"sync"
	"sync/atomic"
)

// Operation is `S.op`: a function of the operation's arguments up to its
// first effectful stage, whose task applies the implementation to them.
// Code reads it where it calls it, so each one is built once.
func Operation(key, name string, arity int) Value {
	id := operationId{key, name, arity}
	if op, ok := operations.Load(id); ok {
		return op
	}
	op, _ := operations.LoadOrStore(id, operation(key, name, arity, nil))
	return op
}

// OperationGiven is Operation of an operation with class constraints: its
// implementation takes dicts first. It is not cached, as a dictionary may be
// one the caller was given.
func OperationGiven(key, name string, arity int, dicts ...Value) Value {
	return operation(key, name, arity, dicts)
}

type operationId struct {
	key, name string
	arity     int
}

var operations sync.Map

// operation finds the innermost implementation with an arm for name. Only
// partial handlers forward a missing operation: a complete service still
// shadows the outer one, including when a malformed record lacks the field.
func (e *env) operation(key, name string) Value {
	for ; e != nil; e = e.next {
		if e.root {
			if impl := hostRecord(key); impl != nil {
				if v, ok := impl.Lookup(name); ok {
					return v
				}
			}
			continue
		}
		if e.key != key {
			continue
		}
		impl := e.v.(RecordView)
		if e.partial {
			if _, ok := impl.Lookup(name); !ok {
				continue
			}
		}
		return impl.Get(name)
	}
	panic(Defect{"Service not found: " + key})
}

// An Op is `S.op` as Perform runs it: a package variable of the code
// that applies it to all its arguments up to its first effectful stage.
type Op struct {
	key, name string
	slot      uint32 // its entry in an opCache
}

var opSlots atomic.Uint32

// NewOp is the Op of the operation `name` of the service `key`.
func NewOp(key, name string) *Op {
	return &Op{key: key, name: name, slot: (opSlots.Add(1) - 1) % uint32(len(opCache{}))}
}

// Perform0 is a 0-argument service operation run directly in `fb`.
func Perform0(fb *Fiber, op *Op) Value {
	Check(fb)
	f := fb.state.ops.find(fb.env, op)
	if g, ok := f.(Eff); ok {
		return g(fb)
	}
	return Run(fb, f)
}

// Perform1 is a 1-argument service operation run directly in `fb` without
// allocating a variadic argument slice or an intermediate Eff closure when
// backed by a DirectOp1.
func Perform1(fb *Fiber, op *Op, a0 Value) Value {
	Check(fb)
	f := fb.state.ops.find(fb.env, op)
	if g, ok := f.(DirectOp1); ok {
		return g(fb, a0)
	}
	return perform1Slow(fb, f, a0)
}

func perform1Slow(fb *Fiber, f, a0 Value) Value {
	return Run(fb, Apply(fb, f, a0))
}

// Perform2 is a 2-argument service operation run directly in `fb` without
// allocating a variadic argument slice or an intermediate Eff closure when
// backed by a DirectOp2 (or curried into a DirectOp1).
func Perform2(fb *Fiber, op *Op, a0, a1 Value) Value {
	Check(fb)
	f := fb.state.ops.find(fb.env, op)
	if g, ok := f.(DirectOp2); ok {
		return g(fb, a0, a1)
	}
	return perform2Slow(fb, f, a0, a1)
}

func perform2Slow(fb *Fiber, f, a0, a1 Value) Value {
	if g, ok := f.(Fn2); ok {
		return Run(fb, g(fb, a0, a1))
	}
	f1 := Apply(fb, f, a0)
	if g, ok := f1.(DirectOp1); ok {
		return g(fb, a1)
	}
	return Run(fb, Apply(fb, f1, a1))
}

// Perform is `S.op` applied to all its arguments up to its first effectful
// stage and run, as Run(fb, Apply(fb, Operation(…), args…)) is, without the
// function and the task Operation makes for each call.
func Perform(fb *Fiber, op *Op, args ...Value) Value {
	Check(fb)
	f := fb.state.ops.find(fb.env, op)
	return performArgs(fb, f, args)
}

func performArgs(fb *Fiber, f Value, args []Value) Value {
	switch len(args) {
	case 0:
		if g, ok := f.(Eff); ok {
			return g(fb)
		}
		return Run(fb, f)
	case 1:
		if g, ok := f.(DirectOp1); ok {
			return g(fb, args[0])
		}
		return Run(fb, Apply(fb, f, args[0]))
	case 2:
		if g, ok := f.(DirectOp2); ok {
			return g(fb, args[0], args[1])
		}
		return perform2Slow(fb, f, args[0], args[1])
	}
	for i := 0; i < len(args); i++ {
		rem := len(args) - i
		if rem == 2 {
			if g, ok := f.(DirectOp2); ok {
				return g(fb, args[i], args[i+1])
			}
		} else if rem == 1 {
			if g, ok := f.(DirectOp1); ok {
				return g(fb, args[i])
			}
		}
		f = Apply(fb, f, args[i])
	}
	return Run(fb, f)
}

// An opCache holds, by Op, the implementation an operation of the fiber
// found last and the environment it was found in. An environment is never
// changed once made, and the entry keeps it alive, so no other one is made
// at its address: the same environment finds the same implementation, and
// a `provide` or a handler, which make a new one, look it up again. Only
// the goroutine that runs the fiber touches it, as `mask`.
type opCache [4]struct {
	op   *Op
	env  *env
	impl Value
}

func (c *opCache) find(e *env, op *Op) Value {
	entry := &c[op.slot]
	if entry.op == op && entry.env == e {
		return entry.impl
	}
	return c.findMiss(e, op)
}

func (c *opCache) findMiss(e *env, op *Op) Value {
	impl := e.operation(op.key, op.name)
	entry := &c[op.slot]
	entry.op, entry.env, entry.impl = op, e, impl
	return impl
}

func operation(key, name string, arity int, dicts []Value) Value {
	call := func(args []Value) Value {
		return Eff(func(fb *Fiber) Value {
			f := fb.env.operation(key, name)
			if dicts != nil {
				f = Inst(fb, f, dicts...)
			}
			return performArgs(fb, f, args)
		})
	}
	var collect func(args []Value) Value
	collect = func(args []Value) Value {
		if len(args) == arity {
			return call(args)
		}
		return Fn(func(fb *Fiber, a Value) Value { return collect(append(args[:len(args):len(args)], a)) })
	}
	return collect(nil)
}
