package flickrt

import "sync/atomic"

// AtomicSlot backs a declared `atomic` record field on the Go target using
// hardware `sync/atomic` primitives. The enclosing storage map stores the
// `*AtomicSlot` once at allocation and never writes that map entry again, so
// concurrent goroutines read the map entry and execute lock-free atomics
// without data races.
type AtomicSlot struct {
	kind atomicKind
	b    atomic.Bool
	i32  atomic.Int32
	i64  atomic.Int64
	u32  atomic.Uint32
	u64  atomic.Uint64
	val  atomic.Value
}

type atomicKind uint8

const (
	atomicKindValue atomicKind = iota
	atomicKindBool
	atomicKindInt32
	atomicKindInt8
	atomicKindInt16
	atomicKindInt64
	atomicKindUInt8
	atomicKindUInt16
	atomicKindUInt32
	atomicKindUInt64
)

type atomicBox struct {
	v Value
}

// NewAtomicSlot allocates a synchronized slot initialized with v.
func NewAtomicSlot(v Value) *AtomicSlot {
	s := &AtomicSlot{}
	switch x := v.(type) {
	case bool:
		s.kind = atomicKindBool
		s.b.Store(x)
	case int32:
		s.kind = atomicKindInt32
		s.i32.Store(x)
	case int8:
		s.kind = atomicKindInt8
		s.i32.Store(int32(x))
	case int16:
		s.kind = atomicKindInt16
		s.i32.Store(int32(x))
	case int64:
		s.kind = atomicKindInt64
		s.i64.Store(x)
	case uint8:
		s.kind = atomicKindUInt8
		s.u32.Store(uint32(x))
	case uint16:
		s.kind = atomicKindUInt16
		s.u32.Store(uint32(x))
	case uint32:
		s.kind = atomicKindUInt32
		s.u32.Store(x)
	case uint64:
		s.kind = atomicKindUInt64
		s.u64.Store(x)
	default:
		s.kind = atomicKindValue
		s.val.Store(atomicBox{v: v})
	}
	return s
}

// AtomicSlotLoad reads an atomic slot (or returns non-slot values unchanged).
func AtomicSlotLoad(v Value) Value {
	if s, ok := v.(*AtomicSlot); ok {
		return s.Load()
	}
	return v
}

func atomicSlotOf(rec, label Value) *AtomicSlot {
	m := rec.(map[string]Value)
	return m[label.(string)].(*AtomicSlot)
}

func (s *AtomicSlot) Load() Value {
	switch s.kind {
	case atomicKindBool:
		return s.b.Load()
	case atomicKindInt32:
		return s.i32.Load()
	case atomicKindInt8:
		return int8(s.i32.Load())
	case atomicKindInt16:
		return int16(s.i32.Load())
	case atomicKindInt64:
		return s.i64.Load()
	case atomicKindUInt8:
		return uint8(s.u32.Load())
	case atomicKindUInt16:
		return uint16(s.u32.Load())
	case atomicKindUInt32:
		return s.u32.Load()
	case atomicKindUInt64:
		return s.u64.Load()
	default:
		return s.val.Load().(atomicBox).v
	}
}

func (s *AtomicSlot) Store(v Value) {
	switch s.kind {
	case atomicKindBool:
		s.b.Store(v.(bool))
	case atomicKindInt32:
		s.i32.Store(v.(int32))
	case atomicKindInt8:
		s.i32.Store(int32(v.(int8)))
	case atomicKindInt16:
		s.i32.Store(int32(v.(int16)))
	case atomicKindInt64:
		s.i64.Store(v.(int64))
	case atomicKindUInt8:
		s.u32.Store(uint32(v.(uint8)))
	case atomicKindUInt16:
		s.u32.Store(uint32(v.(uint16)))
	case atomicKindUInt32:
		s.u32.Store(v.(uint32))
	case atomicKindUInt64:
		s.u64.Store(v.(uint64))
	default:
		s.val.Store(atomicBox{v: v})
	}
}

func (s *AtomicSlot) Swap(v Value) Value {
	switch s.kind {
	case atomicKindBool:
		return s.b.Swap(v.(bool))
	case atomicKindInt32:
		return s.i32.Swap(v.(int32))
	case atomicKindInt8:
		return int8(s.i32.Swap(int32(v.(int8))))
	case atomicKindInt16:
		return int16(s.i32.Swap(int32(v.(int16))))
	case atomicKindInt64:
		return s.i64.Swap(v.(int64))
	case atomicKindUInt8:
		return uint8(s.u32.Swap(uint32(v.(uint8))))
	case atomicKindUInt16:
		return uint16(s.u32.Swap(uint32(v.(uint16))))
	case atomicKindUInt32:
		return s.u32.Swap(v.(uint32))
	case atomicKindUInt64:
		return s.u64.Swap(v.(uint64))
	default:
		return s.val.Swap(atomicBox{v: v}).(atomicBox).v
	}
}

func (s *AtomicSlot) FetchAdd(delta Value, negate bool) Value {
	switch s.kind {
	case atomicKindInt32:
		d := delta.(int32)
		if negate {
			d = -d
		}
		return s.i32.Add(d) - d
	case atomicKindInt8:
		d := delta.(int8)
		if negate {
			d = -d
		}
		for {
			old := s.i32.Load()
			next := int32(int8(old) + d)
			if s.i32.CompareAndSwap(old, next) {
				return int8(old)
			}
		}
	case atomicKindInt16:
		d := delta.(int16)
		if negate {
			d = -d
		}
		for {
			old := s.i32.Load()
			next := int32(int16(old) + d)
			if s.i32.CompareAndSwap(old, next) {
				return int16(old)
			}
		}
	case atomicKindInt64:
		d := delta.(int64)
		if negate {
			d = -d
		}
		return s.i64.Add(d) - d
	case atomicKindUInt8:
		d := delta.(uint8)
		for {
			old := s.u32.Load()
			var next uint32
			if negate {
				next = uint32(uint8(old) - d)
			} else {
				next = uint32(uint8(old) + d)
			}
			if s.u32.CompareAndSwap(old, next) {
				return uint8(old)
			}
		}
	case atomicKindUInt16:
		d := delta.(uint16)
		for {
			old := s.u32.Load()
			var next uint32
			if negate {
				next = uint32(uint16(old) - d)
			} else {
				next = uint32(uint16(old) + d)
			}
			if s.u32.CompareAndSwap(old, next) {
				return uint16(old)
			}
		}
	case atomicKindUInt32:
		d := delta.(uint32)
		if negate {
			d = -d
		}
		return s.u32.Add(d) - d
	case atomicKindUInt64:
		d := delta.(uint64)
		if negate {
			d = -d
		}
		return s.u64.Add(d) - d
	default:
		panic("AtomicSlot.FetchAdd called on non-integer atomic slot")
	}
}

func (s *AtomicSlot) CompareExchange(expected, desired Value) (bool, Value) {
	switch s.kind {
	case atomicKindBool:
		exp := expected.(bool)
		des := desired.(bool)
		if s.b.CompareAndSwap(exp, des) {
			return true, exp
		}
		return false, s.b.Load()
	case atomicKindInt32:
		exp := expected.(int32)
		des := desired.(int32)
		if s.i32.CompareAndSwap(exp, des) {
			return true, exp
		}
		return false, s.i32.Load()
	case atomicKindInt8:
		exp := int32(expected.(int8))
		des := int32(desired.(int8))
		if s.i32.CompareAndSwap(exp, des) {
			return true, int8(exp)
		}
		return false, int8(s.i32.Load())
	case atomicKindInt16:
		exp := int32(expected.(int16))
		des := int32(desired.(int16))
		if s.i32.CompareAndSwap(exp, des) {
			return true, int16(exp)
		}
		return false, int16(s.i32.Load())
	case atomicKindInt64:
		exp := expected.(int64)
		des := desired.(int64)
		if s.i64.CompareAndSwap(exp, des) {
			return true, exp
		}
		return false, s.i64.Load()
	case atomicKindUInt8:
		exp := uint32(expected.(uint8))
		des := uint32(desired.(uint8))
		if s.u32.CompareAndSwap(exp, des) {
			return true, uint8(exp)
		}
		return false, uint8(s.u32.Load())
	case atomicKindUInt16:
		exp := uint32(expected.(uint16))
		des := uint32(desired.(uint16))
		if s.u32.CompareAndSwap(exp, des) {
			return true, uint16(exp)
		}
		return false, uint16(s.u32.Load())
	case atomicKindUInt32:
		exp := expected.(uint32)
		des := desired.(uint32)
		if s.u32.CompareAndSwap(exp, des) {
			return true, exp
		}
		return false, s.u32.Load()
	case atomicKindUInt64:
		exp := expected.(uint64)
		des := desired.(uint64)
		if s.u64.CompareAndSwap(exp, des) {
			return true, exp
		}
		return false, s.u64.Load()
	default:
		panic("AtomicSlot.CompareExchange called on non-scalar atomic slot")
	}
}

func AtomicFieldLoad(_, label, rec Value) Value {
	return atomicSlotOf(rec, label).Load()
}

func AtomicFieldStore(_, label, val, rec Value) Value {
	atomicSlotOf(rec, label).Store(val)
	return Unit
}

func AtomicFieldSwap(_, label, val, rec Value) Value {
	return atomicSlotOf(rec, label).Swap(val)
}

// The first tuple element is the scalar callback used by the VM and model.
// Go performs the operation directly on the atomic slot.
func AtomicFieldFetchAdd(_, label, update, rec Value) Value {
	return atomicSlotOf(rec, label).FetchAdd(update.([]Value)[1], false)
}

func AtomicFieldFetchSub(_, label, update, rec Value) Value {
	return atomicSlotOf(rec, label).FetchAdd(update.([]Value)[1], true)
}

func AtomicFieldCompareExchange(_, label, update, rec Value) Value {
	args := update.([]Value)
	ok, prev := atomicSlotOf(rec, label).CompareExchange(args[1], args[2])
	return []Value{ok, prev}
}
