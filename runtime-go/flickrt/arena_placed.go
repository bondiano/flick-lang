package flickrt

import (
	"slices"
	"sync/atomic"
	"unsafe"
)

// arenaSlotBytes is what each request of a budgeted arena charges for its
// slot record, on every target.
const arenaSlotBytes = 16

// arenaBaseAlignment is the boundary a block starts on: it is backed by uint64s.
const arenaBaseAlignment = 8

// Element codes of Arena.Element: u8 u16 u32 i32 i64 f32 f64.
var arenaWidths = [...]int{1, 2, 4, 4, 8, 4, 8}

// placedArena draws every request from one block reserved at creation. A
// refused request changes nothing: not the block, the slots or the budget.
type placedArena struct {
	arena
	// the first of the budget's bytes, nil once the arena is closed
	block    atomic.Pointer[byte]
	budget   int
	offset   int
	requests int
}

// arenaBuffer is fixed-width elements in a placed arena's block, which holds
// no pointers.
// shortcut: elements are in the byte order of the machine, which is
// little-endian wherever Flick is released; a big-endian port must swap them.
type arenaBuffer struct {
	owner *placedArena
	// who holds the buffer when it is a lease of a pool, and its slot there
	holder       *poolHolder
	slot         int32
	start        int32
	count        int32
	code         uint8
	zeroOnReturn bool
}

func (a *placedArena) close() {
	a.mu.Lock()
	if measuring && !a.closed {
		reserve(-a.budget)
	}
	a.closed = true
	a.slots = nil
	a.block.Store(nil)
	a.mu.Unlock()
}

func (a *placedArena) remaining() int {
	return a.budget - a.offset - arenaSlotBytes*a.requests
}

func arenaLocation(code int32) string {
	switch code {
	case 0:
		return ""
	case 1:
		return "Go has no allocator for WebAssembly linear memory"
	case 2:
		return "Go has no allocator for internal RAM"
	case 3:
		return "Go has no allocator for external RAM"
	case 4:
		return "Go has no allocator for read-only flash"
	}
	return "Go has no allocator for this location"
}

// ArenaSupport is the reason this target cannot allocate in a location, or "".
func ArenaSupport(code int32) string { return arenaLocation(code) }

// ArenaMakeIn reserves the whole budget in fb.owner, or returns None.
func ArenaMakeIn(fb *Fiber, code, bytes Value) Value {
	if fb.owner == nil {
		panic(Defect{"arena requires a scope owner"})
	}
	n := int(bytes.(int32))
	if arenaLocation(code.(int32)) != "" || n < 1 {
		return None
	}
	armSignals()
	o := fb.owner
	o.mu.Lock()
	defer o.mu.Unlock()
	if o.arenasClosed {
		panic(Defect{"arena owner is closed"})
	}
	a := newPlacedArena(n)
	if measuring {
		reserve(n)
	}
	o.arenas = append(o.arenas, a)
	return Some(a)
}

// newPlacedArena reserves a block of n bytes, n at least one, on an 8-byte
// boundary.
func newPlacedArena(n int) *placedArena {
	words := make([]uint64, (n+7)/8)
	a := &placedArena{budget: n}
	a.block.Store((*byte)(unsafe.Pointer(&words[0])))
	return a
}

func ArenaRemaining(owner Value) Value {
	a := owner.(*placedArena)
	a.mu.Lock()
	defer a.mu.Unlock()
	return int32(a.remaining())
}

func ArenaOffset(owner Value) Value {
	a := owner.(*placedArena)
	a.mu.Lock()
	defer a.mu.Unlock()
	return int32(a.offset)
}

// ArenaPlace moves the value into a slot, or hands it back in Err.
func ArenaPlace(owner, value Value) Value {
	a := owner.(*placedArena)
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.closed {
		panic(Defect{"arena is closed"})
	}
	if a.remaining() < arenaSlotBytes {
		return Err(value)
	}
	a.requests++
	a.slots = append(a.slots, value)
	return Ok(&arenaValue{arena: &a.arena, index: len(a.slots) - 1})
}

// ArenaBufferIn reserves count elements at an offset that is a multiple of
// the alignment, fills them, or returns None. spec is align*8 + code.
func ArenaBufferIn(owner, spec, count, fill Value) Value {
	a := owner.(*placedArena)
	s, n := int(spec.(int32)), int(count.(int32))
	align, code := s/8, s%8
	if code >= len(arenaWidths) || align < arenaWidths[code] || align&(align-1) != 0 || n < 0 {
		return None
	}
	width := arenaWidths[code]
	a.mu.Lock()
	if a.closed {
		a.mu.Unlock()
		panic(Defect{"arena is closed"})
	}
	start := a.offset + (align-a.offset%align)%align
	if int64(start-a.offset)+int64(n)*int64(width)+arenaSlotBytes > int64(a.remaining()) {
		a.mu.Unlock()
		return None
	}
	a.offset = start + n*width
	a.requests++
	a.mu.Unlock()
	b := &arenaBuffer{owner: a, start: int32(start), count: int32(n), code: uint8(code)}
	b.fill(fill)
	return Some(b)
}

// arenaScalar are the Go types of the elements.
type arenaScalar interface {
	uint8 | uint16 | uint32 | int32 | int64 | float32 | float64
}

// arenaAt is where the element at index is. It takes no lock: a close leaves
// the block as it is for whoever still has a pointer into it.
func arenaAt[T arenaScalar](b *arenaBuffer, index int32) *T {
	width := unsafe.Sizeof(*new(T))
	block := b.owner.block.Load()
	if block == nil || uint32(index) >= uint32(b.count) || uintptr(arenaWidths[b.code]) != width {
		b.refuse(index)
	}
	return (*T)(unsafe.Add(unsafe.Pointer(block), uintptr(b.start)+uintptr(index)*width))
}

func (b *arenaBuffer) refuse(index int32) {
	switch {
	case b.owner.block.Load() == nil:
		panic(Defect{"arena is closed"})
	case index < 0 || index >= b.count:
		panic(Defect{"arena buffer index out of range"})
	}
	panic(Defect{"an arena buffer holds elements of another type"})
}

// bytes is the memory of all elements.
func (b *arenaBuffer) bytes() []byte {
	block := b.owner.block.Load()
	if block == nil {
		b.refuse(0)
	}
	return unsafe.Slice(block, b.owner.budget)[b.start:][:int(b.count)*arenaWidths[b.code]]
}

func (b *arenaBuffer) fill(x Value) {
	if b.count == 0 {
		return
	}
	b.write(0, x)
	bytes := b.bytes()
	for done := arenaWidths[b.code]; done < len(bytes); done *= 2 {
		copy(bytes[done:], bytes[:done])
	}
}

func (b *arenaBuffer) read(index int32) Value {
	switch b.code {
	case 0:
		return *arenaAt[uint8](b, index)
	case 1:
		return *arenaAt[uint16](b, index)
	case 2:
		return *arenaAt[uint32](b, index)
	case 3:
		return *arenaAt[int32](b, index)
	case 4:
		return *arenaAt[int64](b, index)
	case 5:
		return *arenaAt[float32](b, index)
	}
	return *arenaAt[float64](b, index)
}

func (b *arenaBuffer) write(index int32, value Value) {
	switch b.code {
	case 0:
		*arenaAt[uint8](b, index) = value.(uint8)
	case 1:
		*arenaAt[uint16](b, index) = value.(uint16)
	case 2:
		*arenaAt[uint32](b, index) = value.(uint32)
	case 3:
		*arenaAt[int32](b, index) = value.(int32)
	case 4:
		*arenaAt[int64](b, index) = value.(int64)
	case 5:
		*arenaAt[float32](b, index) = value.(float32)
	default:
		*arenaAt[float64](b, index) = value.(float64)
	}
}

func ArenaCapacity(buffer Value) Value { return buffer.(*arenaBuffer).count }

func ArenaRead(buffer, index Value) Value {
	return buffer.(*arenaBuffer).read(index.(int32))
}

func ArenaWrite(buffer, index, value Value) Value {
	buffer.(*arenaBuffer).write(index.(int32), value)
	return Unit
}

func ArenaElements(buffer Value) Value {
	b := buffer.(*arenaBuffer)
	out := make([]Value, b.count)
	for i := range out {
		out[i] = b.read(int32(i))
	}
	return out
}

// ArenaSlot is where the element at index of a buffer or a lent slot is, for
// code that knows the Go type of the elements.
func ArenaSlot[T arenaScalar](buffer Value, index int32) *T {
	return arenaAt[T](buffer.(*arenaBuffer), index)
}

// ArenaToGo is ArenaElements into a typed list.
func ArenaToGo[T arenaScalar](buffer Value) []T {
	b := buffer.(*arenaBuffer)
	if b.count == 0 {
		return []T{}
	}
	return slices.Clone(unsafe.Slice(arenaAt[T](b, 0), b.count))
}

// ArenaAlignment is the largest power of two the start is a multiple of,
// at most the block's own alignment.
func ArenaAlignment(buffer Value) Value {
	start := buffer.(*arenaBuffer).start
	low := start & -start
	if start == 0 || low > arenaBaseAlignment {
		return int32(arenaBaseAlignment)
	}
	return low
}
