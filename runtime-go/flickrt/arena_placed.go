package flickrt

import (
	"encoding/binary"
	"math"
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
	block    []byte
	budget   int
	offset   int
	requests int
}

// arenaBuffer is fixed-width elements in a placed arena's block,
// little-endian on every target.
type arenaBuffer struct {
	owner *placedArena
	start int
	count int
	code  int
	// the pool the buffer is a slot of, if any, and its index there
	pool         *bufferPool
	slot         int
	zeroOnReturn bool
}

func (a *placedArena) close() {
	a.mu.Lock()
	a.closed = true
	a.slots = nil
	a.block = nil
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
	o.arenas = append(o.arenas, a.close)
	return Some(a)
}

// newPlacedArena reserves a block of n bytes, n at least one, on an 8-byte
// boundary.
func newPlacedArena(n int) *placedArena {
	words := make([]uint64, (n+7)/8)
	return &placedArena{block: unsafe.Slice((*byte)(unsafe.Pointer(&words[0])), n), budget: n}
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
	b := &arenaBuffer{owner: a, start: start, count: n, code: code}
	for i := 0; i < n; i++ {
		b.write(i, fill)
	}
	return Some(b)
}

func (b *arenaBuffer) at(index int) ([]byte, int) {
	b.owner.mu.Lock()
	defer b.owner.mu.Unlock()
	if b.owner.closed {
		panic(Defect{"arena is closed"})
	}
	if index < 0 || index >= b.count {
		panic(Defect{"arena buffer index out of range"})
	}
	return b.owner.block, b.start + index*arenaWidths[b.code]
}

func (b *arenaBuffer) read(index int) Value {
	block, at := b.at(index)
	le := binary.LittleEndian
	switch b.code {
	case 0:
		return block[at]
	case 1:
		return le.Uint16(block[at:])
	case 2:
		return le.Uint32(block[at:])
	case 3:
		return int32(le.Uint32(block[at:]))
	case 4:
		return int64(le.Uint64(block[at:]))
	case 5:
		return math.Float32frombits(le.Uint32(block[at:]))
	}
	return math.Float64frombits(le.Uint64(block[at:]))
}

func (b *arenaBuffer) write(index int, value Value) {
	block, at := b.at(index)
	le := binary.LittleEndian
	switch b.code {
	case 0:
		block[at] = value.(uint8)
	case 1:
		le.PutUint16(block[at:], value.(uint16))
	case 2:
		le.PutUint32(block[at:], value.(uint32))
	case 3:
		le.PutUint32(block[at:], uint32(value.(int32)))
	case 4:
		le.PutUint64(block[at:], uint64(value.(int64)))
	case 5:
		le.PutUint32(block[at:], math.Float32bits(value.(float32)))
	default:
		le.PutUint64(block[at:], math.Float64bits(value.(float64)))
	}
}

func ArenaCapacity(buffer Value) Value { return int32(buffer.(*arenaBuffer).count) }

func ArenaRead(buffer, index Value) Value {
	return buffer.(*arenaBuffer).read(int(index.(int32)))
}

func ArenaWrite(buffer, index, value Value) Value {
	buffer.(*arenaBuffer).write(int(index.(int32)), value)
	return Unit
}

func ArenaElements(buffer Value) Value {
	b := buffer.(*arenaBuffer)
	out := make([]Value, b.count)
	for i := range out {
		out[i] = b.read(i)
	}
	return out
}

// ArenaAlignment is the largest power of two the start is a multiple of,
// at most the block's own alignment.
func ArenaAlignment(buffer Value) Value {
	start := buffer.(*arenaBuffer).start
	low := start & -start
	if start == 0 || low > arenaBaseAlignment {
		return int32(arenaBaseAlignment)
	}
	return int32(low)
}
