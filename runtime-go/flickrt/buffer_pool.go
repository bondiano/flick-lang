package flickrt

import (
	"math/bits"
	"sync"
)

// bufferPool is a fixed set of equal buffers in a placed arena, lent one at
// a time. Each lease is an object of its own, so one that was returned gives
// no right to the slot when the slot is lent again.
type bufferPool struct {
	mu sync.Mutex
	// the buffer of slot 0; the others follow, stride bytes apart
	first  arenaBuffer
	stride int
	// the lease of each slot, nil while it is free
	leases []*arenaBuffer
	// a bit for each free slot
	vacant []uint64
	free   int
}

// poolHolder is what one owner holds of a pool. Its close returns the slots.
type poolHolder struct {
	pool *bufferPool
	held int
}

// BufferPoolMake reserves a slot record for the pool and, after it, the
// slots shape names: the pair of the elements of a slot and the number of
// slots, filled with fill. Either every slot fits what remains of the budget
// or nothing changes and it returns None.
func BufferPoolMake(arena, spec, shape, fill Value) Value {
	a := arena.(*placedArena)
	pair := shape.([]Value)
	s, n, k := int(spec.(int32)), int(pair[0].(int32)), int(pair[1].(int32))
	align, code := s/8, s%8
	if code >= len(arenaWidths) || align < arenaWidths[code] || align&(align-1) != 0 || n < 0 || k < 1 {
		return None
	}
	payload := int64(n) * int64(arenaWidths[code])
	stride := (payload + int64(align) - 1) &^ (int64(align) - 1)
	a.mu.Lock()
	if a.closed {
		a.mu.Unlock()
		panic(Defect{"arena is closed"})
	}
	start := a.offset + (align-a.offset%align)%align
	// the last slot has no padding after it
	left := int64(a.remaining()-(start-a.offset)) - int64(k+1)*arenaSlotBytes - payload
	if left < 0 || (k > 1 && stride > left/int64(k-1)) {
		a.mu.Unlock()
		return None
	}
	a.offset = start + (k-1)*int(stride) + int(payload)
	a.requests += k + 1
	a.mu.Unlock()
	p := &bufferPool{
		first:  arenaBuffer{owner: a, start: int32(start), count: int32(n), code: uint8(code)},
		stride: int(stride),
		leases: make([]*arenaBuffer, k),
		vacant: make([]uint64, (k+63)/64),
		free:   k,
	}
	for i := range k {
		p.vacant[i/64] |= 1 << (i % 64)
		b := p.at(i)
		b.fill(fill)
	}
	return Some(p)
}

func (p *bufferPool) at(slot int) arenaBuffer {
	b := p.first
	b.start += int32(slot * p.stride)
	b.slot = int32(slot)
	return b
}

func BufferPoolFree(pool Value) Value {
	p := pool.(*bufferPool)
	p.mu.Lock()
	defer p.mu.Unlock()
	return int32(p.free)
}

// BufferPoolAcquire leases a free slot to fb.owner until it is released or
// the owner closes, or returns None when every slot is leased.
func BufferPoolAcquire(fb *Fiber, pool Value) Value {
	return acquireSlot(fb, pool, false)
}

// BufferPoolAcquireZeroed clears the slot both on entry and on return,
// including when the owner reclaims an interrupted lease.
func BufferPoolAcquireZeroed(fb *Fiber, pool Value) Value {
	return acquireSlot(fb, pool, true)
}

func acquireSlot(fb *Fiber, pool Value, zeroed bool) Value {
	if fb.owner == nil {
		panic(Defect{"a lease requires a scope owner"})
	}
	p, o := pool.(*bufferPool), fb.owner
	o.mu.Lock()
	defer o.mu.Unlock()
	if o.arenasClosed {
		panic(Defect{"arena owner is closed"})
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.free == 0 {
		return None
	}
	word := 0
	for p.vacant[word] == 0 {
		word++
	}
	slot := word*64 + bits.TrailingZeros64(p.vacant[word])
	h := o.holderOf(p)
	// the lease and the `Some` around it in one allocation
	lent := &struct {
		some  Data
		lease arenaBuffer
	}{lease: p.at(slot)}
	l := &lent.lease
	l.holder, l.zeroOnReturn = h, zeroed
	if zeroed {
		clear(l.bytes())
	}
	p.leases[slot] = l
	p.vacant[word] &= p.vacant[word] - 1
	p.free--
	h.held++
	lent.some = Data{Tag: "Some", n: 1, in: [2]Value{l}}
	return &lent.some
}

// Called under the pool lock so a new holder can only see the cleared slot.
func (p *bufferPool) returnSlot(l *arenaBuffer) {
	if l.zeroOnReturn {
		clear(l.bytes())
	}
	p.leases[l.slot] = nil
	p.vacant[l.slot/64] |= 1 << (l.slot % 64)
	p.free++
	// a lease Go holds is in no scope
	if l.holder != nil {
		l.holder.held--
	}
}

// lockPool locks the pool of a lease that still has its slot.
func (l *arenaBuffer) lockPool() *bufferPool {
	if l.holder == nil {
		panic(Defect{"the lease belongs to no pool"})
	}
	p := l.holder.pool
	p.mu.Lock()
	if p.leases[l.slot] != l {
		p.mu.Unlock()
		panic(Defect{"the lease is not held"})
	}
	return p
}

func BufferPoolRelease(lease Value) Value {
	l := lease.(*arenaBuffer)
	p := l.lockPool()
	defer p.mu.Unlock()
	p.returnSlot(l)
	return Unit
}

// holderOf is o's record in the pool, made when o first takes a slot. Called
// under o's lock.
func (o *Owner) holderOf(p *bufferPool) *poolHolder {
	for i := len(o.arenas) - 1; i >= 0; i-- {
		if h, ok := o.arenas[i].(*poolHolder); ok && h.pool == p {
			return h
		}
	}
	h := &poolHolder{pool: p}
	o.arenas = append(o.arenas, h)
	return h
}

// close returns every slot the owner still holds.
func (h *poolHolder) close() {
	p := h.pool
	p.mu.Lock()
	defer p.mu.Unlock()
	for i := 0; h.held > 0; i++ {
		if l := p.leases[i]; l != nil && l.holder == h {
			p.returnSlot(l)
		}
	}
}
