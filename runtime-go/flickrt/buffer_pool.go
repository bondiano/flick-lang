package flickrt

import (
	"slices"
	"sync"
)

// bufferPool is a fixed set of equal buffers in a placed arena, lent one at
// a time. A lease is the slot's buffer itself. Each slot records the owner
// holding it, so that owner's close returns every slot it still holds.
type bufferPool struct {
	mu      sync.Mutex
	slots   []*arenaBuffer
	holders []*Owner
	free    int
	// the owners whose close returns their slots, each registered once
	owners []*Owner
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
	a.mu.Lock()
	if a.closed {
		a.mu.Unlock()
		panic(Defect{"arena is closed"})
	}
	at, cost := int64(a.offset), int64(arenaSlotBytes)
	for range k {
		pad := (int64(align) - at%int64(align)) % int64(align)
		at += pad + payload
		cost += pad + payload + arenaSlotBytes
	}
	if cost > int64(a.remaining()) {
		a.mu.Unlock()
		return None
	}
	a.requests++
	p := &bufferPool{slots: make([]*arenaBuffer, k), holders: make([]*Owner, k), free: k}
	for i := range k {
		start := a.offset + (align-a.offset%align)%align
		a.offset = start + int(payload)
		a.requests++
		p.slots[i] = &arenaBuffer{owner: a, start: start, count: n, code: code, pool: p, slot: i}
	}
	a.mu.Unlock()
	for _, b := range p.slots {
		for i := range n {
			b.write(i, fill)
		}
	}
	return Some(p)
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
	i := slices.Index(p.holders, nil)
	slot := p.slots[i]
	if zeroed {
		slot.zeroPayload()
		slot.zeroOnReturn = true
	}
	p.holders[i] = o
	p.free--
	if !slices.Contains(p.owners, o) {
		p.owners = append(p.owners, o)
		o.arenas = append(o.arenas, func() { p.reclaim(o) })
	}
	return Some(slot)
}

func (b *arenaBuffer) zeroPayload() {
	b.owner.mu.Lock()
	defer b.owner.mu.Unlock()
	if b.owner.closed {
		panic(Defect{"arena is closed"})
	}
	clear(b.owner.block[b.start : b.start+b.count*arenaWidths[b.code]])
}

// Called under the pool lock so a new holder can only see the cleared slot.
func (p *bufferPool) returnSlot(i int) {
	slot := p.slots[i]
	if slot.zeroOnReturn {
		slot.zeroPayload()
		slot.zeroOnReturn = false
	}
	p.holders[i] = nil
	p.free++
}

func BufferPoolRelease(lease Value) Value {
	b := lease.(*arenaBuffer)
	p := b.pool
	if p == nil {
		panic(Defect{"the lease belongs to no pool"})
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.holders[b.slot] == nil {
		panic(Defect{"the lease is not held"})
	}
	p.returnSlot(b.slot)
	return Unit
}

// reclaim returns every slot o still holds when o closes.
func (p *bufferPool) reclaim(o *Owner) {
	p.mu.Lock()
	defer p.mu.Unlock()
	for i, holder := range p.holders {
		if holder == o {
			p.returnSlot(i)
		}
	}
	p.owners = slices.DeleteFunc(p.owners, func(x *Owner) bool { return x == o })
}
