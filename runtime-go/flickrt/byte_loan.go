package flickrt

import "unsafe"

// Bytes a Go function gets without a copy. A loan is over when the function
// it was passed to returns; a lease given to Go is Go's until its release.

// LentBytes is the memory of a Range or a Writer of UInt8. The slice has no
// room after the range, so an append copies. Only the bytes of a Writer may
// be written.
func LentBytes(loan Value) []byte {
	r := Get(loan, 0).(RecordView)
	block, ok := r.Lookup("block")
	if !ok {
		block = Get(r.Get("cells"), 0)
	}
	var all []byte
	switch c := block.(type) {
	case *arenaBuffer:
		all = c.elementBytes()
	case *packedArray[uint8]:
		if c.mixed != nil {
			panic(Defect{notBytes})
		}
		all = c.slots
	default:
		panic(Defect{notBytes})
	}
	from := int(r.Get("offset").(int32))
	to := from + int(r.Get("length").(int32))
	return all[from:to:to]
}

const notBytes = "the elements are no bytes in place: pass a copy as Bytes"

// elementBytes is the memory of a buffer of UInt8.
func (b *arenaBuffer) elementBytes() []byte {
	if arenaWidths[b.code] != 1 {
		panic(Defect{notBytes})
	}
	all := b.bytes()
	return all[:len(all):len(all)]
}

// ApartBytes is the bytes of a writer, none of which another argument of the
// same call shares.
func ApartBytes(writer []byte, others ...[]byte) []byte {
	from := uintptr(unsafe.Pointer(unsafe.SliceData(writer)))
	for _, other := range others {
		at := uintptr(unsafe.Pointer(unsafe.SliceData(other)))
		if len(writer) > 0 && len(other) > 0 && from < at+uintptr(len(other)) && at < from+uintptr(len(writer)) {
			panic(Defect{"a writer shares elements with another range of the same foreign call"})
		}
	}
	return writer
}

// LeaseBytes is the memory of the whole slot of a lease of UInt8.
func LeaseBytes(lease Value) []byte {
	l := lease.(*arenaBuffer)
	l.lockPool().mu.Unlock()
	return l.elementBytes()
}

// LeaseRelease takes the slot of a lease of UInt8 from its scope and gives
// it to Go. The function it returns puts the slot back in the pool. Any
// goroutine may call it, any number of times; nothing else returns the slot,
// neither the close of the scope nor a panic of the Go function.
func LeaseRelease(lease Value) func() {
	l := lease.(*arenaBuffer)
	slot := l.elementBytes()
	p := l.lockPool()
	defer p.mu.Unlock()
	l.holder.held--
	l.holder = nil
	return func() {
		p.mu.Lock()
		defer p.mu.Unlock()
		if p.leases[l.slot] != l {
			return
		}
		if l.zeroOnReturn {
			// here and not in returnSlot, which finds no block once the arena
			// is closed
			clear(slot)
			l.zeroOnReturn = false
		}
		p.returnSlot(l)
	}
}
