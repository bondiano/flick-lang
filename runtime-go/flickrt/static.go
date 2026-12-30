package flickrt

// StaticArea is the storage of a `Static.area`: a buffer pool of one slot of
// count elements set to fill, in a block that no owner retires. A
// package-level value is evaluated once per process, before main.
func StaticArea(spec, count, fill Value) Value {
	payload := int(count.(int32)) * arenaWidths[int(spec.(int32))%8]
	// the pool's record, then its slot's record and elements
	a := newPlacedArena(2*arenaSlotBytes + payload)
	if measuring {
		reserveStatic(a.budget)
	}
	pool := BufferPoolMake(a, spec, []Value{count, int32(1)}, fill)
	if IsNone(pool) {
		panic(Defect{"a checked static area did not fit"})
	}
	return UnwrapSome(pool)
}
