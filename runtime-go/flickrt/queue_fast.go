package flickrt

import "slices"

// takeAllChunkInt takes the next non-empty int32 batch from `q` without
// per-element interface boxing when `q` is in intMode.
func (q *Queue) takeAllChunkInt(fb *Fiber) ([]int32, bool) {
	for {
		q.mu.Lock()
		if q.state == queueDone {
			c := q.exit
			q.mu.Unlock()
			if isDoneCause(c) {
				return nil, false
			}
			panic(&Failure{c})
		}
		if !q.intMode && len(q.messages) == 0 && len(q.offers) == 0 {
			q.intMode = true
		}
		if q.intMode {
			if len(q.intMsgs) > 0 {
				xs := q.intMsgs
				q.intMsgs = nil
				q.releaseCapacity()
				q.mu.Unlock()
				return xs, true
			}
			if q.capacity <= 0 && len(q.offers) > 0 && q.offers[0].isInt {
				o := q.offers[0]
				x := o.intRemaining[o.offset]
				o.offset++
				if o.offset == len(o.intRemaining) {
					q.offers = q.offers[1:]
					o.intLeft = []int32{}
					close(o.wake)
				}
				q.releaseCapacity()
				q.mu.Unlock()
				return []int32{x}, true
			}
			t := &queueTaker{wake: make(chan struct{})}
			q.takers = append(q.takers, t)
			q.mu.Unlock()
			if fail := waitOrFailure(fb, t.wake); fail != nil {
				q.mu.Lock()
				if n := len(q.takers); q.state != queueDone {
					if q.takers = withoutOne(q.takers, t); len(q.takers) == n {
						q.releaseTakers()
					}
				}
				q.mu.Unlock()
				panic(fail)
			}
			continue
		}
		q.mu.Unlock()
		raw, ok := q.takeAllChunk(fb)
		if !ok {
			return nil, false
		}
		out := make([]int32, len(raw))
		for i, v := range raw {
			out[i] = AsInt(v)
		}
		return out, true
	}
}

func intRangeSlice(lo, hi int64) []int32 {
	if lo >= hi {
		return []int32{}
	}
	n := int(hi - lo)
	out := make([]int32, n)
	for i := range n {
		out[i] = int32(lo + int64(i))
	}
	return out
}

// offerAllSlice adds the typed elements of `xs` without an intermediate
// `[]Value` buffer in the common case, returning any elements not added.
func offerAllSlice[T any](q *Queue, fb *Fiber, xs []T) []T {
	q.mu.Lock()
	if q.state != queueOpen {
		q.mu.Unlock()
		out := make([]T, len(xs))
		copy(out, xs)
		return out
	}
	q.promoteLocked()
	if q.capacity == unboundedCapacity || q.strategy == queueSliding {
		if len(xs) > 0 {
			q.messages = slices.Grow(q.messages, len(xs))
			for _, x := range xs {
				q.messages = append(q.messages, x)
			}
			if cap := max(0, q.capacity); q.strategy == queueSliding && len(q.messages) > cap {
				over := len(q.messages) - cap
				clear(q.messages[:over])
				q.messages = q.messages[over:]
			}
			q.releaseTakers()
		}
		q.mu.Unlock()
		return []T{}
	}
	free := q.capacity - len(q.messages)
	if q.capacity <= 0 {
		free = len(q.takers)
	}
	if free >= len(xs) {
		if len(xs) > 0 {
			q.messages = slices.Grow(q.messages, len(xs))
			for _, x := range xs {
				q.messages = append(q.messages, x)
			}
			q.releaseTakers()
		}
		q.mu.Unlock()
		return []T{}
	}
	if free > 0 {
		q.messages = slices.Grow(q.messages, free)
		for _, x := range xs[:free] {
			q.messages = append(q.messages, x)
		}
		q.releaseTakers()
	}
	rest := xs[free:]
	if q.strategy == queueDropping {
		q.mu.Unlock()
		out := make([]T, len(rest))
		copy(out, rest)
		return out
	}
	remaining := make([]Value, len(rest))
	for i, x := range rest {
		remaining[i] = x
	}
	o := &queueOffer{remaining: remaining, wake: make(chan struct{})}
	q.offers = append(q.offers, o)
	q.mu.Unlock()
	q.waitOffer(fb, o)
	if len(o.left) == 0 {
		return []T{}
	}
	out := make([]T, len(o.left))
	for i, v := range o.left {
		out[i] = v.(T)
	}
	return out
}

// offerAllRange adds the half-open int32 range [lo, hi) directly to `q`,
// using unboxed intMode storage whenever the queue starts empty or is already
// in intMode.
func (q *Queue) offerAllRange(fb *Fiber, lo, hi int32) []int32 {
	if lo >= hi {
		return []int32{}
	}
	count := int(int64(hi) - int64(lo))
	q.mu.Lock()
	if q.state != queueOpen {
		q.mu.Unlock()
		return intRangeSlice(int64(lo), int64(hi))
	}
	if !q.intMode && len(q.messages) == 0 && len(q.offers) == 0 {
		q.intMode = true
	}
	if q.intMode {
		return q.offerAllRangeIntLocked(fb, lo, hi, count)
	}
	return q.offerAllRangeDynLocked(fb, lo, hi, count)
}

func (q *Queue) offerAllRangeIntLocked(fb *Fiber, lo, hi int32, count int) []int32 {
	if q.capacity == unboundedCapacity || q.strategy == queueSliding {
		start := int64(lo)
		n := count
		if cap := max(0, q.capacity); q.strategy == queueSliding && n > cap {
			start += int64(n - cap)
			n = cap
		}
		if n > 0 {
			q.intMsgs = slices.Grow(q.intMsgs, n)
			for i := range n {
				q.intMsgs = append(q.intMsgs, int32(start+int64(i)))
			}
			if cap := max(0, q.capacity); q.strategy == queueSliding && len(q.intMsgs) > cap {
				q.intMsgs = q.intMsgs[len(q.intMsgs)-cap:]
			}
			q.releaseTakers()
		}
		q.mu.Unlock()
		return []int32{}
	}
	free := q.capacity - len(q.intMsgs)
	if q.capacity <= 0 {
		free = len(q.takers)
	}
	if free >= count {
		q.intMsgs = slices.Grow(q.intMsgs, count)
		for x := int64(lo); x < int64(hi); x++ {
			q.intMsgs = append(q.intMsgs, int32(x))
		}
		q.releaseTakers()
		q.mu.Unlock()
		return []int32{}
	}
	if free > 0 {
		q.intMsgs = slices.Grow(q.intMsgs, free)
		for i := range free {
			q.intMsgs = append(q.intMsgs, int32(int64(lo)+int64(i)))
		}
		q.releaseTakers()
	}
	restLo := int64(lo) + int64(free)
	if q.strategy == queueDropping {
		q.mu.Unlock()
		return intRangeSlice(restLo, int64(hi))
	}
	o := &queueOffer{isInt: true, intRemaining: intRangeSlice(restLo, int64(hi)), wake: make(chan struct{})}
	q.offers = append(q.offers, o)
	q.mu.Unlock()
	q.waitOffer(fb, o)
	if o.isInt {
		return o.intLeft
	}
	if len(o.left) == 0 {
		return []int32{}
	}
	out := make([]int32, len(o.left))
	for i, v := range o.left {
		out[i] = v.(int32)
	}
	return out
}

func (q *Queue) offerAllRangeDynLocked(fb *Fiber, lo, hi int32, count int) []int32 {
	if q.capacity == unboundedCapacity || q.strategy == queueSliding {
		start := int64(lo)
		n := count
		if cap := max(0, q.capacity); q.strategy == queueSliding && n > cap {
			start += int64(n - cap)
			n = cap
		}
		if n > 0 {
			q.messages = slices.Grow(q.messages, n)
			for i := range n {
				q.messages = append(q.messages, int32(start+int64(i)))
			}
			if cap := max(0, q.capacity); q.strategy == queueSliding && len(q.messages) > cap {
				over := len(q.messages) - cap
				clear(q.messages[:over])
				q.messages = q.messages[over:]
			}
			q.releaseTakers()
		}
		q.mu.Unlock()
		return []int32{}
	}
	free := q.capacity - len(q.messages)
	if q.capacity <= 0 {
		free = len(q.takers)
	}
	if free >= count {
		q.messages = slices.Grow(q.messages, count)
		for x := int64(lo); x < int64(hi); x++ {
			q.messages = append(q.messages, int32(x))
		}
		q.releaseTakers()
		q.mu.Unlock()
		return []int32{}
	}
	if free > 0 {
		q.messages = slices.Grow(q.messages, free)
		for i := range free {
			q.messages = append(q.messages, int32(int64(lo)+int64(i)))
		}
		q.releaseTakers()
	}
	restLo := int64(lo) + int64(free)
	restLen := count - free
	if q.strategy == queueDropping {
		q.mu.Unlock()
		return intRangeSlice(restLo, int64(hi))
	}
	remaining := make([]Value, restLen)
	for i := range restLen {
		remaining[i] = int32(restLo + int64(i))
	}
	o := &queueOffer{remaining: remaining, wake: make(chan struct{})}
	q.offers = append(q.offers, o)
	q.mu.Unlock()
	q.waitOffer(fb, o)
	if len(o.left) == 0 {
		return []int32{}
	}
	out := make([]int32, len(o.left))
	for i, v := range o.left {
		out[i] = v.(int32)
	}
	return out
}
