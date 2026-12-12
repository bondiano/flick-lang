package flickrt

// Pull-based fused StreamPlan for linear pull sources (range, list, iterate,
// unfold, queue) composed with map, filter, take, drop, and mapEffect.
// Plans stay immutable across runs and materialize lazily to a chunked
// *Channel whenever a stream meets a channel, concurrent, or unsupported op.

type planKind uint8

const (
	planEmpty planKind = iota
	planRange
	planList
	planIterate
	planUnfold
	planQueue
	planStream
	planMap
	planFilter
	planTake
	planDrop
	planMapEffect
)

type streamPlan struct {
	kind planKind
	lo   int32
	hi   int32
	n    int
	xs   []Value
	q    *Queue
	src  *Stream
	seed Value
	fn   Value
}

type planStage struct {
	kind     planKind
	fn       Value
	pureFn   Fn
	directOp DirectOp1
	n        int
}

type decomposedPlan struct {
	kind   planKind
	lo     int32
	hi     int32
	xs     []Value
	q      *Queue
	src    *Stream
	seed   Value
	fn     Value
	stages []planStage
}

func newPlanStream(p *streamPlan) *Stream {
	return &Stream{plan: p}
}

// applyEffect1 runs a unary effectful callback directly when it is a
// DirectOp1, avoiding a per-element Eff closure allocation.
func applyEffect1(fb *Fiber, f, x Value) Value {
	if g, ok := f.(DirectOp1); ok {
		Check(fb)
		return g(fb, x)
	}
	return Run(fb, Apply(fb, f, x))
}

// channelMapEffectChunks processes upstream chunks directly without
// channelFlattenArray or 1-element []Value wrappers, calling DirectOp1
// callbacks in place while preserving element order, interruption, and scope
// finalizers.
func channelMapEffectChunks(src *Channel, f Value) *Channel {
	return fromTransform(func(fb *Fiber, _ Pull, scope *Owner) Pull {
		up := toPullScoped(fb, src, scope)
		g, isDirect := f.(DirectOp1)
		return func(fb *Fiber) Value {
			chunk := up(fb).([]Value)
			out := make([]Value, len(chunk))
			if isDirect {
				for i, x := range chunk {
					Check(fb)
					out[i] = g(fb, x)
				}
			} else {
				for i, x := range chunk {
					out[i] = Run(fb, Apply(fb, f, x))
				}
			}
			return out
		}
	})
}

func channelRange(lo, hi int32) *Channel {
	if lo > hi {
		return channelEmpty
	}
	low, high := int64(lo), int64(hi)
	return fromPull(func(*Fiber) Pull {
		start, done := low, false
		return func(*Fiber) Value {
			if done {
				return halt(Unit)
			}
			rem := high - start + 1
			var n int
			if rem > streamChunkSize {
				n = streamChunkSize
			} else {
				n = int(rem)
				done = true
			}
			chunk := make([]Value, n)
			for i := range chunk {
				chunk[i] = int32(start + int64(i))
			}
			start += int64(n)
			return chunk
		}
	})
}

// materializePlan builds the chunked *Channel representation of a streamPlan
// when it flows into a channel, concurrent, or unsupported stream combinator.
func materializePlan(p *streamPlan) *Channel {
	dp, ok := decomposePlan(&Stream{plan: p})
	if ok && len(dp.stages) > 0 {
		return materializeDecomposed(dp)
	}
	switch p.kind {
	case planEmpty:
		return channelEmpty
	case planRange:
		return channelRange(p.lo, p.hi)
	case planList:
		if len(p.xs) == 0 {
			return channelEmpty
		}
		return channelSucceed(p.xs)
	case planIterate:
		seed, next := p.seed, p.fn
		return fromPull(func(*Fiber) Pull {
			state := seed
			fn, isFn := next.(Fn)
			return func(fb *Fiber) Value {
				a := state
				if isFn {
					state = fn(fb, a)
				} else {
					state = Apply(fb, next, a)
				}
				return []Value{a}
			}
		})
	case planUnfold:
		seed, f := p.seed, p.fn
		return fromPull(func(*Fiber) Pull {
			state := seed
			g, isDirect := f.(DirectOp1)
			return func(fb *Fiber) Value {
				var res Value
				if isDirect {
					Check(fb)
					res = g(fb, state)
				} else {
					res = Run(fb, Apply(fb, f, state))
				}
				next, ok := some(res)
				if !ok {
					return halt(Unit)
				}
				pair := List(next)
				state = pair[1]
				return []Value{pair[0]}
			}
		})
	case planQueue:
		return channelFromPullOf(p.q.takeAll)
	default:
		return channelEmpty
	}
}

func cloneStages(src []planStage) []planStage {
	cp := make([]planStage, len(src))
	copy(cp, src)
	return cp
}

func hasZeroTake(stages []planStage) bool {
	for i := range stages {
		if stages[i].kind == planTake && stages[i].n <= 0 {
			return true
		}
	}
	return false
}

// materializeDecomposed fuses all linear plan stages into a single chunked
// Pull so downstream take stops upstream effects immediately without
// channelFlattenArray or 1-element []Value wrappers.
func materializeDecomposed(dp *decomposedPlan) *Channel {
	if dp.kind == planEmpty || hasZeroTake(dp.stages) {
		return channelEmpty
	}
	switch dp.kind {
	case planRange:
		low, high := int64(dp.lo), int64(dp.hi)
		if low > high {
			return channelEmpty
		}
		return fromPull(func(*Fiber) Pull {
			x, done := low, false
			st := cloneStages(dp.stages)
			return func(fb *Fiber) Value {
				for !done && x <= high {
					Check(fb)
					end := min(high, x+streamChunkSize-1)
					var out []Value
					for ; x <= end; x++ {
						v, emit, stop := stepStages(fb, int32(x), st)
						if emit {
							out = append(out, v)
						}
						if stop {
							done = true
							break
						}
					}
					if len(out) > 0 {
						return out
					}
				}
				return halt(Unit)
			}
		})
	case planList:
		xs := dp.xs
		if len(xs) == 0 {
			return channelEmpty
		}
		return fromPull(func(*Fiber) Pull {
			done := false
			st := cloneStages(dp.stages)
			return func(fb *Fiber) Value {
				if done {
					return halt(Unit)
				}
				done = true
				var out []Value
				for i := 0; i < len(xs); {
					Check(fb)
					end := min(len(xs), i+streamChunkSize)
					for ; i < end; i++ {
						v, emit, stop := stepStages(fb, xs[i], st)
						if emit {
							out = append(out, v)
						}
						if stop {
							if len(out) > 0 {
								return out
							}
							return halt(Unit)
						}
					}
				}
				if len(out) > 0 {
					return out
				}
				return halt(Unit)
			}
		})
	case planIterate:
		seed, next := dp.seed, dp.fn
		return fromPull(func(*Fiber) Pull {
			state, done := seed, false
			fn, isFn := next.(Fn)
			st := cloneStages(dp.stages)
			return func(fb *Fiber) Value {
				count := 0
				for !done {
					if count == streamChunkSize {
						Check(fb)
						count = 0
					}
					count++
					a := state
					if isFn {
						state = fn(fb, a)
					} else {
						state = Apply(fb, next, a)
					}
					v, emit, stop := stepStages(fb, a, st)
					if stop {
						done = true
					}
					if emit {
						return []Value{v}
					}
				}
				return halt(Unit)
			}
		})
	case planUnfold:
		seed, f := dp.seed, dp.fn
		return fromPull(func(*Fiber) Pull {
			state, done := seed, false
			g, isDirect := f.(DirectOp1)
			st := cloneStages(dp.stages)
			return func(fb *Fiber) Value {
				for !done {
					var res Value
					if isDirect {
						Check(fb)
						res = g(fb, state)
					} else {
						res = Run(fb, Apply(fb, f, state))
					}
					next, ok := some(res)
					if !ok {
						done = true
						return halt(Unit)
					}
					pair := List(next)
					state = pair[1]
					v, emit, stop := stepStages(fb, pair[0], st)
					if stop {
						done = true
					}
					if emit {
						return []Value{v}
					}
				}
				return halt(Unit)
			}
		})
	case planQueue:
		q := dp.q
		return fromPull(func(*Fiber) Pull {
			done := false
			st := cloneStages(dp.stages)
			return func(fb *Fiber) Value {
				for !done {
					Check(fb)
					chunk, ok := q.takeAllChunk(fb)
					if !ok {
						done = true
						return halt(Unit)
					}
					out := make([]Value, 0, len(chunk))
					for _, x := range chunk {
						v, emit, stop := stepStages(fb, x, st)
						if emit {
							out = append(out, v)
						}
						if stop {
							done = true
							break
						}
					}
					if len(out) > 0 {
						return out
					}
				}
				return halt(Unit)
			}
		})
	case planStream:
		if len(dp.stages) == 1 && dp.stages[0].kind == planMapEffect {
			return channelMapEffectChunks(dp.src.channel(), dp.stages[0].fn)
		}
		src := dp.src.channel()
		return fromTransform(func(fb *Fiber, _ Pull, scope *Owner) Pull {
			up := toPullScoped(fb, src, scope)
			done := false
			st := cloneStages(dp.stages)
			return func(fb *Fiber) Value {
				for !done {
					Check(fb)
					chunk := up(fb).([]Value)
					out := make([]Value, 0, len(chunk))
					for _, x := range chunk {
						v, emit, stop := stepStages(fb, x, st)
						if emit {
							out = append(out, v)
						}
						if stop {
							done = true
							break
						}
					}
					if len(out) > 0 {
						return out
					}
				}
				return halt(Unit)
			}
		})
	default:
		return channelEmpty
	}
}

func decomposePlan(s *Stream) (*decomposedPlan, bool) {
	if s.plan == nil {
		return nil, false
	}
	var rev []planStage
	cur := s
	for cur.plan != nil {
		p := cur.plan
		switch p.kind {
		case planEmpty:
			return &decomposedPlan{kind: planEmpty}, true
		case planRange:
			reverseStages(rev)
			return &decomposedPlan{kind: planRange, lo: p.lo, hi: p.hi, stages: rev}, true
		case planList:
			reverseStages(rev)
			return &decomposedPlan{kind: planList, xs: p.xs, stages: rev}, true
		case planIterate:
			reverseStages(rev)
			return &decomposedPlan{kind: planIterate, seed: p.seed, fn: p.fn, stages: rev}, true
		case planUnfold:
			reverseStages(rev)
			return &decomposedPlan{kind: planUnfold, seed: p.seed, fn: p.fn, stages: rev}, true
		case planQueue:
			reverseStages(rev)
			return &decomposedPlan{kind: planQueue, q: p.q, stages: rev}, true
		case planMap, planFilter:
			st := planStage{kind: p.kind, fn: p.fn}
			st.pureFn, _ = p.fn.(Fn)
			rev = append(rev, st)
			cur = p.src
		case planTake, planDrop:
			rev = append(rev, planStage{kind: p.kind, n: p.n})
			cur = p.src
		case planMapEffect:
			st := planStage{kind: planMapEffect, fn: p.fn}
			st.directOp, _ = p.fn.(DirectOp1)
			rev = append(rev, st)
			cur = p.src
		default:
			return nil, false
		}
	}
	if len(rev) == 0 {
		return nil, false
	}
	reverseStages(rev)
	return &decomposedPlan{kind: planStream, src: cur, stages: rev}, true
}

func reverseStages(s []planStage) {
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
}
