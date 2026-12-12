package flickrt

// Fused pull-based plan runners for run_fold, run_collect, run_drain,
// run_sum, run_count, and run_head.

func stepStages(fb *Fiber, v Value, stages []planStage) (Value, bool, bool) {
	stop := false
	for i := range stages {
		st := &stages[i]
		switch st.kind {
		case planMap:
			if st.pureFn != nil {
				v = st.pureFn(fb, v)
			} else {
				v = Apply(fb, st.fn, v)
			}
		case planFilter:
			var keep bool
			if st.pureFn != nil {
				keep = st.pureFn(fb, v).(bool)
			} else {
				keep = Apply(fb, st.fn, v).(bool)
			}
			if !keep {
				return nil, false, stop
			}
		case planDrop:
			if st.n > 0 {
				st.n--
				return nil, false, stop
			}
		case planTake:
			if st.n <= 0 {
				return nil, false, true
			}
			st.n--
			if st.n == 0 {
				stop = true
			}
		case planMapEffect:
			if st.directOp != nil {
				Check(fb)
				v = st.directOp(fb, v)
			} else {
				v = Run(fb, Apply(fb, st.fn, v))
			}
		}
	}
	return v, true, stop
}

func drivePlan(fb *Fiber, dp *decomposedPlan, sink func(Value) bool) {
	Check(fb)
	if dp.kind == planEmpty || hasZeroTake(dp.stages) {
		return
	}
	switch dp.kind {
	case planRange:
		lo, hi := int64(dp.lo), int64(dp.hi)
		for x := lo; x <= hi; {
			Check(fb)
			end := min(hi, x+streamChunkSize-1)
			for ; x <= end; x++ {
				v, emit, stop := stepStages(fb, int32(x), dp.stages)
				if emit && sink(v) {
					return
				}
				if stop {
					return
				}
			}
		}
	case planList:
		xs := dp.xs
		for i := 0; i < len(xs); {
			Check(fb)
			end := min(len(xs), i+streamChunkSize)
			for ; i < end; i++ {
				v, emit, stop := stepStages(fb, xs[i], dp.stages)
				if emit && sink(v) {
					return
				}
				if stop {
					return
				}
			}
		}
	case planIterate:
		state := dp.seed
		fn, isFn := dp.fn.(Fn)
		count := 0
		for {
			if count == streamChunkSize {
				Check(fb)
				count = 0
			}
			count++
			a := state
			if isFn {
				state = fn(fb, a)
			} else {
				state = Apply(fb, dp.fn, a)
			}
			v, emit, stop := stepStages(fb, a, dp.stages)
			if emit && sink(v) {
				return
			}
			if stop {
				return
			}
		}
	case planUnfold:
		state := dp.seed
		g, isDirect := dp.fn.(DirectOp1)
		for {
			var res Value
			if isDirect {
				Check(fb)
				res = g(fb, state)
			} else {
				res = Run(fb, Apply(fb, dp.fn, state))
			}
			next, ok := some(res)
			if !ok {
				return
			}
			pair := List(next)
			state = pair[1]
			v, emit, stop := stepStages(fb, pair[0], dp.stages)
			if emit && sink(v) {
				return
			}
			if stop {
				return
			}
		}
	case planQueue:
		for {
			Check(fb)
			chunk, ok := dp.q.takeAllChunk(fb)
			if !ok {
				return
			}
			for _, x := range chunk {
				v, emit, stop := stepStages(fb, x, dp.stages)
				if emit && sink(v) {
					return
				}
				if stop {
					return
				}
			}
		}
	case planStream:
		scope := newOwner()
		_, cause := catch(func() Value {
			pull := dp.src.channel().transform(fb, haltPull, scope)
			catchDone(fb, func(fb *Fiber) Value {
				for {
					Check(fb)
					chunk := pull(fb).([]Value)
					for _, x := range chunk {
						v, emit, stop := stepStages(fb, x, dp.stages)
						if emit && sink(v) {
							return Unit
						}
						if stop {
							return Unit
						}
					}
				}
			}, func(*Fiber, Value) Value { return nil })
			return Unit
		})
		if cause = scope.close(fb, cause); cause != nil {
			panic(&Failure{cause})
		}
	}
}

// runPlanFoldRange handles the common range -> [map, filter | mapEffect] -> fold
// pipelines without indirect sink closures.
func runPlanFoldRange(fb *Fiber, lo, hi int32, stages []planStage, initial, f Value) (Value, bool) {
	f2, isFn2 := f.(Fn2)
	if !isFn2 {
		return nil, false
	}
	acc := initial
	low, high := int64(lo), int64(hi)
	switch len(stages) {
	case 0:
		Check(fb)
		for x := low; x <= high; {
			Check(fb)
			end := min(high, x+streamChunkSize-1)
			for ; x <= end; x++ {
				acc = f2(fb, acc, int32(x))
			}
		}
		return acc, true
	case 1:
		st := stages[0]
		if st.kind == planMap && st.pureFn != nil {
			Check(fb)
			m := st.pureFn
			for x := low; x <= high; {
				Check(fb)
				end := min(high, x+streamChunkSize-1)
				for ; x <= end; x++ {
					acc = f2(fb, acc, m(fb, int32(x)))
				}
			}
			return acc, true
		}
		if st.kind == planMapEffect && st.directOp != nil {
			Check(fb)
			g := st.directOp
			for x := low; x <= high; {
				end := min(high, x+streamChunkSize-1)
				for ; x <= end; x++ {
					Check(fb)
					acc = f2(fb, acc, g(fb, int32(x)))
				}
			}
			return acc, true
		}
	case 2:
		if stages[0].kind == planMap && stages[0].pureFn != nil &&
			stages[1].kind == planFilter && stages[1].pureFn != nil {
			Check(fb)
			m, p := stages[0].pureFn, stages[1].pureFn
			for x := low; x <= high; {
				Check(fb)
				end := min(high, x+streamChunkSize-1)
				for ; x <= end; x++ {
					v := m(fb, int32(x))
					if p(fb, v).(bool) {
						acc = f2(fb, acc, v)
					}
				}
			}
			return acc, true
		}
	}
	return nil, false
}

func runPlanFold(fb *Fiber, dp *decomposedPlan, initial, f Value) Value {
	if dp.kind == planRange {
		if out, ok := runPlanFoldRange(fb, dp.lo, dp.hi, dp.stages, initial, f); ok {
			return out
		}
	}
	if dp.kind == planQueue && len(dp.stages) == 0 {
		acc := initial
		if f2, ok := f.(Fn2); ok {
			Check(fb)
			for {
				Check(fb)
				chunk, ok := dp.q.takeAllChunk(fb)
				if !ok {
					return acc
				}
				for _, x := range chunk {
					acc = f2(fb, acc, x)
				}
			}
		}
	}
	acc := initial
	if f2, ok := f.(Fn2); ok {
		drivePlan(fb, dp, func(v Value) bool {
			acc = f2(fb, acc, v)
			return false
		})
		return acc
	}
	drivePlan(fb, dp, func(v Value) bool {
		acc = Apply2(fb, f, acc, v)
		return false
	})
	return acc
}

func runPlanCollect(fb *Fiber, dp *decomposedPlan) Value {
	out := []Value{}
	drivePlan(fb, dp, func(v Value) bool {
		out = append(out, v)
		return false
	})
	return out
}

func runPlanDrain(fb *Fiber, dp *decomposedPlan) Value {
	drivePlan(fb, dp, func(Value) bool { return false })
	return Unit
}

func runPlanSum(fb *Fiber, dp *decomposedPlan) Value {
	sum := 0.0
	drivePlan(fb, dp, func(v Value) bool {
		sum += v.(float64)
		return false
	})
	return sum
}

func runPlanCount(fb *Fiber, dp *decomposedPlan) Value {
	n := int32(0)
	drivePlan(fb, dp, func(Value) bool {
		n++
		return false
	})
	return n
}

func runPlanHead(fb *Fiber, dp *decomposedPlan) Value {
	res := None
	drivePlan(fb, dp, func(v Value) bool {
		res = Some(v)
		return true
	})
	return res
}
