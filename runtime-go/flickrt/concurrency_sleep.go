package flickrt

import "time"

// timeoutAfter is the task's result, or `late()` when `millis` pass first,
// the task interrupted and awaited.
func timeoutAfter(fb *Fiber, millis Value, task Value, done func(Value) Value, late func() Value) Value {
	timer, cancel := clockOf(fb).timer(time.Duration(millis.(float64) * float64(time.Millisecond)))
	defer cancel()
	c := fork(fb, fb.owner, task, nil)
	switch firstClosed(fb, c.done, timer, signalOf(fb)) {
	case 0:
		return done(c.result())
	case 1:
		stop(fb, c)
		return late()
	}
	stop(fb, c)
	panic(fb.state.stopped())
}

var timeoutError onFirstUse[Value]

func Timeout(fb *Fiber, millis, task Value) Value {
	return timeoutAfter(fb, millis, task, func(v Value) Value { return v }, func() Value {
		return Fail(timeoutError.get(func() Value { return NewData(Tag("Std.Base.TimeoutError.TimeoutError")) }))
	})
}

func TimeoutOption(fb *Fiber, millis, task Value) Value {
	return timeoutAfter(fb, millis, task, Some, func() Value { return None })
}

// sleep blocks for `d` of the fiber's clock.
func sleep(fb *Fiber, d time.Duration) {
	ch, cancel := clockOf(fb).timer(d)
	defer cancel()
	wait(fb, ch)
}

// sleepFor sleeps for a duration: one that is not positive yields, an
// infinite one never ends.
func sleepFor(fb *Fiber, d *Duration) {
	switch {
	case !DurationIsPositive(d).(bool):
		EffectYieldNow(fb)
	case d.infinite():
		wait(fb, nil)
	default:
		sleep(fb, idleDuration(d))
	}
}

// EffectSleep is `Effect.sleep duration`.
func EffectSleep(fb *Fiber, d Value) Value {
	sleepFor(fb, dur(d))
	return Unit
}
