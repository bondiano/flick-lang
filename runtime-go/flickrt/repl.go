package flickrt

import (
	"os"
	"os/signal"
	"strings"
	"syscall"
)

// ReplOutcome classifies the result of running a REPL phrase inside a root
// fiber so replay-mode Go sessions can report typed values, typed errors,
// unhandled effects, defects, and finalized interruptions over the session
// protocol without terminating the process early.
type ReplOutcome struct {
	Kind       string
	Value      Value
	ErrorValue Value
	ErrorText  string
	Effect     string
	Op         string
	Message    string
	Finalized  bool
}

// RunRepl executes fn inside a root fiber with live host services, root owner
// finalization, and SIGINT/SIGTERM interruption relay.
func RunRepl(fn func(*Fiber) Value) ReplOutcome {
	fb := rootFiber()
	fb.env = liveHostEnv(fb.env)

	signals := make(chan os.Signal, 1)
	signal.Notify(signals, os.Interrupt, syscall.SIGTERM)
	done := make(chan struct{})
	go func() {
		select {
		case <-signals:
			fb.state.interrupt(0)
		case <-done:
		}
	}()

	val, cause := catch(func() Value {
		return region(fb, func(fb *Fiber, _ *Owner) Value {
			return fn(fb)
		})
	})
	close(done)
	signal.Stop(signals)
	outMu.Lock()
	flushStdout()
	outMu.Unlock()

	if cause == nil {
		return ReplOutcome{Kind: "value", Value: val}
	}
	if cause.has(causeInterrupt) && !cause.has(causeFail) && !cause.has(causeDie) {
		return ReplOutcome{Kind: "interrupted", Finalized: true}
	}
	for _, r := range cause.reasons() {
		if r.kind == causeFail {
			text, _ := Show(r.err).(string)
			return ReplOutcome{Kind: "typed_error", ErrorValue: r.err, ErrorText: text}
		}
	}
	for _, r := range cause.reasons() {
		if r.kind == causeDie {
			firstLine := r.defect
			if nl := strings.IndexByte(firstLine, '\n'); nl >= 0 {
				firstLine = firstLine[:nl]
			}
			if eff, ok := strings.CutPrefix(firstLine, "Service not found: "); ok {
				return ReplOutcome{
					Kind:   "unhandled_effect",
					Effect: strings.TrimSpace(eff),
					Op:     "perform",
				}
			}
			msg := strings.TrimSpace(r.defect)
			if msg == "" {
				msg = strings.TrimSpace(report(cause))
			}
			return ReplOutcome{Kind: "fault", Message: msg}
		}
	}
	return ReplOutcome{Kind: "fault", Message: strings.TrimSpace(report(cause))}
}
