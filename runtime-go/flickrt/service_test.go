package flickrt

import (
	"bufio"
	"bytes"
	"io"
	"strings"
	"sync"
	"testing"
)

func performed(who string) Value {
	return Rec("name", Fn(func(*Fiber, Value) Value { return Eff(func(*Fiber) Value { return who }) }))
}

// Each Perform finds the innermost provider where it runs: one provided after
// the last call, and the outer one again once the fiber is back in it.
func TestPerformFindsTheProviderOfEachEnvironment(t *testing.T) {
	key := "test.PerformAgain"
	op := NewOp(key, "name")
	fb := rootFiber()
	fb.env = fb.env.with(key, performed("outer"))
	got := []Value{Perform(fb, op, Unit)}
	for _, who := range []string{"first", "second"} {
		inner := *fb
		inner.env = fb.env.with(key, performed(who))
		got = append(got, Perform(&inner, op, Unit), Perform(fb, op, Unit))
	}
	want := []Value{"outer", "first", "outer", "second", "outer"}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("got %v, want %v", got, want)
		}
	}
}

// Operations whose entries in the cache are the same one take it in turns.
func TestPerformOfOperationsSharingAnEntry(t *testing.T) {
	ops := make([]*Op, len(opCache{})+1)
	fb := rootFiber()
	for i := range ops {
		key := "test.PerformShared" + string(rune('A'+i))
		ops[i] = NewOp(key, "name")
		fb.env = fb.env.with(key, performed(key))
	}
	first, last := ops[0], ops[len(ops)-1]
	if first.slot != last.slot {
		t.Fatalf("slots %d and %d: the test needs a shared one", first.slot, last.slot)
	}
	for range 3 {
		for _, op := range []*Op{first, last} {
			if got := Perform(fb, op, Unit); got != op.key {
				t.Fatalf("%s found %v", op.key, got)
			}
		}
	}
}

// The arm of a handler runs where the handler is: an operation there finds
// the provider around the handler, not the one the body found just before.
func TestPerformInAnArmFindsTheProviderOfTheHandler(t *testing.T) {
	svc := "test.PerformArmService"
	op := NewOp(svc, "name")
	for _, class := range []string{"tail", "abort", "control"} {
		t.Run(class, func(t *testing.T) {
			eff := "test.PerformArm." + class
			ask := NewOp(eff, "ask")
			in := Install{Key: eff}
			arm := func(fb *Fiber) Value { return Perform(fb, op, Unit).(string) }
			switch class {
			case "tail", "abort":
				in.Arms = Rec("ask", Fn(func(*Fiber, Value) Value { return Eff(arm) }))
				if class == "abort" {
					in.Aborts = []string{"ask"}
				}
			case "control":
				in.Arms = Rec("ask", Fn(func(*Fiber, Value) Value {
					return Fn(func(_ *Fiber, resume Value) Value {
						return Eff(func(fb *Fiber) Value { return Run(fb, Apply(fb, resume, arm(fb))) })
					})
				}))
				in.Controls = []Control{{Name: "ask", Arity: 1}}
			}
			fb := rootFiber()
			fb.env = fb.env.with(svc, performed("outer"))
			got := Handle(fb, []Install{in}, Eff(func(fb *Fiber) Value {
				inner := *fb
				inner.env = fb.env.with(svc, performed("inner"))
				before := Perform(&inner, op, Unit).(string)
				asked := Perform(&inner, ask, Unit).(string)
				return before + " " + asked + " " + Perform(&inner, op, Unit).(string)
			}), nil, nil)
			want := "inner outer inner"
			if class == "abort" {
				want = "outer"
			}
			if got != want {
				t.Fatalf("got %q, want %q", got, want)
			}
		})
	}
}

// A fiber's cache is its own: two fibers that run the same operation, each
// in its own environment, find each its own provider, in turn and at once.
func TestPerformInFibersOfTheirOwn(t *testing.T) {
	key := "test.PerformFibers"
	op := NewOp(key, "name")
	fibers := make([]*Fiber, 2)
	for i, who := range []string{"left", "right"} {
		fibers[i] = &Fiber{state: newState(), env: (*env)(nil).with(key, performed(who))}
	}
	done := make(chan bool)
	for i, fb := range fibers {
		go func() {
			ok := true
			for range 1000 {
				ok = ok && Perform(fb, op, Unit) == []string{"left", "right"}[i]
			}
			done <- ok
		}()
	}
	if !<-done || !<-done {
		t.Fatal("a fiber found the other's provider")
	}
}

// Perform makes nothing of its own: what an implementation makes is all a
// call allocates.
func TestPerformAllocatesNothingOfItsOwn(t *testing.T) {
	key := "test.PerformAllocs"
	op := NewOp(key, "name")
	task := Eff(func(*Fiber) Value { return Unit })
	fb := rootFiber()
	fb.env = fb.env.with(key, Rec("name", Fn(func(*Fiber, Value) Value { return task })))
	if n := testing.AllocsPerRun(100, func() { Perform(fb, op, Unit) }); n != 0 {
		t.Fatalf("Perform allocates %v times", n)
	}
}

func withTestStdout(t *testing.T, w io.Writer, single bool) {
	t.Helper()
	outMu.Lock()
	prevOut := stdout
	prevConcurrent := concurrent.Load()
	prevSingle := stdoutSingle.Load()
	stdout = bufio.NewWriterSize(w, 64<<10)
	concurrent.Store(false)
	stdoutSingle.Store(single)
	outMu.Unlock()
	t.Cleanup(func() {
		outMu.Lock()
		stdout = prevOut
		stdoutSingle.Store(prevSingle)
		concurrent.Store(prevConcurrent)
		outMu.Unlock()
	})
}

func TestPerformHostConsoleAndDirectOpsZeroAllocs(t *testing.T) {
	for _, single := range []bool{false, true} {
		name := "locked"
		if single {
			name = "single_fiber"
		}
		t.Run(name, func(t *testing.T) {
			withTestStdout(t, io.Discard, single)
			fb := rootFiber()
			fb.env = liveHostEnv(nil)
			op := NewOp("Host.Console", "stdout_line")
			// Warm opCache and hostConsole lazy record before measuring.
			Perform1(fb, op, "warm")
			if n := testing.AllocsPerRun(1000, func() { Perform1(fb, op, "line") }); n != 0 {
				t.Fatalf("Perform1(Host.Console.stdout_line) allocated %v/op, want 0", n)
			}
		})
	}

	t.Run("direct_op_0_1_2", func(t *testing.T) {
		key := "test.DirectOpAllocs"
		op0 := NewOp(key, "zero")
		op1 := NewOp(key, "one")
		op2 := NewOp(key, "two")
		fb := rootFiber()
		fb.env = fb.env.with(key, Rec(
			"zero", DirectOp0(func(*Fiber) Value { return Unit }),
			"one", DirectOp1(func(_ *Fiber, a Value) Value { return a }),
			"two", DirectOp2(func(_ *Fiber, a, _ Value) Value { return a }),
		))
		Perform0(fb, op0)
		Perform1(fb, op1, Unit)
		Perform2(fb, op2, Unit, Unit)
		if n := testing.AllocsPerRun(1000, func() { Perform0(fb, op0) }); n != 0 {
			t.Fatalf("Perform0 allocated %v/op, want 0", n)
		}
		if n := testing.AllocsPerRun(1000, func() { Perform1(fb, op1, Unit) }); n != 0 {
			t.Fatalf("Perform1 allocated %v/op, want 0", n)
		}
		if n := testing.AllocsPerRun(1000, func() { Perform2(fb, op2, Unit, Unit) }); n != 0 {
			t.Fatalf("Perform2 allocated %v/op, want 0", n)
		}
	})
}

func TestStdoutLineWellFormedAndStderrFlushesStdout(t *testing.T) {
	var buf bytes.Buffer
	withTestStdout(t, &buf, true)
	fb := rootFiber()
	fb.env = liveHostEnv(nil)
	op := NewOp("Host.Console", "stdout_line")
	Perform1(fb, op, "hello")
	Perform1(fb, op, "bad\xed\xa0\x80surrogate")
	if buf.Len() != 0 {
		t.Fatalf("expected buffered stdout before flush, got %q", buf.String())
	}
	// StderrLine must flush buffered stdout first.
	StderrLine("")
	want := "hello\nbad\ufffdsurrogate\n"
	if got := buf.String(); got != want {
		t.Fatalf("stdout = %q, want %q", got, want)
	}
}

func TestFirstClassOperationAndDirectOpCompatibility(t *testing.T) {
	var buf bytes.Buffer
	withTestStdout(t, &buf, false)
	fb := rootFiber()
	fb.env = liveHostEnv(nil)

	// First-class Operation(Host.Console.stdout_line) returns a deferred Eff on Apply.
	opFn := Operation("Host.Console", "stdout_line", 1)
	task := Apply(fb, opFn, "deferred")
	outMu.Lock()
	flushStdout()
	outMu.Unlock()
	if buf.Len() != 0 {
		t.Fatalf("Operation executed eagerly on Apply: %q", buf.String())
	}
	Run(fb, task)
	Run(fb, task)
	outMu.Lock()
	flushStdout()
	outMu.Unlock()
	if got := buf.String(); got != "deferred\ndeferred\n" {
		t.Fatalf("Operation task ran as %q, want %q", got, "deferred\ndeferred\n")
	}

	// First-class DirectOp1 and DirectOp2 via Apply, partial Apply, and Apply2.
	calls := 0
	d1 := DirectOp1(func(_ *Fiber, x Value) Value {
		calls++
		return x.(string) + "!"
	})
	d2 := DirectOp2(func(_ *Fiber, a, b Value) Value {
		calls++
		return a.(string) + ":" + b.(string)
	})
	t1 := Apply(fb, d1, "hi")
	p2 := Apply(fb, d2, "left")
	t2a := Apply(fb, p2, "right")
	t2b := Apply2(fb, d2, "x", "y")
	if calls != 0 {
		t.Fatalf("DirectOp executed before Run (%d calls)", calls)
	}
	if got := Run(fb, t1); got != "hi!" {
		t.Fatalf("Run(Apply(DirectOp1)) = %v, want hi!", got)
	}
	if got := Run(fb, t2a); got != "left:right" {
		t.Fatalf("Run(Apply(Apply(DirectOp2))) = %v, want left:right", got)
	}
	if got := Run(fb, t2b); got != "x:y" {
		t.Fatalf("Run(Apply2(DirectOp2)) = %v, want x:y", got)
	}
	// Comparing DirectOp values must not panic (functions compare false).
	if equalValues(d1, d1, false) || equalValues(d2, d2, false) || identical(d1, d1) || identical(d2, d2) {
		t.Fatal("DirectOp equality/identity should return false")
	}
}

func TestProvideAndHandleOverrideHostConsoleAndDirectOps(t *testing.T) {
	var liveBuf bytes.Buffer
	withTestStdout(t, &liveBuf, false)
	fb := rootFiber()
	fb.env = liveHostEnv(nil)
	stdoutOp := NewOp("Host.Console", "stdout_line")

	Perform1(fb, stdoutOp, "before")

	var captured []string
	override := LayerSucceed("Host.Console", Rec(
		"stdout_line", DirectOp1(func(_ *Fiber, text Value) Value {
			captured = append(captured, "outer:"+text.(string))
			return Unit
		}),
		"stderr_line", DirectOp1(func(*Fiber, Value) Value { return Unit }),
		"stdout_write", DirectOp1(func(*Fiber, Value) Value { return Unit }),
	))
	nested := LayerSucceed("Host.Console", Rec(
		"stdout_line", DirectOp1(func(_ *Fiber, text Value) Value {
			captured = append(captured, "inner:"+text.(string))
			return Unit
		}),
		"stderr_line", DirectOp1(func(*Fiber, Value) Value { return Unit }),
		"stdout_write", DirectOp1(func(*Fiber, Value) Value { return Unit }),
	))

	Provide(fb, override, Eff(func(fb *Fiber) Value {
		Perform1(fb, stdoutOp, "a")
		Provide(fb, nested, Eff(func(fb *Fiber) Value {
			Perform1(fb, stdoutOp, "b")
			// Handle with a DirectOp1 tail arm intercepting Host.Console.stdout_line.
			Handle(fb, []Install{{
				Key: "Host.Console",
				Arms: Rec("stdout_line", DirectOp1(func(fb *Fiber, text Value) Value {
					// Runs in handler's environment (nested), forwarding with prefix.
					return Perform1(fb, stdoutOp, "handled("+text.(string)+")")
				})),
			}}, Eff(func(fb *Fiber) Value {
				Perform1(fb, stdoutOp, "c")
				return Unit
			}), nil, nil)
			return Unit
		}))
		Perform1(fb, stdoutOp, "d")
		return Unit
	}))

	Perform1(fb, stdoutOp, "after")
	outMu.Lock()
	flushStdout()
	outMu.Unlock()

	if got := liveBuf.String(); got != "before\nafter\n" {
		t.Fatalf("live stdout = %q, want %q", got, "before\nafter\n")
	}
	wantCaptured := []string{"outer:a", "inner:b", "inner:handled(c)", "outer:d"}
	if strings.Join(captured, ",") != strings.Join(wantCaptured, ",") {
		t.Fatalf("captured = %v, want %v", captured, wantCaptured)
	}

	// DirectOp2 works in Handle tail and abort arms.
	svc := "test.DirectHandle2"
	op2 := NewOp(svc, "combine")
	gotTail := Handle(fb, []Install{{
		Key: svc,
		Arms: Rec("combine", DirectOp2(func(_ *Fiber, a, b Value) Value {
			return a.(string) + "+" + b.(string)
		})),
	}}, Eff(func(fb *Fiber) Value {
		return Perform2(fb, op2, "p", "q")
	}), nil, nil)
	if gotTail != "p+q" {
		t.Fatalf("Handle DirectOp2 tail = %v, want p+q", gotTail)
	}
	gotAbort := Handle(fb, []Install{{
		Key: svc,
		Arms: Rec("combine", DirectOp2(func(_ *Fiber, a, b Value) Value {
			return "aborted:" + a.(string) + "+" + b.(string)
		})),
		Aborts: []string{"combine"},
	}}, Eff(func(fb *Fiber) Value {
		Perform2(fb, op2, "x", "y")
		return "unreachable"
	}), nil, nil)
	if gotAbort != "aborted:x+y" {
		t.Fatalf("Handle DirectOp2 abort = %v, want aborted:x+y", gotAbort)
	}
}

type syncBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *syncBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.Write(p)
}

func (b *syncBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

func TestStdoutLineSingleToMultiFiberTransitionRaceFree(t *testing.T) {
	var sink syncBuffer
	withTestStdout(t, &sink, true)
	fb := rootFiber()
	fb.env = liveHostEnv(nil)
	owner := newOwner()
	fb.owner = owner
	op := NewOp("Host.Console", "stdout_line")

	// Single-fiber writes before any child fiber starts (unlocked fast path).
	const singleLines = 200
	for range singleLines {
		Perform1(fb, op, "single")
	}

	// Transition to multi-fiber concurrent writers via fork().
	const workers = 8
	const perWorker = 250
	children := make([]*child, 0, workers)
	for range workers {
		// Launch children concurrently writing to Host.Console.stdout_line.
		c := fork(fb, owner, Eff(func(childFb *Fiber) Value {
			for range perWorker {
				Perform1(childFb, op, "worker")
			}
			return Unit
		}), nil)
		children = append(children, c)
	}
	// Parent also writes concurrently after fork().
	for range perWorker {
		Perform1(fb, op, "parent")
	}
	for _, c := range children {
		<-c.done
	}
	outMu.Lock()
	flushStdout()
	outMu.Unlock()

	lines := strings.Split(strings.TrimSuffix(sink.String(), "\n"), "\n")
	wantTotal := singleLines + (workers+1)*perWorker
	if len(lines) != wantTotal {
		t.Fatalf("got %d lines, want %d", len(lines), wantTotal)
	}
	for i, line := range lines {
		if line != "single" && line != "worker" && line != "parent" {
			t.Fatalf("corrupted line %d: %q", i, line)
		}
	}
}
