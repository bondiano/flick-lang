package flickrt

import (
	"bufio"
	"os"
	"os/signal"
	"runtime"
	"runtime/debug"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
)

var (
	outMu  sync.Mutex // fibers write from many goroutines
	stdout *bufio.Writer
)

func outWriter() *bufio.Writer {
	if stdout == nil {
		stdout = bufio.NewWriterSize(os.Stdout, 64<<10)
	}
	return stdout
}

func flushStdout() {
	if stdout != nil && stdout.Buffered() > 0 {
		stdout.Flush()
	}
}

// idle writes out what stdout holds before a fiber blocks, so what a
// program printed shows while it waits, as on Node.
func idle() {
	outMu.Lock()
	flushStdout()
	outMu.Unlock()
}

// StdoutLine writes a line to stdout.
func StdoutLine(text string) Value {
	t := wellFormed(text)
	if stdoutSingle.Load() {
		w := outWriter()
		w.WriteString(t)
		w.WriteByte('\n')
		return Unit
	}
	outMu.Lock()
	w := outWriter()
	w.WriteString(t)
	w.WriteByte('\n')
	if concurrent.Load() {
		w.Flush()
	}
	outMu.Unlock()
	return Unit
}

// StdoutWrite writes text to stdout without a line break.
func StdoutWrite(text string) Value {
	t := wellFormed(text)
	if stdoutSingle.Load() {
		outWriter().WriteString(t)
		return Unit
	}
	outMu.Lock()
	w := outWriter()
	w.WriteString(t)
	// a long-running program's lines show as they come once fibers run beside main
	if concurrent.Load() && strings.HasSuffix(t, "\n") {
		w.Flush()
	}
	outMu.Unlock()
	return Unit
}

// StderrLine writes a line to stderr, after what stdout holds so far.
func StderrLine(text string) Value {
	outMu.Lock()
	flushStdout()
	os.Stderr.WriteString(wellFormed(text) + "\n")
	outMu.Unlock()
	return Unit
}

// PlatformArgs is the arguments of the program.
func PlatformArgs() Value {
	out := make([]Value, len(os.Args)-1)
	for i, a := range os.Args[1:] {
		out[i] = a
	}
	return out
}

// PlatformEnv is the environment variable `name`, if set.
func PlatformEnv(name string) Opt[string] {
	if v, ok := os.LookupEnv(name); ok {
		return Opt[string]{Val: v, Ok: true}
	}
	return Opt[string]{}
}

// PlatformVars is every environment variable, as pairs of its name and
// value.
func PlatformVars() Value {
	env := os.Environ()
	out := make([]Value, 0, len(env))
	for _, kv := range env {
		if k, v, ok := strings.Cut(kv, "="); ok {
			out = append(out, []Value{k, v})
		}
	}
	return out
}

// hostEnvironment is the fiber's `Host.Environment`: what a std function
// reads of the environment by default goes through it, so a fake one
// answers.
func hostEnvironment(fb *Fiber) *Record {
	impl, ok := fb.env.get("Host.Environment")
	if !ok {
		panic(Defect{"Service not found: Host.Environment"})
	}
	return record(impl)
}

// hostEnv is `Host.Environment.env name`, "" when the variable is unset.
func hostEnv(fb *Fiber, name string) string {
	if v := Run(fb, Apply(fb, hostEnvironment(fb).Get("env"), name)); isSome(v) {
		return value(v).(string)
	}
	return ""
}

// hostVars is `Host.Environment.vars ()`.
func hostVars(fb *Fiber) Value { return Run(fb, Apply(fb, hostEnvironment(fb).Get("vars"), Unit)) }

// Todo is `todo`: code not written yet fails when it runs.
func Todo(message Value) Value { panic(Defect{"Error: " + message.(string)}) }

// RaiseDefect is the kernel's defect: pure code that stops with `message`.
func RaiseDefect(message Value) Value { panic(Defect{"Error: " + message.(string)}) }

// Assert is a failing `let assert`: its place and message, and the value
// it missed.
func Assert(message, value Value) Value {
	panic(Defect{"Error: " + message.(string) + ": " + Format(value)})
}

// Echo is `echo`: shows a value and where it was echoed, and returns it.
func Echo(location, value Value) Value {
	StderrLine(location.(string) + " " + Format(value))
	return value
}

// Format shows any value for debugging.
func Format(v Value) string {
	switch x := asData(v).(type) {
	case []Value:
		out := "["
		for i, e := range x {
			if i > 0 {
				out += ","
			}
			out += Format(e)
		}
		return out + "]"
	case *Data:
		out := "{\"_tag\":" + QuoteJSON(x.Tag)
		for i, f := range x.Fields() {
			out += "," + QuoteJSON(nativeField(x.Tag, i)) + ":" + Format(f)
		}
		return out + "}"
	case RecordView:
		out := "{"
		for i, k := range x.Keys() {
			if i > 0 {
				out += ","
			}
			out += QuoteJSON(k) + ":" + Format(x.At(i))
		}
		return out + "}"
	}
	return Show(v).(string)
}

type hostEntry struct {
	key    string
	record onFirstUse[*Record]
	make   func() *Record
}

var (
	rootHostEnv       = env{root: true}
	hostConsole       onFirstUse[*Record]
	hostEnvRecord     onFirstUse[*Record]
	hostArgsRecord    onFirstUse[*Record]
	hostProviders     [4]hostEntry
	hostProviderCount int
)

func registerHost(key string, make func() *Record) bool {
	hostProviders[hostProviderCount].key = key
	hostProviders[hostProviderCount].make = make
	hostProviderCount++
	return true
}

func hostRecord(key string) *Record {
	switch key {
	case "Host.Console":
		return hostConsole.get(func() *Record {
			return record(Rec(
				"stdout_line", DirectOp1(func(_ *Fiber, text Value) Value {
					return StdoutLine(text.(string))
				}),
				"stderr_line", DirectOp1(func(_ *Fiber, text Value) Value {
					return StderrLine(text.(string))
				}),
				"stdout_write", DirectOp1(func(_ *Fiber, text Value) Value {
					return StdoutWrite(text.(string))
				}),
			))
		})
	case "Host.Environment":
		return hostEnvRecord.get(func() *Record {
			return record(Rec(
				"env", DirectOp1(func(_ *Fiber, name Value) Value {
					return BoxOptString(PlatformEnv(name.(string)))
				}),
				"vars", DirectOp1(func(_ *Fiber, _ Value) Value {
					return PlatformVars()
				}),
			))
		})
	case "Host.Arguments":
		return hostArgsRecord.get(func() *Record {
			return record(Rec(
				"args", DirectOp1(func(_ *Fiber, _ Value) Value {
					return PlatformArgs()
				}),
			))
		})
	}
	for i := 0; i < hostProviderCount; i++ {
		if hostProviders[i].key == key {
			return hostProviders[i].record.get(hostProviders[i].make)
		}
	}
	return nil
}

func liveHostEnv(e *env) *env {
	if e == nil {
		return &rootHostEnv
	}
	return &env{next: e, root: true}
}

var (
	mainFiber   atomic.Pointer[Fiber]
	stoppedSig  atomic.Value // the signal that interrupted main
	signalsOnce sync.Once
)

// armSignals installs SIGINT and SIGTERM interception for main once a program
// blocks, forks a fiber, registers owner cleanup, or runs enough checkpoints
// to outlive immediate startup.
func armSignals() {
	fb := mainFiber.Load()
	if fb == nil {
		return
	}
	signalsOnce.Do(func() {
		signals := make(chan os.Signal, 1)
		signal.Notify(signals, os.Interrupt, syscall.SIGTERM)
		go func(s *fiberState) {
			sig := <-signals
			stoppedSig.Store(sig)
			s.interrupt(0)
		}(fb.state)
	})
}

// Main runs the program: `run` starts `main` in the root fiber, under the
// root owner. SIGINT and SIGTERM interrupt it, and the owner closes as
// after any end. The exit code is the JS runner's.
func Main(run func(*Fiber)) {
	// a Flick program allocates many small values: collecting at 4x the
	// live heap instead of 2x costs megabytes and saves a third of the CPU
	// a busy server spends; GOGC set by the user wins
	if _, set := os.LookupEnv("GOGC"); !set {
		debug.SetGCPercent(400)
	}
	fb := rootFiber()
	fb.env = liveHostEnv(fb.env)
	mainFiber.Store(fb)
	allocated := startMemoryLog()
	if !concurrent.Load() {
		stdoutSingle.Store(true)
	}
	_, cause := catch(func() Value {
		return region(fb, func(fb *Fiber, owner *Owner) Value {
			if tracing {
				traceOpen(owner, nil, "main")
			}
			run(fb)
			return Unit
		})
	})
	s, _ := stoppedSig.Load().(os.Signal)
	rootDefects.mu.Lock()
	if tracing {
		traceEvent("exit", "x", traceExit(cause))
	}
	code := conclude(cause, s, rootDefects.causes)
	rootDefects.mu.Unlock()
	outMu.Lock()
	flushStdout()
	outMu.Unlock()
	writeMemoryLog(allocated)
	os.Exit(code)
}

// conclude reports how main ended, as the JS runner's `conclude`: the
// failures of supervisors, then main's; 130 or 143 when only a signal
// stopped it.
func conclude(cause *Cause, s os.Signal, supervisors []*Cause) int {
	write := func(text string) {
		outMu.Lock()
		flushStdout()
		outMu.Unlock()
		os.Stderr.WriteString(text)
	}
	for _, c := range supervisors {
		write("error: a supervisor failed\n" + pretty(c) + "\n")
	}
	if cause == nil {
		if len(supervisors) > 0 {
			return 1
		}
		return 0
	}
	if cause.has(causeInterrupt) && !cause.has(causeFail) && !cause.has(causeDie) {
		if s != nil && len(supervisors) == 0 {
			if s == os.Interrupt {
				return 130
			}
			return 143
		}
		if s == nil {
			write("error: main was interrupted\n")
		}
		return 1
	}
	write(report(cause) + "\n")
	return 1
}

// flickSource is the path the `//line` directive of the file of `function`
// gives: `-trimpath` puts the import path of its package before it, and of the
// package `main` the name of the Go module.
func flickSource(function, file string) string {
	file = strings.TrimPrefix(file, "flick.app/")
	if name, ok := strings.CutPrefix(function, "flick.app/"); ok {
		name, _, _ = strings.Cut(name, ".")
		file = strings.TrimPrefix(file, name+"/")
	}
	return file
}

// flickFrames is the Flick source lines of the stack a defect unwinds, as
// the `//line` directives of the generated code name them; called while
// the panic's frames are still on the stack.
func flickFrames() string {
	pcs := make([]uintptr, 256)
	frames := runtime.CallersFrames(pcs[:runtime.Callers(2, pcs)])
	var out strings.Builder
	last := ""
	for {
		frame, more := frames.Next()
		file := flickSource(frame.Function, frame.File)
		if strings.HasSuffix(file, ".fl") || strings.HasPrefix(file, "<repl:") {
			at := "    at " + file + ":" + strconv.Itoa(frame.Line) + "\n"
			if at != last {
				out.WriteString(at)
				last = at
			}
		}
		if !more {
			return out.String()
		}
	}
}
