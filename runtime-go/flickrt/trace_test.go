package flickrt

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A traced scope writes its open, the finalizer Flick adds, its close
// phases and the finalizer's run, one JSON object per line.
func TestATracedScopeWritesItsSteps(t *testing.T) {
	path := filepath.Join(t.TempDir(), "trace")
	tracePath, tracing, traceFile = path, true, nil
	defer func() {
		_ = traceFile.Close()
		tracePath, tracing, traceFile = "", false, nil
	}()
	fb := rootFiber()
	Scope(fb, func(fb *Fiber, _, _ Value) Value {
		return AddFinalizer(fb, Eff(func(*Fiber) Value { return Unit }))
	})
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSpace(string(text)), "\n")
	want := []string{`{"e":"open","o":`, `{"e":"fin",`, `"c":"C0"}`, `"c":"C5"}`, `{"e":"run",`, `"c":"C6"}`}
	at := 0
	for _, line := range lines {
		if at < len(want) && strings.Contains(line, want[at]) {
			at++
		}
	}
	if at != len(want) || !strings.HasSuffix(lines[0], `"p":0,"k":"scope"}`) {
		t.Errorf("the steps in order: found %d of %d in\n%s", at, len(want), text)
	}
}

// A finalizer names the binding that added it and, when Flick code passed
// the owner evidence, the Flick line of that call, as the `//line`
// directives of the generated code name it.
func TestAFinalizerNamesItsBindingAndSite(t *testing.T) {
	path := filepath.Join(t.TempDir(), "trace")
	tracePath, tracing, traceFile = path, true, nil
	defer func() {
		_ = traceFile.Close()
		tracePath, tracing, traceFile = "", false, nil
	}()
	unit := Eff(func(*Fiber) Value { return Unit })
	Scope(rootFiber(), func(fb *Fiber, owner, _ Value) Value {
		fb = WithOwnerEvidence(fb, owner)
		AddFinalizer(fb, unit)
		// noting the site changes nothing a program sees: the fiber stays the same one
		if fromFlick(fb, owner) != fb {
			t.Error("a traced call that keeps the owner made another fiber")
		}
		return AcquireRelease(fb, unit, Fn(func(*Fiber, Value) Value { return unit }))
	})
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var added []string
	for _, line := range strings.Split(strings.TrimSpace(string(text)), "\n") {
		if strings.HasPrefix(line, `{"e":"fin",`) {
			added = append(added, line)
		}
	}
	if len(added) != 2 ||
		!strings.HasSuffix(added[0], `"i":1,"api":"add_finalizer"}`) ||
		!strings.Contains(added[1], `"i":2,"api":"acquire_release","at":"`) ||
		!strings.HasSuffix(added[1], `main.fl:7"}`) {
		t.Errorf("an unsited add_finalizer, then acquire_release at main.fl:7, in\n%s", text)
	}
}

// A request or a launched layer opens an owner of its own, which the trace
// names by its kind, inside the owner of its caller, and closes it.
func TestARequestOwnerIsTraced(t *testing.T) {
	path := filepath.Join(t.TempDir(), "trace")
	tracePath, tracing, traceFile = path, true, nil
	defer func() {
		_ = traceFile.Close()
		tracePath, tracing, traceFile = "", false, nil
	}()
	unit := Eff(func(*Fiber) Value { return Unit })
	Scope(rootFiber(), func(fb *Fiber, _, _ Value) Value {
		return ownedAs(fb, "request", func(fb *Fiber, _ *Owner) Value { return AddFinalizer(fb, unit) })
	})
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSpace(string(text)), "\n")
	scope := strings.TrimSuffix(strings.TrimPrefix(lines[0], `{"e":"open","o":`), `,"p":0,"k":"scope"}`)
	want := []string{`,"p":` + scope + `,"k":"request"}`, `{"e":"fin",`, `"c":"C0"}`, `"c":"C6"}`}
	at := 0
	for _, line := range lines[1:] {
		if at < len(want) && strings.Contains(line, want[at]) {
			at++
		}
	}
	if at != len(want) {
		t.Errorf("a request owner inside scope %s: found %d of %d in\n%s", scope, at, len(want), text)
	}
}

// fromFlick passes owner evidence as the generated code of a Flick call
// does; it stays last, as its directive names the lines after it.
func fromFlick(fb *Fiber, owner Value) *Fiber {
//line main.fl:7
	return WithOwnerEvidence(fb, owner)
}
