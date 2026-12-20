package flickrt

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

// runAll runs the tests of module M in order, as RunTests does with
// --jobs 1: their results, as name, status, kind and message.
func runAll(tests []Value, m marks) []string {
	selected := flatten("M", tests, nil, nil, m)
	runs := suiteRuns(rootFiber(), selected)
	var out []string
	for _, n := range selected {
		r := runOne(rootFiber(), n, 0, runs)
		line := fmt.Sprintf("%s %s %s %s", r.Name, r.Status, r.Kind, r.Message)
		if r.Cleanup != "" && r.Cleanup != r.Message {
			line += " | " + r.Cleanup
		}
		out = append(out, line)
	}
	return out
}

// The hooks of a group run around its selected tests, outer to inner, and
// their cleanup in reverse; a group none of whose tests the run selects,
// here a skipped one, runs none.
func TestHooksRunAroundTheSelectedTests(t *testing.T) {
	var log []string
	note := func(text string) Value {
		return Eff(func(*Fiber) Value { log = append(log, text); return Unit })
	}
	hooks := func(level string) []Value {
		return []Value{
			TestBeforeAll(note("before_all " + level)), TestBeforeEach(note("before_each " + level)),
			TestAfterEach(note("after_each " + level)), TestAfterAll(note("after_all " + level)),
		}
	}
	inner := TestGroup("inner", append(hooks("inner"), TestEffect("one", note("one")), TestEffect("two", note("two"))))
	skipped := TestSkip(TestGroup("skipped", append(hooks("skipped"), TestEffect("four", note("four")))))
	outer := TestGroup("outer", append(hooks("outer"), inner, TestEffect("three", note("three")), skipped))
	var selected []named
	for _, n := range flatten("M", []Value{outer}, nil, nil, marks{}) {
		if !n.skip {
			selected = append(selected, n)
		}
	}
	runs := suiteRuns(rootFiber(), selected)
	for _, n := range selected {
		if r := runOne(rootFiber(), n, 0, runs); r.Status != "passed" {
			t.Fatalf("%s: %+v", n.name, r)
		}
	}
	each := func(body string) string {
		return fmt.Sprint("before_each outer before_each inner ", body, " after_each inner after_each outer ")
	}
	want := "before_all outer before_all inner " + each("one") + each("two") + "after_all inner before_each outer three after_each outer after_all outer"
	if got := fmt.Sprint(log); got != "["+want+"]" {
		t.Errorf("hooks ran as\n%s\nwant\n[%s]", got, want)
	}
}

// A failed before_all reports each test of its group as a setup failure
// and runs none; a failed before_each fails its test's setup and skips its
// body; the after hooks still run.
func TestAFailedSetupIsReportedAndCleanedUp(t *testing.T) {
	var log []string
	note := func(text string) Value {
		return Eff(func(*Fiber) Value { log = append(log, text); return Unit })
	}
	failing := func(err Value) Value { return Eff(func(*Fiber) Value { return Fail(err) }) }
	got := runAll([]Value{
		TestGroup("all", []Value{
			TestBeforeAll(failing(NewData(assertionTag, "no database"))), TestAfterAll(note("after_all")),
			TestEffect("a", note("a")), TestEffect("b", note("b")),
		}),
		TestGroup("each", []Value{TestAfterEach(note("after_each")), TestBeforeEach(failing("boom")), TestEffect("c", note("c"))}),
	}, marks{})
	want := []string{
		"M > all > a failed setup no database",
		"M > all > b failed setup no database",
		"M > each > c failed setup fail boom",
	}
	if fmt.Sprint(got) != fmt.Sprint(want) {
		t.Errorf("results %q, want %q", got, want)
	}
	if fmt.Sprint(log) != "[after_all after_each]" {
		t.Errorf("cleanup ran as %v", log)
	}
}

// A test out of time, its own or the run's, is interrupted, its after_each
// hooks run, and it is reported as a timeout.
func TestATestOutOfTimeIsInterruptedAndCleanedUp(t *testing.T) {
	var log []string
	slow := func(name string) Value {
		return TestEffect(name, Eff(func(fb *Fiber) Value {
			EffectSleep(fb, fromMillis(3_600_000))
			log = append(log, name+" woke")
			return Unit
		}))
	}
	after := TestAfterEach(Eff(func(*Fiber) Value { log = append(log, "after_each"); return Unit }))
	started := time.Now()
	got := runAll([]Value{
		TestGroup("g", []Value{after, TestTimeout(20.0, slow("own")), slow("default")}),
		TestTimeout(5000.0, TestEffect("quick", Eff(func(*Fiber) Value { return Unit }))),
	}, marks{timeout: 30, timed: true})
	want := []string{
		"M > g > own failed timeout timed out after 20 ms",
		"M > g > default failed timeout timed out after 30 ms",
		"M > quick passed  ",
	}
	if fmt.Sprint(got) != fmt.Sprint(want) {
		t.Errorf("results %q, want %q", got, want)
	}
	if fmt.Sprint(log) != "[after_each after_each]" {
		t.Errorf("cleanup ran as %v", log)
	}
	if time.Since(started) > 10*time.Second {
		t.Errorf("the run waited for the sleeps")
	}
}

// A hook out of its suite's time, here the run's, is interrupted: a
// before_all fails its suite's setup, an after_each or after_all the
// cleanup of its test, and the run goes on.
func TestAHookOutOfTimeIsReportedAndTheRunGoesOn(t *testing.T) {
	var log []string
	note := func(text string) Value {
		return Eff(func(*Fiber) Value { log = append(log, text); return Unit })
	}
	hang := Eff(func(fb *Fiber) Value { return EffectSleep(fb, fromMillis(3_600_000)) })
	got := runAll([]Value{
		TestGroup("setup", []Value{TestBeforeAll(hang), TestAfterAll(note("after_all setup")), TestEffect("a", note("a"))}),
		TestGroup("cleanup", []Value{TestAfterEach(hang), TestAfterAll(hang), TestEffect("b", note("b"))}),
		TestEffect("after", note("after")),
	}, marks{timeout: 20, timed: true})
	want := []string{
		"M > setup > a failed setup before_all timed out after 20 ms",
		"M > cleanup > b failed cleanup fail after_each timed out after 20 ms | fail after_all timed out after 20 ms",
		"M > after passed  ",
	}
	if fmt.Sprint(got) != fmt.Sprint(want) {
		t.Errorf("results %q, want %q", got, want)
	}
	if fmt.Sprint(log) != "[after_all setup b after]" {
		t.Errorf("ran %v", log)
	}
}

func TestDeclarationPlaceReportedOnFailureOnly(t *testing.T) {
	failCleanup := LayerEffectDiscard(Eff(func(fb *Fiber) Value {
		fb.owner.add(fb, func(*Fiber, *Cause) Value {
			Fail("release broke")
			return Unit
		})
		return Unit
	}))
	selected := flatten("App.PlaceTest", []Value{
		TestAt("App.PlaceTest:10", TestPure("passes", Fn(func(*Fiber, Value) Value { return NewData(passTag) }))),
		TestAt("App.PlaceTest:11", TestPure("asserts", Fn(func(*Fiber, Value) Value { return NewData(Tag("Test.Assertion.Failed"), "expected 5, got 4") }))),
		TestAt("App.PlaceTest:12", TestEffect("typed", Eff(func(*Fiber) Value { Fail("boom"); return Unit }))),
		TestAt("App.PlaceTest:13", TestProperty("prop", GenConstant(int32(7)), Fn(func(*Fiber, Value) Value { return NewData(Tag("Test.Assertion.Failed"), "bad") }))),
		TestSuite("cleanup", failCleanup, []Value{
			TestAt("App.PlaceTest:15", TestEffect("after_pass", Eff(func(*Fiber) Value { return Unit }))),
		}),
	}, nil, nil, marks{})
	fb := rootFiber()
	runs := suiteRuns(fb, selected)
	var results []testResult
	for _, s := range selected {
		results = append(results, runOne(fb, s, 7, runs))
	}
	if results[0].Place != "" {
		t.Fatalf("passing test must omit place, got %q", results[0].Place)
	}
	wantPlaces := []string{"", "App.PlaceTest:11", "App.PlaceTest:12", "App.PlaceTest:13", "App.PlaceTest:15"}
	for i, want := range wantPlaces {
		if results[i].Place != want {
			t.Errorf("results[%d] (%s) place = %q, want %q", i, results[i].Name, results[i].Place, want)
		}
	}
	gotJSON := testResultJSON(results[1])
	wantJSON := `{"name":"App.PlaceTest > asserts","status":"failed","place":"App.PlaceTest:11","kind":"assertion","message":"expected 5, got 4"}`
	if gotJSON != wantJSON {
		t.Errorf("json =\n got %s\nwant %s", gotJSON, wantJSON)
	}
	passJSON := testResultJSON(results[0])
	if strings.Contains(passJSON, `"place"`) {
		t.Errorf("passing json must omit place: %s", passJSON)
	}
	suiteJSON := testResultJSON(results[4])
	wantSuiteJSON := `{"name":"App.PlaceTest > cleanup > after_pass","status":"failed","place":"App.PlaceTest:15","kind":"cleanup","message":"fail release broke","cleanup":"fail release broke"}`
	if suiteJSON != wantSuiteJSON {
		t.Errorf("suite cleanup json =\n got %s\nwant %s", suiteJSON, wantSuiteJSON)
	}
}
