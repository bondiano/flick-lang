package flickrt

import (
	"context"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

func TestHTTPShutdownJoinsRequestCleanup(t *testing.T) {
	for _, disconnect := range []bool{false, true} {
		name := "grace timeout"
		if disconnect {
			name = "client disconnect"
		}
		t.Run(name, func(t *testing.T) { checkHTTPShutdownCleanup(t, disconnect) })
	}
}

func checkHTTPShutdownCleanup(t *testing.T, disconnect bool) {
	t.Helper()
	started := make(chan struct{})
	cleaning := make(chan struct{})
	cleaned := make(chan struct{})
	release := make(chan struct{})
	closed := make(chan struct{})
	clientDone := make(chan struct{})
	go func() {
		defer close(closed)
		owned(rootFiber(), func(fb *Fiber, _ *Owner) Value {
			handler := Fn(func(fb *Fiber, _ Value) Value {
				return Eff(func(fb *Fiber) Value {
					return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
						owner.(*Owner).add(fb, func(*Fiber, *Cause) Value {
							close(cleaning)
							<-release
							close(cleaned)
							return Unit
						})
						close(started)
						wait(fb, make(chan struct{}))
						return ResponseText("done", noOptions)
					})
				})
			})
			server := HttpServe(fb, Rec("host", "127.0.0.1", "port", 0.0,
				"gracefulShutdownTimeout", Some(fromMillis(20))), handler).(*HttpServer)
			ctx := context.Background()
			cancel := func() {}
			if disconnect {
				ctx, cancel = context.WithCancel(ctx)
			}
			go func() {
				defer close(clientDone)
				request, err := http.NewRequestWithContext(ctx, "GET", "http://"+server.listener.Addr().String(), nil)
				if err != nil {
					t.Error(err)
					return
				}
				response, err := http.DefaultClient.Do(request)
				if err == nil {
					io.Copy(io.Discard, response.Body)
					response.Body.Close()
				}
			}()
			<-started
			cancel()
			fb.owner.add(fb, func(*Fiber, *Cause) Value {
				select {
				case <-cleaned:
				default:
					t.Error("outer resources released before request cleanup")
				}
				return Unit
			})
			return Unit
		})
	}()
	select {
	case <-cleaning:
	case <-time.After(3 * time.Second):
		t.Fatal("request interruption did not reach its finalizer")
	}
	select {
	case <-closed:
		t.Error("server owner closed while the request finalizer was still blocked")
	case <-time.After(100 * time.Millisecond):
	}
	close(release)
	select {
	case <-cleaned:
	case <-time.After(3 * time.Second):
		t.Fatal("request finalizer did not finish after release")
	}
	select {
	case <-closed:
	case <-time.After(3 * time.Second):
		t.Fatal("server did not close after the request finalizer completed")
	}
	<-clientDone
}

func TestHTTPRequestsHaveTheirOwnResourceOwner(t *testing.T) {
	released := make(chan struct{})
	owned(rootFiber(), func(fb *Fiber, parent *Owner) Value {
		handler := Fn(func(fb *Fiber, _ Value) Value {
			return Eff(func(fb *Fiber) Value {
				if fb.owner == parent {
					t.Error("request acquisitions belong to the server's owner")
				}
				fb.owner.add(fb, func(*Fiber, *Cause) Value { close(released); return Unit })
				return ResponseText("done", noOptions)
			})
		})
		server := HttpServe(fb, Rec("host", "127.0.0.1", "port", 0.0,
			"gracefulShutdownTimeout", None), handler).(*HttpServer)
		response, err := http.Get("http://" + server.listener.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		io.Copy(io.Discard, response.Body)
		response.Body.Close()
		select {
		case <-released:
		case <-time.After(3 * time.Second):
			t.Error("request resources were not released while the server stayed open")
		}
		return Unit
	})
}

func TestHTTPClosingRejectsNewRequests(t *testing.T) {
	requests := newHTTPRequests()
	requests.stop()
	response := httptest.NewRecorder()
	requests.serve(&servedRequest{}, response, httptest.NewRequest("GET", "/", nil),
		Fn(func(*Fiber, Value) Value { t.Error("a late request ran"); return Unit }))
	if response.Code != http.StatusServiceUnavailable {
		t.Errorf("a late request returns 503, got %d", response.Code)
	}
}

func TestHTTPGraceDistinguishesDefaultZeroAndInfinite(t *testing.T) {
	for _, c := range []struct {
		timeout Value
		grace   time.Duration
		finite  bool
	}{
		{None, 20 * time.Second, true},
		{Some(DurationZero), 0, true},
		{Some(DurationInfinity), 0, false},
	} {
		if grace, finite := httpGrace(c.timeout); grace != c.grace || finite != c.finite {
			t.Errorf("timeout %v: got %v, %v, want %v, %v", c.timeout, grace, finite, c.grace, c.finite)
		}
	}
}

func TestHTTPRequestCleanupObservesHandlerFailure(t *testing.T) {
	for _, kind := range []causeKind{causeFail, causeDie, causeInterrupt} {
		t.Run(fmt.Sprint(kind), func(t *testing.T) {
			observed := make(chan *Cause, 1)
			owned(rootFiber(), func(fb *Fiber, _ *Owner) Value {
				handler := Fn(func(fb *Fiber, _ Value) Value {
					return Eff(func(fb *Fiber) Value {
						fb.owner.add(fb, func(_ *Fiber, exit *Cause) Value { observed <- exit; return Unit })
						panic(&Failure{&Cause{kind: kind, err: "failed", defect: "broken"}})
					})
				})
				server := HttpServe(fb, Rec("host", "127.0.0.1", "port", 0.0,
					"gracefulShutdownTimeout", None), handler).(*HttpServer)
				response, err := http.Get("http://" + server.listener.Addr().String())
				if err != nil {
					t.Fatal(err)
				}
				io.Copy(io.Discard, response.Body)
				response.Body.Close()
				if exit := <-observed; exit == nil || !exit.has(kind) {
					t.Errorf("cleanup must observe handler failure %v, got %v", kind, exit)
				}
				return Unit
			})
		})
	}
}

func TestHTTPShardedDrainAndInterruptUnderConcurrency(t *testing.T) {
	requests := newHTTPRequests()
	const drainCount = 64
	const stuckCount = 32
	var wg sync.WaitGroup
	drainStarted := make(chan struct{}, drainCount)
	releaseDrain := make(chan struct{})
	stuckStarted := make(chan struct{}, stuckCount)
	stuckExited := make(chan *Cause, stuckCount)

	for i := range drainCount {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			q := &servedRequest{shard: uint8(id)}
			q.state.id = int64(id + 1)
			q.fiber = Fiber{state: &q.state}
			rec := httptest.NewRecorder()
			req := httptest.NewRequest("GET", "/drain", nil)
			requests.serve(q, rec, req, Fn(func(*Fiber, Value) Value {
				return Eff(func(*Fiber) Value {
					drainStarted <- struct{}{}
					<-releaseDrain
					return ResponseText("ok", noOptions)
				})
			}))
			if rec.Code != http.StatusOK {
				t.Errorf("draining request %d: got %d, want 200", id, rec.Code)
			}
		}(i)
	}
	for i := range stuckCount {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			q := &servedRequest{shard: uint8(id + 17)}
			q.state.id = int64(drainCount + id + 1)
			q.fiber = Fiber{state: &q.state}
			rec := httptest.NewRecorder()
			req := httptest.NewRequest("GET", "/stuck", nil)
			requests.serve(q, rec, req, Fn(func(*Fiber, Value) Value {
				return Eff(func(fb *Fiber) Value {
					fb.owner.add(fb, func(_ *Fiber, exit *Cause) Value {
						stuckExited <- exit
						return Unit
					})
					stuckStarted <- struct{}{}
					wait(fb, make(chan struct{}))
					return ResponseText("never", noOptions)
				})
			}))
		}(i)
	}

	for range drainCount {
		<-drainStarted
	}
	for range stuckCount {
		<-stuckStarted
	}
	requests.stop()

	// Rejections after stop() must return 503 immediately across all shards.
	for i := range httpRequestShards {
		rec := httptest.NewRecorder()
		q := &servedRequest{shard: uint8(i)}
		requests.serve(q, rec, httptest.NewRequest("GET", "/late", nil),
			Fn(func(*Fiber, Value) Value { t.Error("late request ran after stop"); return Unit }))
		if rec.Code != http.StatusServiceUnavailable {
			t.Fatalf("shard %d late request: got %d, want 503", i, rec.Code)
		}
	}

	// Let draining requests complete naturally; done must stay open for stuck ones.
	close(releaseDrain)
	select {
	case <-requests.done:
		t.Fatal("done closed while stuck requests were still running")
	case <-time.After(20 * time.Millisecond):
	}

	requests.interrupt()
	select {
	case <-requests.done:
	case <-time.After(3 * time.Second):
		t.Fatal("done did not close after interrupting stuck requests")
	}
	wg.Wait()
	for range stuckCount {
		if exit := <-stuckExited; exit == nil || !exit.has(causeInterrupt) {
			t.Errorf("stuck request finalizer exit = %v, want interrupt", exit)
		}
	}
}

func TestHTTPShutdownDrainsInFlightWithinGrace(t *testing.T) {
	started := make(chan struct{})
	release := make(chan struct{})
	closed := make(chan struct{})
	statusCh := make(chan int, 1)

	go func() {
		defer close(closed)
		owned(rootFiber(), func(fb *Fiber, _ *Owner) Value {
			handler := Fn(func(*Fiber, Value) Value {
				return Eff(func(*Fiber) Value {
					close(started)
					<-release
					return ResponseText("drained", noOptions)
				})
			})
			server := HttpServe(fb, Rec("host", "127.0.0.1", "port", 0.0,
				"gracefulShutdownTimeout", Some(fromMillis(2000))), handler).(*HttpServer)
			go func() {
				resp, err := http.Get("http://" + server.listener.Addr().String())
				if err != nil {
					t.Error(err)
					statusCh <- 0
					return
				}
				body, _ := io.ReadAll(resp.Body)
				resp.Body.Close()
				if string(body) != "drained" {
					t.Errorf("body = %q, want drained", body)
				}
				statusCh <- resp.StatusCode
			}()
			<-started
			return Unit
		})
	}()

	<-started
	// Shutdown begins once the owned body returns; wait briefly then let the request finish.
	time.Sleep(30 * time.Millisecond)
	select {
	case <-closed:
		t.Fatal("server closed before in-flight request drained")
	default:
	}
	close(release)
	if code := <-statusCh; code != http.StatusOK {
		t.Fatalf("in-flight request status = %d, want 200", code)
	}
	select {
	case <-closed:
	case <-time.After(3 * time.Second):
		t.Fatal("server did not close after in-flight request drained")
	}
}

func TestHTTPDisconnectInterruptsAtCheckpointsWithoutBlocking(t *testing.T) {
	t.Run("canceled before entry", func(t *testing.T) {
		requests := newHTTPRequests()
		ctx, cancel := context.WithCancel(context.Background())
		cancel()

		q := &servedRequest{}
		q.state.id = fibers.Add(1)
		q.fiber = Fiber{state: &q.state}
		rec := httptest.NewRecorder()
		req := httptest.NewRequest("GET", "/cpu", nil).WithContext(ctx)
		entered := false

		requests.serve(q, rec, req, Fn(func(*Fiber, Value) Value {
			return Eff(func(*Fiber) Value {
				entered = true
				return ResponseText("ok", noOptions)
			})
		}))

		if entered {
			t.Fatal("handler entered despite already-canceled request context")
		}
		if rec.Code != http.StatusServiceUnavailable {
			t.Fatalf("canceled request status = %d, want 503", rec.Code)
		}
	})

	t.Run("canceled mid-handler", func(t *testing.T) {
		requests := newHTTPRequests()
		ctx, cancel := context.WithCancel(context.Background())
		defer cancel()

		q := &servedRequest{}
		q.state.id = fibers.Add(1)
		q.fiber = Fiber{state: &q.state}
		rec := httptest.NewRecorder()
		req := httptest.NewRequest("GET", "/cpu", nil).WithContext(ctx)
		ranAfterCheck := false
		var observed *Cause

		requests.serve(q, rec, req, Fn(func(*Fiber, Value) Value {
			return Eff(func(fb *Fiber) Value {
				fb.owner.add(fb, func(_ *Fiber, exit *Cause) Value {
					observed = exit
					return Unit
				})
				cancel()
				Check(fb)
				ranAfterCheck = true
				return ResponseText("ok", noOptions)
			})
		}))

		if ranAfterCheck {
			t.Fatal("handler ran past checkpoint despite canceled request context")
		}
		if rec.Code != http.StatusServiceUnavailable {
			t.Fatalf("canceled request status = %d, want 503", rec.Code)
		}
		if observed == nil || !observed.has(causeInterrupt) {
			t.Fatalf("cleanup exit = %v, want interrupt", observed)
		}
	})
}

func TestHTTPServedRequestTracesOwnerPhases(t *testing.T) {
	path := filepath.Join(t.TempDir(), "trace")
	tracePath, tracing, traceFile = path, true, nil
	defer func() {
		if traceFile != nil {
			_ = traceFile.Close()
		}
		tracePath, tracing, traceFile = "", false, nil
	}()
	owned(rootFiber(), func(fb *Fiber, serverOwner *Owner) Value {
		traceOpen(serverOwner, nil, "scope")
		handler := Fn(func(_ *Fiber, req Value) Value {
			return Eff(func(fb *Fiber) Value {
				if requestOf(req).url == "/with-fin" {
					AddFinalizer(fb, Eff(func(*Fiber) Value { return Unit }))
				}
				return ResponseText("ok", noOptions)
			})
		})
		server := HttpServe(fb, Rec("host", "127.0.0.1", "port", 0.0,
			"gracefulShutdownTimeout", None), handler).(*HttpServer)
		for _, p := range []string{"/empty", "/with-fin"} {
			resp, err := http.Get("http://" + server.listener.Addr().String() + p)
			if err != nil {
				t.Fatal(err)
			}
			io.Copy(io.Discard, resp.Body)
			resp.Body.Close()
		}
		return Unit
	})
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	s := string(text)
	if got := strings.Count(s, `"k":"request"}`); got != 2 {
		t.Fatalf("expected 2 traced request owners, got %d in:\n%s", got, s)
	}
	for _, phase := range []string{"C0", "C1", "C2", "C3", "C4", "C5", "C6"} {
		if strings.Count(s, `"c":"`+phase+`"}`) < 3 {
			t.Errorf("expected phase %s for server scope and both request owners in:\n%s", phase, s)
		}
	}
}
