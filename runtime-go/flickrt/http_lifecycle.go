package flickrt

import (
	"context"
	"errors"
	"net/http"
	"sync"
	"sync/atomic"
	"time"
)

const httpRequestShards = 64

// httpRequestShard holds one shard's intrusive doubly-linked list of active
// requests so concurrent connections do not collide on a single global mutex.
type httpRequestShard struct {
	mu      sync.Mutex
	closing bool
	count   int
	head    *servedRequest
	_       [40]byte
}

// HTTP requests are external children: admission ends at the server's C1
// hook, and every admitted request finishes its own owner before C5 can run.
type httpRequests struct {
	closing   atomic.Bool
	remaining atomic.Int64 // active requests remaining once stop() starts
	done      chan struct{}
	doneOnce  sync.Once
	shards    [httpRequestShards]httpRequestShard
}

const serverRequestKey = "flick/http/CurrentRequest"

type servedRequest struct {
	upgrades *upgrades
	state    fiberState
	fiber    Fiber
	reqFiber Fiber
	owner    Owner
	marksEnv env
	reqEnv   env
	source   requestSource
	marks    requestMarks
	request  ServerRequest
	exit     *Cause
	shard    uint8
	prev     *servedRequest
	next     *servedRequest
}

func (q *servedRequest) interrupt() { q.state.interrupt(0) }

func newHTTPRequests() *httpRequests {
	return &httpRequests{done: make(chan struct{})}
}

func (g *httpRequests) admit(q *servedRequest) bool {
	if g.closing.Load() {
		return false
	}
	s := &g.shards[q.shard&(httpRequestShards-1)]
	s.mu.Lock()
	if s.closing {
		s.mu.Unlock()
		return false
	}
	q.prev = nil
	q.next = s.head
	if s.head != nil {
		s.head.prev = q
	}
	s.head = q
	s.count++
	s.mu.Unlock()
	return true
}

func (g *httpRequests) ended(q *servedRequest) {
	s := &g.shards[q.shard&(httpRequestShards-1)]
	s.mu.Lock()
	if q.prev != nil {
		q.prev.next = q.next
	} else {
		s.head = q.next
	}
	if q.next != nil {
		q.next.prev = q.prev
	}
	q.prev, q.next = nil, nil
	s.count--
	wasClosing := s.closing
	s.mu.Unlock()
	if wasClosing && g.remaining.Add(-1) == 0 {
		g.doneOnce.Do(func() { close(g.done) })
	}
}

func (g *httpRequests) stop() {
	if g.closing.Swap(true) {
		return
	}
	var total int64
	for i := range g.shards {
		s := &g.shards[i]
		s.mu.Lock()
		s.closing = true
		total += int64(s.count)
		s.mu.Unlock()
	}
	if g.remaining.Add(total) == 0 {
		g.doneOnce.Do(func() { close(g.done) })
	}
}

func (g *httpRequests) interrupt() {
	var active []*servedRequest
	for i := range g.shards {
		s := &g.shards[i]
		s.mu.Lock()
		for q := s.head; q != nil; q = q.next {
			active = append(active, q)
		}
		s.mu.Unlock()
	}
	for _, q := range active {
		q.interrupt()
	}
}

func (g *httpRequests) serve(q *servedRequest, w http.ResponseWriter, r *http.Request, handler Value) {
	if !g.admit(q) {
		q.source.releaseHead()
		w.WriteHeader(http.StatusServiceUnavailable)
		return
	}
	defer g.ended(q)
	defer q.source.releaseHead()
	if q.fiber.state == nil {
		q.fiber.state = &q.state
	}
	q.state.cancelCtx = r.Context()
	defer q.state.detachCancel()
	q.owner.open = true
	if q.fiber.owner != nil {
		q.owner.defects = q.fiber.owner.defects
	}
	q.reqFiber = q.fiber
	q.reqFiber.owner = &q.owner
	if tracing {
		traceOpen(&q.owner, q.fiber.owner, "request")
	}
	out, cause := q.runHandler(&q.reqFiber, handler)
	q.exit = cause
	if cause != nil {
		out = causeResponse(cause)
	}
	if q.marks.hasPre.Load() {
		if sent, failed := catch(func() Value { return q.request.preResponded(&q.reqFiber, &q.marks, out) }); failed == nil {
			out = sent
		} else {
			q.exit = failed
			out = causeResponse(failed)
		}
	}
	// The request owner stays live through pre-response hooks and body writes.
	writeExit := q.writeOut(&q.reqFiber, w, out)
	// The response handled q.exit; cleanup still observes that original
	// outcome. Only transport failures and cleanup failures escape.
	closeExit := finalized(writeExit, q.owner.closeFinalizers(&q.fiber, Sequential(q.exit, writeExit)))
	if closeExit != nil {
		// The response may already have started, including a streamed body.
		panic(http.ErrAbortHandler)
	}
}

func (q *servedRequest) runHandler(fb *Fiber, handler Value) (out Value, cause *Cause) {
	defer func() {
		if r := recover(); r != nil {
			cause = causeOf(r)
		}
	}()
	return Run(fb, Apply(fb, handler, &q.request)), nil
}

func (q *servedRequest) writeOut(fb *Fiber, w http.ResponseWriter, out Value) (exit *Cause) {
	defer func() {
		if r := recover(); r != nil {
			exit = causeOf(r)
		}
	}()
	if resp := out.(*ServerResponse); resp.upgrade != nil {
		q.upgrades.take(w, resp.upgrade)
		return nil
	}
	if writeResponse(w, out.(*ServerResponse), fb) {
		return causeOf(http.ErrAbortHandler)
	}
	return nil
}

func (g *httpRequests) close(server *http.Server, timeout Value) {
	g.stop()
	ctx := context.Background()
	if grace, finite := httpGrace(timeout); finite {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, grace)
		defer cancel()
	}
	err := server.Shutdown(ctx)
	if err != nil {
		g.interrupt()
		server.Close()
	}
	// The grace timeout limits ordinary work, never interruption cleanup.
	<-g.done
	server.Close()
	if err != nil && !errors.Is(err, context.DeadlineExceeded) {
		panic(Defect{err.Error()})
	}
}

func httpGrace(timeout Value) (time.Duration, bool) {
	d, ok := some(timeout)
	if !ok {
		return 20 * time.Second, true
	}
	if dur(d).infinite() {
		return 0, false
	}
	nanos := dur(d).toNanos()
	if !nanos.IsInt64() {
		return 0, false
	}
	return time.Duration(nanos.Int64()), true
}
