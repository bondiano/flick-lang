package flickrt

import (
	"runtime"
	"sync/atomic"
	"testing"
)

func TestQueueOfferOwnedOrCancelCountedRelease(t *testing.T) {
	// 1. Rejection on dropping queue returns Err(token) for caller recovery.
	qDrop := QueueDropping(int32(1))
	QueueOffer(rootFiber(), "fill", qDrop)
	var dropCancels atomic.Int32
	onDropCancel := Fn(func(_ *Fiber, _ Value) Value {
		dropCancels.Add(1)
		return Unit
	})
	dropRes := QueueOfferOwnedOrCancel(rootFiber(), onDropCancel, "tok-drop", qDrop)
	d, ok := dropRes.(*Data)
	if !ok || d.Tag != "Failure" || len(d.Fields()) != 1 || d.Fields()[0] != "tok-drop" {
		t.Fatalf("expected Err(tok-drop), got %#v", dropRes)
	}
	if dropCancels.Load() != 0 {
		t.Fatalf("expected 0 cancels on dropping rejection, got %d", dropCancels.Load())
	}

	// 2. Pre-acceptance cancellation withdraws offer and runs onCancel exactly once.
	qPre := QueueBounded(int32(1)).(*Queue)
	QueueOffer(rootFiber(), "fill", qPre)
	var preReleases atomic.Int32
	onPreCancel := DirectOp1(func(_ *Fiber, v Value) Value {
		if v == "tok-pre" {
			preReleases.Add(1)
		}
		return Unit
	})
	Run(rootFiber(), Eff(func(fb *Fiber) Value {
		return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
			sup := Fn(func(*Fiber, Value) Value { return Unit })
			child := FiberSpawn(fb, owner, sup, Eff(func(fb *Fiber) Value {
				return QueueOfferOwnedOrCancel(fb, onPreCancel, "tok-pre", qPre)
			}))
			for {
				qPre.mu.Lock()
				parked := len(qPre.offers) == 1
				qPre.mu.Unlock()
				if parked {
					break
				}
				runtime.Gosched()
			}
			FiberInterrupt(fb, child)
			if got := QueueTake(fb, qPre); got.(*Data).Fields()[0] != "fill" {
				t.Errorf("expected fill, got %#v", got)
			}
			QueueEnd(qPre)
			if got := QueueTake(fb, qPre); got != None {
				t.Errorf("expected None after pre-acceptance withdraw, got %#v", got)
			}
			return Unit
		})
	}))
	if preReleases.Load() != 1 {
		t.Fatalf("expected exactly 1 pre-acceptance release, got %d", preReleases.Load())
	}

	// 3. Post-acceptance handoff: consumer takes filler (admitting tok-post),
	// then producer is interrupted; onCancel runs 0 times and consumer releases once.
	qPost := QueueBounded(int32(1)).(*Queue)
	QueueOffer(rootFiber(), "fill", qPost)
	var postCancels atomic.Int32
	var postReceived atomic.Int32
	onPostCancel := Fn(func(_ *Fiber, _ Value) Value {
		postCancels.Add(1)
		return Unit
	})
	Run(rootFiber(), Eff(func(fb *Fiber) Value {
		return Scope(fb, func(fb *Fiber, owner, _ Value) Value {
			sup := Fn(func(*Fiber, Value) Value { return Unit })
			child := FiberSpawn(fb, owner, sup, Eff(func(fb *Fiber) Value {
				return QueueOfferOwnedOrCancel(fb, onPostCancel, "tok-post", qPost)
			}))
			for {
				qPost.mu.Lock()
				parked := len(qPost.offers) == 1
				qPost.mu.Unlock()
				if parked {
					break
				}
				runtime.Gosched()
			}
			if got := QueueTake(fb, qPost); got.(*Data).Fields()[0] != "fill" {
				t.Errorf("expected fill, got %#v", got)
			}
			FiberInterrupt(fb, child)
			got := QueueTake(fb, qPost)
			if d, ok := got.(*Data); ok && d.Tag == "Some" && len(d.Fields()) == 1 && d.Fields()[0] == "tok-post" {
				postReceived.Add(1)
			} else {
				t.Errorf("expected Some(tok-post), got %#v", got)
			}
			return Unit
		})
	}))
	if postCancels.Load() != 0 || postReceived.Load() != 1 {
		t.Fatalf("expected 0 cancels and 1 consumer receipt, got cancels=%d received=%d",
			postCancels.Load(), postReceived.Load())
	}
}
