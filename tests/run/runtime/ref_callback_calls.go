package main

import "flick.app/flickrt"

var count int32

// counted is n, counting the call.
func counted(_ *flickrt.Fiber, n flickrt.Value) flickrt.Value {
	count++
	return n
}

// calls is the calls of counted since the last calls.
func calls(_ *flickrt.Fiber, _ flickrt.Value) flickrt.Value {
	seen := count
	count = 0
	return seen
}
