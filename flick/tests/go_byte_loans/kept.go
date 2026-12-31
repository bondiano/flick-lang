package main

import "flick.app/flickrt"

var kept flickrt.Value

// KeepCallback reads the bytes through the runtime and keeps the callback.
func KeepCallback(fb *flickrt.Fiber, loan, callback flickrt.Value) flickrt.Value {
	kept = callback
	return flickrt.Apply(fb, callback, int32(flickrt.LentBytes(loan)[0]))
}

func CallKept(fb *flickrt.Fiber, n flickrt.Value) flickrt.Value {
	return flickrt.Apply(fb, kept, n)
}
