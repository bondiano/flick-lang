// Hand-written Go counterpart of tools/bench/streams/src/App/Main.fl.
// Algorithm differences: plain loops for the pure and stateful stages, and a
// goroutine feeding a buffered channel of batches for the queue-backed source.
package main

import "fmt"

func purePart() int32 {
	var acc int32
	for x := int32(1); x <= 1000000; x++ {
		y := x*3 + 1
		if y%2 == 0 {
			acc += y
		}
	}
	return acc
}

func effectPart() int32 {
	var state, acc int32
	for x := int32(1); x <= 200000; x++ {
		state += x
		acc += state
	}
	return acc
}

func queuePart() int32 {
	ch := make(chan []int32, 16)
	go func() {
		defer close(ch)
		const batchSize int32 = 256
		const total int32 = 100000
		for i := int32(1); i <= total; i += batchSize {
			hi := i + batchSize - 1
			if hi > total {
				hi = total
			}
			batch := make([]int32, 0, hi-i+1)
			for k := i; k <= hi; k++ {
				batch = append(batch, k)
			}
			ch <- batch
		}
	}()
	var acc int32
	for batch := range ch {
		for _, v := range batch {
			acc += v
		}
	}
	return acc
}

func main() {
	fmt.Printf("%d %d %d\n", purePart(), effectPart(), queuePart())
}
