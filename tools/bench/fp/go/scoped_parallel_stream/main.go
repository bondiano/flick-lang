// Idiomatic manual Go counterpart of tools/bench/fp/flick/scoped_parallel_stream.fl.
// Uses bounded concurrency (semaphore channel of capacity 4 / 2), ordered result assembly,
// and explicit `defer` LIFO resource cleanup matching Flick's `scope` + `Resource.make`.
package main

import (
	"errors"
	"fmt"
	"sync"
)

type pool struct {
	tag  string
	salt int32
}

func processItem(p pool, x int32) int32 {
	return (x*37 + p.salt) % 1009
}

func runSuccessScope() (checksum, kept int32) {
	fmt.Println("open:pool")
	p := pool{tag: "pool", salt: 13}
	exitStatus := "succeeded"
	defer func() { fmt.Printf("close:%s:%s\n", p.tag, exitStatus) }()
	defer func() { fmt.Printf("defer:pool:%s\n", exitStatus) }()

	const count = 128
	results := make([]int32, count)
	sem := make(chan struct{}, 4)
	var wg sync.WaitGroup
	for i := 0; i < count; i++ {
		wg.Add(1)
		sem <- struct{}{}
		go func(idx int) {
			defer wg.Done()
			defer func() { <-sem }()
			results[idx] = processItem(p, int32(idx+1))
		}(i)
	}
	wg.Wait()

	for _, y := range results {
		if y%2 == 0 {
			checksum = (checksum*31 + y) % 1000003
			kept++
		}
	}
	return checksum, kept
}

type streamAbortError struct{ code int32 }

func (e streamAbortError) Error() string { return fmt.Sprintf("StreamAbort(%d)", e.code) }

func runFailingScope() (err error) {
	fmt.Println("open:guarded")
	p := pool{tag: "guarded", salt: 29}
	defer func() {
		status := "succeeded"
		if err != nil {
			status = "failed"
		}
		fmt.Printf("close:%s:%s\n", p.tag, status)
	}()

	const count = 16
	errs := make([]error, count)
	sem := make(chan struct{}, 2)
	var wg sync.WaitGroup
	for i := 0; i < count; i++ {
		wg.Add(1)
		sem <- struct{}{}
		go func(idx int) {
			defer wg.Done()
			defer func() { <-sem }()
			x := int32(idx + 1)
			if x == 5 {
				errs[idx] = streamAbortError{code: x}
				return
			}
			_ = processItem(p, x)
		}(i)
	}
	wg.Wait()

	for _, e := range errs {
		if e != nil {
			return e
		}
	}
	return nil
}

func main() {
	checksum, kept := runSuccessScope()
	fmt.Printf("stream checksum=%d kept=%d\n", checksum, kept)
	err := runFailingScope()
	var abortErr streamAbortError
	if errors.As(err, &abortErr) {
		fmt.Printf("caught=%d\n", abortErr.code)
	}
}
