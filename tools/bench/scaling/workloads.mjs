// Frozen #2566 multicore scaling benchmark specs (Flick + idiomatic Go counterparts).
// Every pair shares identical inputs, grouping, ordering, cancellation, and stdout oracles.

export function makeCpuCollectionsFl(n, chunkSize, workers, seq) {
  const cfgExpr = seq
    ? `Parallel.sequential ${chunkSize}`
    : `Parallel.workers ${workers} ${chunkSize}`;
  return `module Bench.Scaling.CpuCollections exposing (main)

import Float
import Host
import Int
import List
import Parallel

mix_step : Int -> Int -> Int
let mix_step k v =
  if k <= 0 then v else mix_step (k - 1) (((v * 1664525 + 1013904223) % 1000000007 + 1000000007) % 1000000007)

compute_val : Int -> Int
let compute_val i = mix_step 48 (i + 17)

to_fp : Int -> Float
let to_fp x = Int.to_float (x % 10000) / 10000.0 + 0.0001

sum_ints : List Int -> Int -> Int -> Int -> Int
let sum_ints xs i n acc =
  if i >= n then acc
  else
    match List.at i xs with
    | Some v -> sum_ints xs (i + 1) n ((acc * 31 + v) % 1000000007)
    | None -> acc

main : Unit ->{IO, Async; AppError} Unit
let main () =
  let cfg = ${cfgExpr}
  let xs = Parallel.tabulate cfg ${n} compute_val
  let kept = Parallel.filter cfg (fun x -> x % 3 != 0) xs
  let fps = Parallel.map cfg to_fp kept
  let fp_sum = Parallel.reduce cfg 0.0 (+) fps
  let small_cfg = ${seq ? "Parallel.sequential 128" : `Parallel.workers ${workers} 128`}
  let sample = List.take 4096 xs
  let sorted = Parallel.sort small_cfg sample
  let sort_hash = sum_ints sorted 0 (List.length sorted) 0
  let fp_str = Float.to_string (Float.round (fp_sum * 1000.0))
  Host.raw_stdout_line (
    "cpu kept=" ++ Int.to_string (List.length kept)
    ++ " fp=" ++ fp_str
    ++ " sort=" ++ Int.to_string sort_hash
  )
`;
}

export function makeCpuCollectionsGo(n, chunkSize, workers) {
  return `package main

import (
	"fmt"
	"math"
	"sort"
	"sync"
)

func mixStep(v int32) int32 {
	for k := 0; k < 48; k++ {
		v = ((v*1664525 + 1013904223) % 1000000007 + 1000000007) % 1000000007
	}
	return v
}

func computeVal(i int) int32 { return mixStep(int32(i + 17)) }
func toFp(x int32) float64   { return float64(x%10000)/10000.0 + 0.0001 }

func reduceTree(chunkSize int, xs []float64, workers int) float64 {
	if len(xs) == 0 {
		return 0
	}
	nChunks := (len(xs) + chunkSize - 1) / chunkSize
	leaves := make([]float64, nChunks)
	jobs := make(chan int, nChunks)
	for c := 0; c < nChunks; c++ {
		jobs <- c
	}
	close(jobs)
	var wg sync.WaitGroup
	w := workers
	if w > nChunks {
		w = nChunks
	}
	for t := 0; t < w; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for c := range jobs {
				lo := c * chunkSize
				hi := lo + chunkSize
				if hi > len(xs) {
					hi = len(xs)
				}
				acc := xs[lo]
				for i := lo + 1; i < hi; i++ {
					acc += xs[i]
				}
				leaves[c] = acc
			}
		}()
	}
	wg.Wait()
	level := leaves
	for len(level) > 1 {
		next := make([]float64, (len(level)+1)/2)
		for i := 0; i < len(level); i += 2 {
			if i+1 < len(level) {
				next[i/2] = level[i] + level[i+1]
			} else {
				next[i/2] = level[i]
			}
		}
		level = next
	}
	return level[0]
}

func main() {
	const n = ${n}
	const chunk = ${chunkSize}
	const workers = ${workers}
	xs := make([]int32, n)
	nChunks := (n + chunk - 1) / chunk
	jobs := make(chan int, nChunks)
	for c := 0; c < nChunks; c++ {
		jobs <- c
	}
	close(jobs)
	var wg sync.WaitGroup
	for t := 0; t < workers; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for c := range jobs {
				lo := c * chunk
				hi := lo + chunk
				if hi > n {
					hi = n
				}
				for i := lo; i < hi; i++ {
					xs[i] = computeVal(i)
				}
			}
		}()
	}
	wg.Wait()

	kept := make([]int32, 0, n)
	for _, x := range xs {
		if x%3 != 0 {
			kept = append(kept, x)
		}
	}
	fps := make([]float64, len(kept))
	for i, x := range kept {
		fps[i] = toFp(x)
	}
	fpSum := reduceTree(chunk, fps, workers)

	sample := make([]int32, 4096)
	copy(sample, xs[:4096])
	sort.SliceStable(sample, func(i, j int) bool { return sample[i] < sample[j] })
	var sortHash int32
	for _, v := range sample {
		sortHash = (sortHash*31 + v) % 1000000007
	}
	fmt.Printf("cpu kept=%d fp=%.0f sort=%d\\n", len(kept), math.Round(fpSum*1000.0), sortHash)
}
`;
}

export function makeSkewedStragglerFl(numChunks, chunkSize, workers, seq) {
  const total = numChunks * chunkSize;
  const cfgExpr = seq
    ? `OwnedArray.sequential_config ${chunkSize}`
    : `OwnedArray.workers_config ${workers} ${chunkSize}`;
  return `module Bench.Scaling.SkewedStraggler exposing (main)

import Host
import Int
import List
import OwnedArray

burn : Int -> Int -> Int
let burn k v =
  if k <= 0 then v else burn (k - 1) (((v * 1103515245 + 12345) % 1000003 + 1000003) % 1000003)

run_chunk : Int -> OwnedArray.Slice s Int -> Int -> Int -> Int ->{State} Int
let run_chunk rounds s i len acc =
  if i >= len then acc
  else
    match OwnedArray.slice_get s i with
    | Ok x -> run_chunk rounds s (i + 1) len ((acc + burn rounds (x + i)) % 1000003)
    | Err _ -> acc

fold_hash : List Int -> Int -> Int -> Int -> Int
let fold_hash xs i n acc =
  if i >= n then acc
  else
    match List.at i xs with
    | Some v -> fold_hash xs (i + 1) n ((acc * 31 + v) % 1000003)
    | None -> acc

main : Unit ->{IO, Async; AppError} Unit
let main () =
  let arr = OwnedArray.initialize ${total} (fun i -> (i * 17 + 3) % 997)
  let cfg = ${cfgExpr}
  let (chunk_hashes, back) =
    OwnedArray.parallel_chunks cfg arr (fun (idx, s) ->
      let rounds = if idx == 0 then 9000 else 300
      run_chunk rounds s 0 (OwnedArray.slice_length s) 0
    )
  ignore back
  let h = fold_hash chunk_hashes 0 (List.length chunk_hashes) 0
  Host.raw_stdout_line ("skewed chunks=" ++ Int.to_string (List.length chunk_hashes) ++ " hash=" ++ Int.to_string h)
`;
}

export function makeSkewedStragglerGo(numChunks, chunkSize, workers) {
  const total = numChunks * chunkSize;
  return `package main

import (
	"fmt"
	"sync"
)

func burn(k int, v int32) int32 {
	for i := 0; i < k; i++ {
		v = ((v*1103515245 + 12345) % 1000003 + 1000003) % 1000003
	}
	return v
}

func main() {
	const numChunks = ${numChunks}
	const chunkSize = ${chunkSize}
	const total = ${total}
	const workers = ${workers}
	arr := make([]int32, total)
	for i := 0; i < total; i++ {
		arr[i] = int32((i*17 + 3) % 997)
	}
	out := make([]int32, numChunks)
	jobs := make(chan int, numChunks)
	for c := 0; c < numChunks; c++ {
		jobs <- c
	}
	close(jobs)
	var wg sync.WaitGroup
	w := workers
	if w > numChunks {
		w = numChunks
	}
	for t := 0; t < w; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for idx := range jobs {
				rounds := 300
				if idx == 0 {
					rounds = 9000
				}
				lo := idx * chunkSize
				var acc int32
				for i := 0; i < chunkSize; i++ {
					acc = (acc + burn(rounds, arr[lo+i]+int32(i))) % 1000003
				}
				out[idx] = acc
			}
		}()
	}
	wg.Wait()
	var h int32
	for _, v := range out {
		h = (h*31 + v) % 1000003
	}
	fmt.Printf("skewed chunks=%d hash=%d\\n", numChunks, h)
}
`;
}

export function makeScopedStreamFl(items, workers, seq) {
  const stage = seq
    ? `|> Stream.map (work_item 13)`
    : `|> Stream.map_effect_par { concurrency = Some ${workers}; unordered = false } (work_item 13)`;
  return `module Bench.Scaling.ScopedStream exposing (main)

import Host
import Int
import Resource
import Stream

type Pool = Pool { salt : Int }

spin : Int -> Int -> Int -> Int
let spin k salt v =
  if k <= 0 then v else spin (k - 1) salt ((v * 37 + salt + k) % 1009)

work_item : Int -> Int -> Int
let work_item = spin 256

slow_fold : (Int, Int) -> Int -> (Int, Int)
let slow_fold (acc, cnt) y =
  let extra = if cnt % 64 == 0 then spin 32 7 y else y
  ((acc * 31 + extra) % 1000003, cnt + 1)

main : Unit ->{IO, Async; AppError} Unit
let main () =
  let (checksum, kept) = scope {
    let _p = Resource.make (task { Pool { salt = 13 } }) (fun _ _ -> ())
    Stream.range 1 ${items}
    ${stage}
    |> Stream.filter (fun x -> x % 2 == 0)
    |> Stream.run_fold (0, 0) slow_fold
  }
  Host.raw_stdout_line ("stream checksum=" ++ Int.to_string checksum ++ " kept=" ++ Int.to_string kept)
`;
}

export function makeScopedStreamGo(items, workers) {
  return `package main

import (
	"fmt"
	"sync"
)

func spin(k int, salt, v int32) int32 {
	for ; k > 0; k-- {
		v = (v*37 + salt + int32(k)) % 1009
	}
	return v
}

func main() {
	const items = ${items}
	const workers = ${workers}
	type res struct {
		idx int
		val int32
	}
	jobs := make(chan int, workers*2)
	done := make(chan res, workers*2)
	var wg sync.WaitGroup
	for t := 0; t < workers; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for x := range jobs {
				done <- res{idx: x, val: spin(256, 13, int32(x))}
			}
		}()
	}
	go func() {
		for x := 1; x <= items; x++ {
			jobs <- x
		}
		close(jobs)
		wg.Wait()
		close(done)
	}()
	buf := make(map[int]int32, workers*4)
	next := 1
	var acc, kept int32
	for r := range done {
		buf[r.idx] = r.val
		for {
			y, ok := buf[next]
			if !ok {
				break
			}
			delete(buf, next)
			next++
			if y%2 == 0 {
				extra := y
				if kept%64 == 0 {
					extra = spin(32, 7, y)
				}
				acc = (acc*31 + extra) % 1000003
				kept++
			}
		}
	}
	fmt.Printf("stream checksum=%d kept=%d\\n", acc, kept)
}
`;
}

export function makeCancelStormFl(waves, numChunks, chunkSize, workers, seq) {
  const total = numChunks * chunkSize;
  const cfgExpr = seq
    ? `OwnedArray.sequential_config ${chunkSize}`
    : `OwnedArray.workers_config ${workers} ${chunkSize}`;
  return `module Bench.Scaling.CancelStorm exposing (main)

import Host
import Int
import List
import OwnedArray

burn : Int -> Int -> Int
let burn k v =
  if k <= 0 then v else burn (k - 1) ((v * 37 + 13) % 1009)

run_slice : OwnedArray.Slice s Int -> Int -> Int -> Int ->{State} Int
let run_slice s i len acc =
  if i >= len then acc
  else
    match OwnedArray.slice_get s i with
    | Ok x -> run_slice s (i + 1) len ((acc + burn 64 x) % 1000003)
    | Err _ -> acc

sum_list : List Int -> Int -> Int -> Int -> Int
let sum_list xs i n acc =
  if i >= n then acc
  else
    match List.at i xs with
    | Some v -> sum_list xs (i + 1) n ((acc + v) % 1000003)
    | None -> acc

run_waves : Int -> OwnedArray.ChunkConfig -> OwnedArray.OwnedArray Int -> Int -> Int -> Int ->{State, Async} (Int, Int, Int, OwnedArray.OwnedArray Int)
let run_waves rem cfg arr aborted live_sum rec_hash =
  if rem <= 0 then (aborted, live_sum, rec_hash, arr)
  else
    let (live_after, ab, arr1) =
      match OwnedArray.try_parallel_chunks cfg arr (fun (idx, s) ->
        if idx == 1 then Err "abort"
        else Ok (run_slice s 0 (OwnedArray.slice_length s) 0)
      ) with
      | Err (OwnedArray.ChunkFailed info, back) -> (info.live_writers_after_drain, 1, back)
      | Err (OwnedArray.Interrupted info, back) -> (info.live_writers_after_drain, 1, back)
      | Ok (_, back) -> (0, 0, back)
    let (vals, arr2) =
      OwnedArray.parallel_chunks cfg arr1 (fun (_, s) -> run_slice s 0 (OwnedArray.slice_length s) 0)
    let h = sum_list vals 0 (List.length vals) 0
    run_waves (rem - 1) cfg arr2 (aborted + ab) (live_sum + live_after) ((rec_hash + h) % 1000003)

main : Unit ->{IO, Async; AppError} Unit
let main () =
  let arr = OwnedArray.initialize ${total} (fun i -> (i * 19 + 7) % 991)
  let cfg = ${cfgExpr}
  let (aborted, live_sum, rec_hash, back) = run_waves ${waves} cfg arr 0 0 0
  ignore back
  Host.raw_stdout_line (
    "cancel waves=" ++ Int.to_string aborted
    ++ " live=" ++ Int.to_string live_sum
    ++ " rec=" ++ Int.to_string rec_hash
  )
`;
}

export function makeCancelStormGo(waves, numChunks, chunkSize, workers) {
  const total = numChunks * chunkSize;
  return `package main

import (
	"context"
	"fmt"
	"sync"
	"sync/atomic"
)

func burn(k int, v int32) int32 {
	for i := 0; i < k; i++ {
		v = (v*37 + 13) % 1009
	}
	return v
}

func runSlice(sl []int32) int32 {
	var acc int32
	for _, x := range sl {
		acc = (acc + burn(64, x)) % 1000003
	}
	return acc
}

func main() {
	const waves = ${waves}
	const numChunks = ${numChunks}
	const chunkSize = ${chunkSize}
	const total = ${total}
	const workers = ${workers}
	arr := make([]int32, total)
	for i := 0; i < total; i++ {
		arr[i] = int32((i*19 + 7) % 991)
	}
	var aborted, liveSum, recHash int32
	for wv := 0; wv < waves; wv++ {
		ctx, cancel := context.WithCancel(context.Background())
		var live atomic.Int64
		jobs := make(chan int, numChunks)
		for c := 0; c < numChunks; c++ {
			jobs <- c
		}
		close(jobs)
		var wg sync.WaitGroup
		var failed atomic.Bool
		for t := 0; t < workers; t++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for idx := range jobs {
					if ctx.Err() != nil {
						return
					}
					live.Add(1)
					if idx == 1 {
						failed.Store(true)
						cancel()
					} else {
						_ = runSlice(arr[idx*chunkSize : (idx+1)*chunkSize])
					}
					live.Add(-1)
				}
			}()
		}
		wg.Wait()
		cancel()
		if failed.Load() {
			aborted++
		}
		liveSum += int32(live.Load())

		out := make([]int32, numChunks)
		rjobs := make(chan int, numChunks)
		for c := 0; c < numChunks; c++ {
			rjobs <- c
		}
		close(rjobs)
		var rwg sync.WaitGroup
		for t := 0; t < workers; t++ {
			rwg.Add(1)
			go func() {
				defer rwg.Done()
				for idx := range rjobs {
					out[idx] = runSlice(arr[idx*chunkSize : (idx+1)*chunkSize])
				}
			}()
		}
		rwg.Wait()
		var h int32
		for _, v := range out {
			h = (h + v) % 1000003
		}
		recHash = (recHash + h) % 1000003
	}
	fmt.Printf("cancel waves=%d live=%d rec=%d\\n", aborted, liveSum, recHash)
}
`;
}

export function makeSeqControlFl(steps) {
  return `module Bench.Scaling.SeqControl exposing (main)

import Host
import Int

step : Int -> Int -> Int
let step n x =
  if n <= 0 then x else step (n - 1) (((x * 1664525 + 1013904223) % 1000000007 + 1000000007) % 1000000007)

main : Unit ->{IO; AppError} Unit
let main () =
  Host.raw_stdout_line ("seq=" ++ Int.to_string (step ${steps} 42))
`;
}

export function makeSeqControlGo(steps) {
  return `package main

import "fmt"

func main() {
	var x int32 = 42
	for i := 0; i < ${steps}; i++ {
		x = ((x*1664525 + 1013904223) % 1000000007 + 1000000007) % 1000000007
	}
	fmt.Printf("seq=%d\\n", x)
}
`;
}
