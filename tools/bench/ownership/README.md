# Ownership optimization baselines

Changing one insertion site in the emitted Go program for `tools/bench/hashmap.fl` reduced whole-process wall time by 13.7% in the median paired run. The same fresh-map construction in isolation used 68.4% fewer allocations. The four-target experiment measures specific operations to guide the release compiler work in [#1677](https://github.com/bondiano/flick-lang/issues/1677).

## First series

| Workload | Baseline median | Candidate median | Paired speedup | Structural observation |
| --- | ---: | ---: | ---: | --- |
| JS, two writes to an eight-field record | 9.16 ns | 2.16 ns | 4.20× | Hand-specialized copy vs exclusive stores. The general runtime overlay separately measured 1,168.63 ns. |
| Go, build a HAMT with 10,000 inserts | 3.096 ms | 0.782 ms | 3.94× | 102,329 → 32,386 allocations and 9,140,984 → 1,559,216 allocated bytes per map. |
| Go, complete release hashmap program | 10.631 ms | 9.225 ms | 1.159× | One specialized call in the initial fold. Stdout was `[16668333, 5000, 31250000]` in every run. |
| Direct Wasm, eight-field record | 8.82 ns | 7.27 ns | 1.21× | Hand-specialized copy vs exclusive stores, 32 → 0 guest-arena bytes/update. The emitted spread measured 8.31 ns and 40 bytes. |
| VM, bounded read of a boxed field | 41.53 ns | 12.56 ns | 3.42× | One counted retain/release pair → zero per read. Both variants allocated zero VM cells during the local loop. |

All five comparisons favored the candidate in nine of nine pairs. The counts apply to the stated workload. The JS benchmark measures a runtime call or hand-specialized JavaScript, and the VM benchmark calls the real heap operations used by the Engine. Only the Go program row measures the whole application process, including startup and output. The Wasm timings include a call from JS into an actual compiled module.

**Shared values.** JS forks the record at the first write after saving a snapshot and checks both records against a scalar oracle. Go keeps the 5,000-key intermediate map, checks its entries and finishes with persistent updates (69,873 allocations). The direct Wasm candidate performs one original 40-byte persistent update during a 200,000-update run that keeps a snapshot. The VM escaping-field control retains the old parent and the child, then reads the child after releasing both parent versions. Both modes observe 40,000 duplicates, 20,000 fallbacks and zero live cells at teardown. Their 1.008× timing ratio provides a control for noise.

**What changes in each experiment.** Known record shape already saves JS enumeration and sorting. The ownership comparison starts with the shape-copy path. Go microbenchmarks prebuild identical pairs and the hashing witness. The existing `HashMapFromList` also amortizes call and wrapper overhead over the batch. The whole-program prototype independently tests one call-site substitution in the actual loop with all downstream work included. The Wasm shape-copy body is slightly slower than the current fieldwise spread on this host. It still reduces arena consumption from 40 to 32 bytes. The local VM projection can use a bounded loan even with a shared immutable parent.

## Append growth and the VM uniqueness check

| Go list size | Repeated persistent append, µs/build | Exclusive append, µs/build | Allocations/build | Allocated bytes/build |
| ---: | ---: | ---: | ---: | ---: |
| 256 | 14.43 | 0.66 | 256 → 8 | 138,720 → 2,040 |
| 1,024 | 140.75 | 2.29 | 1,024 → 11 | 2,235,872 → 12,920 |
| 4,096 | 1,448.64 | 6.64 | 4,096 → 14 | 35,454,432 → 49,784 |

The emitted typed helper `ListAppendSlice` copies the whole prefix on each append. The prototype starts both builders with a nil slice and uses Go's ordinary capacity growth in the exclusive case. The large ratio at 4,096 reflects quadratic copying versus amortized growth in this particular loop. The live-branch fixture gives two continuations the same backing tail and checks every element after conflicting writes. One fork copy suffices. At 4,096 elements the two finished branches take 6,145 → 17 allocations.

The second VM probe specializes the existing three-field `update_labels` path at a fresh, writable record. Removing its reference-count guard and the accompanying object lookup lowered median time from 110.60 to 91.14 ns/update (1.205× paired, all nine pairs faster). Both paths already reused the record one million times, allocated zero new VM cells, and charged 28 million fuel units. With an older root retained, both paths used the original dynamic update and made 100,000 fallbacks and 100,000 allocations. This cost reduction is independent of the borrowed projection above.

[Go append kernel and overlapping-tail control](go/append_test.go) · [VM uniqueness probe](../../../vm/bench/ownership/reuse.md) · [Supplemental samples](extra-samples.json)

## Reproduce

The baseline checkout `f2ec3701c` contains the harness and the compiler, runtimes and backend components from the measured revision `feaee23e3`. Run from the repository root with the Node version from `.tool-versions` on `PATH`. [Baseline checkout](https://github.com/bondiano/flick-lang/tree/f2ec3701cf144fb89d22d7f0872e99762277d919)

```sh
cargo build --locked --release -p flick
python3 tools/bench/ownership/run.py --flick target/release/flick --node "$(command -v node)" --pairs 9 > target/ownership-samples.json
python3 vm/bench/ownership/reuse_build.py
python3 tools/bench/ownership/extra.py --vm target/ownership-vm-reuse/release/ownership-reuse-probe --pairs 9 > target/ownership-extra.json
python3 tools/bench/ownership/report.py target/ownership-samples.json target/ownership-extra.json
```

Measured on an Apple M4 Max, 64 GiB, arm64, macOS 26.6.2, Node 24.18.0, Go 1.27.4 and Rust 1.100.1. The raw sample metadata identifies the compiler binary and both backend components by SHA-256. The CLI worktree and the benchmark base have the same Git tree, `5c69cf16ff2e6b82d7217f39a8027a3aac4fcbdf`.

**Sampling.** JS uses fresh Node processes, four warmup loops and eight timed 20,000-update loops per sample. Go uses `GOGC=400`, one processor for the map benchmark and twelve repetitions of a map build per sample. The complete Go binaries are rebuilt with identical flags, warmed once and timed in alternating order. VM samples use fresh release executables with one million local reads or 20,000 shared iterations. Each of nine fresh V8 Wasm processes warms all variants, pre-grows memory, and rotates three 200,000-call blocks per variant. Use the median of those three blocks as that process's observation. The supplemental series uses twelve list builds per Go sample and fresh VM processes with one million local or 100,000 shared updates. All speedups are medians of matched baseline/candidate ratios. Quartiles in the report use linear interpolation.

[Raw samples](samples.json) · [Go end-to-end harness](go_program.py) · [Direct Wasm fixture and protocol](wasm/README.md) · [VM probe and protocol](../../../vm/bench/ownership/README.md)

## Compare a change with the baseline

Run the reproduction commands in the implementation checkout with its own CLI, runtimes and backend components. Keep the two tracked JSON files as the historical reference. The new samples go under `target/`. Print the two reports separately and compare the same workload, mode and unit in each.

```sh
suite=tools/bench/ownership
python3 "$suite/report.py" "$suite/samples.json" "$suite/extra-samples.json" > target/ownership-baseline.md
python3 "$suite/report.py" target/ownership-samples.json target/ownership-extra.json > target/ownership-current.md
diff -u target/ownership-baseline.md target/ownership-current.md
```

For example, the historical `persistent` column for the complete Go program is the ordinary release output (10.631 ms). Compare the new compiler's ordinary output on `tools/bench/hashmap.fl` with that column and check stdout against `[16668333, 5000, 31250000]`. The historical `fresh` column (9.225 ms) measures the hand specialization. For kernel changes, include the corresponding allocation, arena-byte or reference-count totals from the JSON and the shared-value control.

The paired speedup in each report uses observations from that run. To report a paired speedup between revisions, alternate the two release builds on the same host with matching toolchains and inputs. Link the raw samples, revisions and emitted operation from the implementation issue under [#1677](https://github.com/bondiano/flick-lang/issues/1677).

The Go call-site substitution and the Wasm module patch check the code shape they were written for. The VM guard probe always builds from the historical source. When an implementation changes those paths, measure its ordinary release output with the same fixture and output checks, and keep the original probes available for reruns. The JS runtime kernel and the VM heap probes measure individual operations. An end-to-end compiler claim also needs the emitted program.
