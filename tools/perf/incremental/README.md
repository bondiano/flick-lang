# Incremental compilation workloads

Measure an unchanged release compiler and a candidate on the same host. Each CLI sample launches fresh processes against an initially empty project cache and package cache. The harness executes each successful program, checks its expected stdout, and compares the bytes and relative paths of every output file against a clean build at the same path. A rejected edit must produce the expected diagnostic code and the clean compiler's full diagnostics. The editor uses a long-lived LSP session and a new process for each comparison. [RFC workload and metric definitions](https://github.com/bondiano/flick-lang/issues/1407#issuecomment-7305626880)

The [wave-0 results](results/README.md) include all three matched rounds, compiler work counts and the separate `just perf` measurements. To print every timing comparison from the published samples, run `node tools/perf/incremental/report.mjs tools/perf/incremental/results/wave-0.jsonl.gz`.

## Reproduce the comparison

The published run compares the RFC baseline `8cf00f968` with `eba2564d0`. Use the Rust and Node versions in the checkouts, pnpm from `package.json`, Git, Go and the platform's `/usr/bin/time` on macOS or GNU/Linux. On Linux install GNU time. Run the following in a shell from the repository root. The released JavaScript optimizer executes inside the backend component. The control builds that component with cross-module optimizer summaries disabled. Within each revision, the CLI, runtime, standard library and program source stay fixed.

```sh
runner="$PWD"
bench=$(mktemp -d)
for variant in baseline candidate
do
  case "$variant" in
    baseline) rev=8cf00f968e1ad11bc93f6ec336cff31af88745d5 ;;
    candidate) rev=eba2564d07f89ad8ecb6a3b9a334b09df067d001 ;;
  esac
  checkout="$bench/src-$variant"
  control="$bench/opt-$variant"
  git worktree add --quiet --detach "$checkout" "$rev"
  git worktree add --quiet --detach "$control" "$rev"
  (cd "$checkout" && pnpm install --frozen-lockfile && pnpm -C runtime build)
  node tools/perf/incremental/compiler.mjs --source "$checkout" \
    --target-dir "$bench/target-$variant" --out "$bench/$variant"
  git -C "$control" apply "$runner/tools/perf/incremental/optimizer-control.patch"
  (cd "$control" && just update-component js)
done
node tools/perf/incremental/run.mjs \
  --baseline "$bench/baseline" --baseline-root "$bench/src-baseline" \
  --candidate "$bench/candidate" --candidate-root "$bench/src-candidate" \
  --baseline-optimizer-backends "$bench/opt-baseline/backends" \
  --candidate-optimizer-backends "$bench/opt-candidate/backends" \
  --rounds 3 --out "$bench/results.jsonl"
node tools/perf/incremental/report.mjs "$bench/results.jsonl"
```

`--cases noop,body,ide-edits` selects individual histories. The output path must be new. Each line records the environment, one sample, or the end of the run. The report accepts plain JSONL and gzip. It checks every requested case, compiler and round before calculating paired ratios. The build helper writes a manifest next to the executable. The runner verifies the binary digest against that manifest and the checkout, standard library, built JS runtime and backend inputs against the recorded revision. It records the optimizer component digest, harness sources, host, tool versions and load averages with the samples. To compare a different compiler, build a release and a matching optimizer control from that revision.

## Edit histories

| Workload | Independent observation |
| --- | --- |
| No-op, comment, leaf body | The cold program prints 42. A repeated build and a library comment preserve 42. The edited function changes the unchanged caller's output to 43. |
| Signature, nominal | The caller receives `FLICK-T003` when the provider changes its result type or replaces a `Ticket` with a different nominal type of the same layout. |
| Instance body, coherence | Changing the selected method changes 18 to 19. Adding the overlapping list instance produces `FLICK-C003`. |
| Layout, inline body | Adding a record field preserves the observed value 17. Changing the exported projection changes the caller's result from `["Ada"]` to `["Ada!"]`. |
| Target, optimizer | Switch JS to Go and observe 42. For the optimizer switch, replace the JS component while keeping the CLI fixed. Inspect the emitted caller to distinguish the inlined projection from the cross-module call and execute both programs. |
| Independent copies | Separate projects use the same locked package. Both copies print 11. Editing the second prints 37. The compiler trace identifies requests to specialize `Geo.repeat` when the compiler exposes that information. |
| Branch switch, deletion | Switch actual Git branches A→B→A and observe 42→43→42. Remove the stored build entry, recover the original artifact, and execute it again. |
| Wide imports, deep imports, generic code | A graph with 64 leaf imports prints 2016 then 2017, a 32-module chain prints 31 then 32, and 32 instantiations with different record types print 496 then 528. The generic project uses Go. |
| Competing processes | Build two projects at separate paths against one empty shared cache, first sequentially and then concurrently. Time both processes to completion and verify both programs against independent clean outputs. |
| Editor | Open an integer declaration, insert a comment, change its type to `String`, introduce `FLICK-T003` and repair the source. Compare hover contents, positions and published diagnostics after each edit. |

The runner prewarms the external Wasmtime and Go tool caches. Every timed history receives a private copy of that same seed. Builds within a history can fill their copy. The OS page cache is warm or subject to ordinary eviction. Round order alternates by scenario and compiler. Each measured process starts with the store state established by the preceding step of that history. Clean comparison, execution of emitted programs and disk inventory are outside the build timer. A second request for the same clean snapshot can reuse its recorded oracle. The editor timer runs from an open or full-text edit through diagnostics and the hover reply.

## Growth with the size of a project

The histories above compare two compilers on one size. `scale.mjs` compares one compiler on two sizes: 5 and 30 copies of the modules of `examples/mtl`, about 3.6k and 22k lines, under names of their own and joined by one entry. The projects differ in size and nothing else, so the ratio of the two times is what an edit pays for modules it does not touch.

```sh
cargo build --release -p flick
node tools/perf/incremental/scale.mjs                          # everything, three minutes
node tools/perf/incremental/scale.mjs --only check,js-release  # half a minute
```

Each project has its own copy of `std` and its own cache; only the compiled backends are shared. `body` edits a value inside one function, `export` adds an export no module reads to the module the others of its copy import, and `std` does the same in `List`. `modules checked` is the count from `--timings`. Read it before the times: it does not depend on the host. The goal for `body` is a ratio of at most 1.5.

## Reading the numbers

The raw CLI steps contain wall time, OS peak RSS, the compiler's stage and phase microseconds, named byte metrics, per-module decisions and output digests. The cache inventory records files, bytes and index bytes on disk. A whole-build hit has zero specialization requests. For a build that requested templates, its reuse fraction is `reused / (built + reused)`. A missing counter stays unknown. The editor samples current RSS after each reply and records the kernel high-water mark where available.

| Raw observation | What it measures |
| --- | --- |
| `Checking build cache`, `Restoring cached artifacts`, `Emitting backend output` | Attempts, whole-build hits and emission stages entered, counted independently of their duration. |
| `modules`, `module-cache` | Completed module checks and actual decisions for the project's modules. `not storable` identifies an ineligible entry. A missing decision gives no evidence about eligibility. |
| `backend prepare: program CBOR encode`, `program_bytes`, `inputs_bytes` | Time to encode the backend request's program, and the sizes of its two payloads. |
| `backend host request validation (decode #1)`, `backend result validation #1` | Time in the host's first request and result validation. The separate `backend cache key` stage is conditional on determinism verification. |
| `built-in modules read from their cache` | Reading and decoding stored built-ins together. The timings do not break out rehydration from filesystem time. |
| `build cache key`, `backend component digest` | On the candidate, building the whole-action key and hashing loaded backend component bytes. |
| `Go templates for <module>` | Size of a returned specialization page. The compiler can return a page without writing it. |
| Serial and concurrent pair wall times | Measured critical path for two competing compiler processes. Individual process times and RSS are recorded. Internal lock wait has no independent timer. |

Neither measured compiler exposes total CAS reads and writes, allocator totals, global hashing and rehydration time, or remote action validation traffic. Storage occupancy includes mutable cache entries at rest. Calculating write amplification requires an additional byte-level observation across writes and evictions. Future counters can be compared on the same fixtures.

Wide imports, deep imports and generic instantiations are the preselected heavy workloads. Compare matched rounds on the same machine. The report gives median times, median paired speedup and the range of paired observations. It evaluates the proposed cold overhead ceiling of 5% and the proposed 2× warm speedup for exact repeats and edited rebuilds. These comparisons span two whole compiler revisions. They cannot isolate the cost of a single implementation change. Three rounds show the observed variation and do not establish a population confidence interval.

The compiler's existing release gates run independently with `just perf` and `just ratchet`. The measurements here do not change those budgets. The harness exercises existing CLI and editor behavior. Existing semantic-model and Lean contracts cover the same language and runtime rules.
