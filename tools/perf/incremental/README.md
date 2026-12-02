# Incremental compilation workloads

Measure an unchanged release compiler and a candidate on the same host. Each CLI sample launches fresh processes against an initially empty project cache and package cache. The harness executes each successful program, checks its expected stdout, and compares the bytes and relative paths of every output file against a clean build at the same path. A rejected edit must produce the expected diagnostic code and the clean compiler's full diagnostics. The editor uses a long-lived LSP session and a new process for each comparison. [RFC workload and metric definitions](https://github.com/bondiano/flick-lang/issues/1407#issuecomment-7305626880)

## Reproduce the comparison

The published run compares the RFC baseline `8cf00f968` with `eba2564d0`. Use the Rust and Node versions in the checkouts, pnpm from `package.json`, Git, Go and the platform's `/usr/bin/time` on macOS or GNU/Linux. On Linux install GNU time. Run the following in a shell from the repository root. The alternate compiler for each revision changes one native optimizer setting from two inlining rounds to one. Each pair uses the same standard library, runtime and backend components.

```sh
runner="$PWD"
bench=$(mktemp -d)
for variant in baseline candidate
do
  case "$variant" in
    baseline) rev=8cf00f968e1ad11bc93f6ec336cff31af88745d5 ;;
    candidate) rev=eba2564d07f89ad8ecb6a3b9a334b09df067d001 ;;
  esac
  for build in "$variant" "opt-$variant"
  do
    checkout="$bench/src-$build"
    git worktree add --quiet --detach "$checkout" "$rev"
    if [ "$build" = "opt-$variant" ]; then
      git -C "$checkout" apply "$runner/tools/perf/incremental/optimizer-control.patch"
    else
      (cd "$checkout" && pnpm install --frozen-lockfile && pnpm -C runtime build)
    fi
    (cd "$checkout" && CARGO_TARGET_DIR="$bench/target-$build" cargo build --locked --release -p flick)
    cp "$bench/target-$build/release/flick" "$bench/$build"
  done
done
node tools/perf/incremental/run.mjs \
  --baseline "$bench/baseline" --baseline-root "$bench/src-baseline" \
  --candidate "$bench/candidate" --candidate-root "$bench/src-candidate" \
  --baseline-optimizer "$bench/opt-baseline" --candidate-optimizer "$bench/opt-candidate" \
  --rounds 3 --out "$bench/results.jsonl"
node tools/perf/incremental/report.mjs "$bench/results.jsonl"
```

`--cases noop,body,ide-edits` selects individual histories. The output path must be new. Each line records the environment, one sample, or the end of the run. The report accepts plain JSONL and gzip. It checks every requested case, compiler and round before calculating paired ratios. The release executable's SHA-256, Git trees, backend digests, inlining-control patch, harness sources, tool versions, host and one-, five- and fifteen-minute load averages are recorded alongside the observations. The existing whole-build cache observes the executable’s size and modification time. The optimizer switch measures that conservative miss when a binary with different optimizer code is deployed. Rebuilding identical sources can also change the key. When testing a different compiler, supply that revision's executable, checkout and matching control.

## Edit histories

| Workload | Independent observation |
| --- | --- |
| No-op, comment, leaf body | The cold program prints 42. A repeated build and a library comment preserve 42. The edited function changes the unchanged caller's output to 43. |
| Signature, nominal | The caller receives `FLICK-T003` when the provider changes its result type or replaces a `Ticket` with a different nominal type of the same layout. |
| Instance body, coherence | Changing the selected method changes 18 to 19. Adding the overlapping list instance produces `FLICK-C003`. |
| Layout, inline body | Adding a record field preserves the observed value 17. Changing the exported projection changes the caller's result from `["Ada"]` to `["Ada!"]`. |
| Target, optimizer | Switch JS to Go, or replace the native compiler with its changed optimizer while keeping backend and runtime fixed. The output still has to be 42. |
| Independent copies | Separate projects use the same locked package. Both copies print 11. Editing the second prints 37. The compiler trace identifies requests to specialize `Geo.repeat` when the compiler exposes that information. |
| Branch switch, deletion | Switch actual Git branches A→B→A and observe 42→43→42. Remove the stored build entry, recover the original artifact, and execute it again. |
| Wide imports, deep imports, generic code | A graph with 64 leaf imports prints 2016 then 2017, a 32-module chain prints 31 then 32, and 32 instantiations with different record types print 496 then 528. The generic project uses Go. |
| Competing processes | Build two projects at separate paths against one empty shared cache, first sequentially and then concurrently. Time both processes to completion and verify both programs against independent clean outputs. |
| Editor | Open an integer declaration, insert a comment, change its type to `String`, introduce `FLICK-T003` and repair the source. Compare hover contents, positions and published diagnostics after each edit. |

The runner prewarms the external Wasmtime and Go tool caches. The OS page cache is warm or subject to ordinary eviction. Round order alternates by scenario and compiler. Each measured process starts with the store state established by the preceding step of that history. Clean comparison, execution of emitted programs and disk inventory are outside the build timer. A second request for the same clean snapshot can reuse its recorded oracle. The editor timer runs from an open or full-text edit through diagnostics and the hover reply.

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
