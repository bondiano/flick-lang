# Incremental compilation, wave 0

This run compares the RFC's original compiler with the compiler at the start of this measurement change. The comparison revision predates the typed-identity API in PR #1622. The release executables came from separate clean checkouts. The sample header records their Git trees, binary digests, runtime and backend component digests, and the hashes of the measurement scripts. [RFC baseline `8cf00f968`](https://github.com/bondiano/flick-lang/commit/8cf00f968e1ad11bc93f6ec336cff31af88745d5) · [Comparison revision `eba2564d0`](https://github.com/bondiano/flick-lang/commit/eba2564d07f89ad8ecb6a3b9a334b09df067d001)

The run started on 2026-12-02 at 20:01 UTC on a shared Apple M4 Max with 16 logical CPUs and 64 GiB of RAM, running Darwin 25.6.0 on arm64. Both builds used Rust 1.100.1. The harness used Node 24.18.0, Go 1.27.4 and Git 2.56.1. Each history began with empty Flick caches and a private copy of the same prewarmed external tool caches. The Wasmtime seed contained 34,628,059 bytes and the Go seed held 187,352,596 bytes. [Workloads and reproduction commands](../README.md)

The 19 workloads ran on each compiler in three rounds, giving 114 histories. All 354 measured steps matched their clean reference for that revision. Each successful CLI program produced its expected stdout. The editor's diagnostics and hover results matched a fresh server at every edit. The compressed samples contain the inputs for all 59 timing comparisons. [Raw samples](wave-0.jsonl.gz)

The one-minute system load recorded before each history ranged from 7.1 to 76.9. Documentation tests ran during the first round. Compiler order alternated within each workload across rounds. The ranges below describe three paired observations on this host. They are particularly wide for concurrent builds.

## Preselected workloads

Exact repeats met the proposed 2× speedup for wide and deep imports. Their paired median cold overheads were 2.8% and 3.1%, within the proposed 5% ceiling. The generic Go program took 35.5% longer cold. Its unchanged and edited rebuilds accelerated by 1.07× and 1.05×. All three edited workloads fell short of 2×.

Times are medians in milliseconds. Speedup is the median of baseline time divided by candidate time within each round.

| Workload | Step | Pairs | Baseline ms | Candidate ms | Paired speedup (min…max) | Target |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| wide | cold | 3 | 4969.5 | 5110.5 | 0.97× (0.97…0.99) | ≤5% met |
| wide | warm | 3 | 332.3 | 65.2 | 4.93× (4.69…5.10) | ≥2× met |
| wide | edit | 3 | 911.8 | 596.2 | 1.52× (1.46…1.53) | ≥2× missed |
| deep | cold | 3 | 4972.4 | 5313.8 | 0.97× (0.92…0.98) | ≤5% met |
| deep | warm | 3 | 326.3 | 58.2 | 5.35× (4.42…5.60) | ≥2× met |
| deep | edit | 3 | 873.9 | 560.9 | 1.47× (1.24…1.61) | ≥2× missed |
| generic | cold | 3 | 5009.3 | 6753.9 | 0.74× (0.72…0.74) | ≤5% missed |
| generic | warm | 3 | 151.8 | 137.9 | 1.07× (1.06…1.10) | ≥2× missed |
| generic | edit | 3 | 1107.8 | 1022.3 | 1.05× (1.02…1.09) | ≥2× missed |

## Reuse across edits

Each compiler hit the whole-build cache on 3 of 3 unchanged no-op requests, with zero checks and emissions. Median time fell from 317.3 ms to 70.0 ms across revisions. On each leaf body edit both compilers checked one of the three modules and restored the other two. Both invoked the backend on 3 of 3 edited builds. The medians were 861.1 ms and 616.4 ms. A comment-only edit produced the same work counts, with medians of 845.8 ms and 673.6 ms.

Across the three wide edits each compiler restored modules on 189 of 195 cache decisions. On the deep edits it restored 96 of 99. After the small leaf body edit the stored caches occupied 12,528,127 and 13,849,324 bytes. Their index files accounted for 3,905 and 3,929 bytes respectively. These are sizes on disk after each history. Global CAS traffic, lock wait and remote validation need additional instrumentation.

The candidate built the locked Go specialization for `Geo.repeat` on all 3 cold requests. An independent project reused it on 3 of 3 requests, with a median build time of 1,028.5 ms. Changing the second project's argument reused the template on another 3 of 3 requests, took a median of 990.4 ms, and changed stdout from 11 to 37. The baseline produced the same outputs and took 1,052.9 ms and 1,082.7 ms respectively. Its compiler trace predates specialization counters.

Changing an editor declaration from `Int` to `String` took 24.6 ms on the baseline and 24.1 ms on the candidate, measured from the edit through diagnostics and hover. Both reported `FLICK-T003` when the declared type and implementation disagreed, then cleared it on repair.

The candidate's two-process critical path had a median of 5,524.1 ms in sequence and 5,285.1 ms in parallel. The corresponding baseline medians were 6,033.0 ms and 5,166.2 ms. The paired cross-revision speedup for the concurrent schedule ranged from 0.95× to 2.83×. Across single-build CLI steps, the OS-reported peak RSS ranged from 49.5 to 303.8 MiB on the baseline and from 10.8 to 764.0 MiB on the candidate.

## Standard performance gate

On this host, `just perf` measured all 21 of its existing metrics. Five exceeded their configured tolerances. The Go binary-size workload used the repository's pinned Go 1.23.0. The comparison above uses the Go version recorded in the matched samples. [Full standard measurements and budget failures](wave-0-perf.json)

| Metric | Measurement | Budget including tolerance |
| --- | ---: | ---: |
| Compiler check corpus | 27,355 ms | 4,250 ms |
| Rebuild after an MTL edit | 3,408 ms | 1,050 ms |
| MTL artifact-cache hit | 144 ms | 90 ms |
| LSP hover after an edit, p95 | 80.1 ms | 68.75 ms |
| LSP peak RSS | 226.2 MiB | 150 MiB |
