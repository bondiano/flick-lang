# Type-level reduction bounds and measurements (#1377)

This report records the resource limits, deterministic work counters, native/WASM parity checks, and wall-clock / memory measurements for type-level reduction across cold checks, warm repeated imports, editor edits, and cancelled live hovers.

## Environment and dataset

- **Base revision**: `3b796024baf13b5f35c07805205879fb5f20106c` (with the `#1377` branch applied)
- **Date**: 2026-12-07 UTC
- **Hardware**: AMD Ryzen 9 9950X3D (16 cores / 32 logical CPUs), 60.4 GiB RAM
- **OS**: Linux `6.6.87.2-microsoft-standard-WSL2` x86_64
- **Toolchain**: `rustc 1.100.1 (20ddd0171 2026-11-25)`, Node.js `v24.22.3`, Binaryen `wasm-opt` 133
- **Workloads**:
  - `banner_1x`: `examples/advent-of-typescript-2023/src/Advent/Day20.fl` (`ToAsciiArt AdventFont "   * : * Merry * : *   \n  Christmas  "`, 6-row block-glyph result checked in full)
  - `banner_2x`: doubled line width (`"   * : * Merry * : *      * : * Merry * : *   \n  Christmas    Christmas  "`, full 6-row doubled result checked in type equality even while IDE display truncates)
  - `sudoku`: `examples/advent-of-typescript-2023/src/Advent/Day22.fl` (`Validate Board1 -> Yes`, `Validate LatinSquare -> No`)
  - `row_transform`: `examples/type-level-records/src/Records/Dto.fl` (`V2 (Public User)` and `Patch (Public User)`)
  - `lsp_edits`: interactive edits (unrelated edit, dependent `type let` helper body edit, and `$/cancelRequest` during `JoinAcc 200 "" "ab"` followed by a non-poisoned recovery hover)
- **Raw samples**: [samples.json](samples.json) · [wasm-parity.json](wasm-parity.json)

## Enforced resource bounds

Every bound fires **before** allocation and reports its exact `BudgetKind` (`FLICK-T100` in compilation, `TypeQueryStatus::Exhausted { kind, reason }` in IDE/REPL/WASM queries), distinct from type mismatch (`FLICK-T003`), blocked neutral term (`Blocked`), invalid domain (`Domain`), and cancellation (`Cancelled`). No existing repository performance or WASM size budget was loosened.

| Limit (`BudgetKind`) | Compile default (`EvalBudget::COMPILE`) | Interactive default (`EvalBudget::INTERACTIVE`) | What fires before allocation |
| --- | ---: | ---: | --- |
| `steps` | 100,000 | 10,000 | Charged reduction steps and deep `==`/`!=` structural & symbol comparison steps |
| `depth` | 500 | 250 | Non-tail call / recursion frame depth |
| `nodes` | 250,000 | 50,000 | Newly materialized type/index nodes (and cached value node size on memo hit) |
| `symbol_bytes` | 1,048,576 (1 MiB) | 262,144 (256 KiB) | Single symbol length and cumulative allocated UTF-8 bytes across `Symbol.*` / `Row.*` operations |
| `int_bits` | 128 | 128 | Signed integer bit width in `Succ` and integer arithmetic (`+`, `-`, `*`, `/`, `%`) |

## Deterministic counters (native and `wasm32` parity)

`flick-core::types::type_let::cost_tests` (native) and `tools/perf/type-reduction/wasm-parity.mjs` (compiled `wasm32-unknown-unknown` `flick_wasm.wasm`) assert identical counter totals and exact ±1 boundary failures on the same closed inputs.

### Pinned parity fixtures

| Expression | Status | Steps | Max depth | Nodes | Symbol bytes | Memo hits / misses |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `RepeatSym 4 "x"` | computed | 14 | 7 | 34 | 0 | 0 / 4 |
| `JoinMany 4 "abcd"` | computed | 14 | 11 | 34 | 40 | 0 / 4 |
| `JoinMany 4 "abcd"` (`max_symbol_bytes = 39`) | exhausted (`symbol_bytes`) | 14 | 11 | 33 | 24 | 0 / 4 |
| `DeepEq 2` | computed | 17 | 6 | 38 | 2 | 1 / 2 |
| `DeepEq 12` | computed | 57 | 16 | 128 | 22 | 1 / 12 |
| `ReusePair 4` | computed | 22 | 12 | 57 | 34 | 1 / 4 |

### Benchmark workload counters (collected via `Session.eval_type_query` in `wasm32`)

| Workload | Display truncated | Steps | Max depth | Nodes | Symbol bytes | Memo hits / misses |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `banner_1x` | no | 3,014 | 50 | 9,389 | 6,048 | 1 / 69 |
| `banner_2x` | yes | 5,966 | 96 | 18,605 | 23,537 | 1 / 141 |
| `sudoku` (`Validate Board1`) | no | 17,168 | 37 | 41,871 | 1,092 | 26 / 5 |
| `sudoku` (`Validate LatinSquare`) | no | 11,172 | 37 | 27,045 | 756 | 18 / 5 |
| `row_transform` (`V2 (Public User)`) | no | 22 | 11 | 51 | 17 | 0 / 1 |
| `row_transform` (`Patch (Public User)`) | no | 22 | 11 | 48 | 17 | 0 / 1 |

Doubling the banner input (`banner_1x` → `banner_2x`) scales steps and nodes linearly (1.98×) while `symbol_bytes_allocated` grows quadratically (3.89×: 6,048 → 23,537 bytes) from left-fold `Symbol.Append`, directly exercising the pre-allocation `symbol_bytes` guardrail.

## Wall-clock time and memory (uninstrumented release binary)

Counter collection above runs in dedicated `Session.eval_type_query` queries; wall-clock CLI and LSP measurements below run the uninstrumented release `target/release/flick` binary with no diagnostic trace active (`fuel.diag = None`), separating deterministic counter queries from timing measurements.

### CLI check: cold process vs warm repeated import (`n = 5` runs each)

Cold runs start with an empty `XDG_CACHE_HOME` (building stdlib interfaces from scratch); warm runs reuse a prewarmed cache. Peak RSS is kernel `ru_maxrss` (`resource.RUSAGE_CHILDREN`).

| Workload | Cold median (ms) | Cold IQR (ms) | Cold peak RSS median (MiB) | Warm median (ms) | Warm IQR (ms) | Warm peak RSS median (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `banner_1x` | 5,385.3 | 119.5 | 487.0 | 17.8 | 3.1 | 38.3 |
| `banner_2x` | 6,430.2 | 235.1 | 482.9 | 17.0 | 1.2 | 37.8 |
| `sudoku` | 5,268.8 | 216.0 | 485.3 | 19.2 | 1.1 | 38.6 |
| `row_transform` | 6,212.2 | 2,543.8 | 487.6 | 31.3 | 37.6 | 37.8 |

### LSP interactive edits and cancellation (`n = 15` samples after 3 warmups)

Edit latencies include the LSP worker's 15 ms analysis debounce. Peak and retained RSS are sampled from `/proc/<pid>/status` (`VmHWM` / `VmRSS`) across each fresh LSP session.

| Scenario | Median (ms) | IQR (ms) | p95 (ms) | Peak / retained RSS (MiB) |
| --- | ---: | ---: | ---: | ---: |
| `lsp_banner` — unrelated edit + hover (`ToAsciiArt`) | 27.1 | 6.7 | 42.0 | 548.3 / 548.3 |
| `lsp_edits` — unrelated edit + hover (`Derived "ok"`) | 17.4 | 0.26 | 17.6 | 541.8 / 541.8 |
| `lsp_edits` — dependent `Helper` edit + updated hover | 17.2 | 0.25 | 17.8 | 541.8 / 541.8 |
| `lsp_edits` — cancelled live edit (`JoinAcc` + `$/cancelRequest`) | 0.25 | 0.05 | 0.48 | 541.8 / 541.8 |

## Comparing by the outer constructor (#2631)

Measured on 2026-12-26 on the host above. Each workload is one module of 60 functions, `f : A -> B` with `let f x = x`, where `A` and `B` are lists of 150–156 numbers that a `type let rec` builds. Native times are the fastest of eight `flick check` runs with a warm cache, both binaries built with one profile. Wasm times are the fastest of three `Session.update` calls in Node. The slow baseline ran once.

| Workload | Native before | Native after | Wasm before | Wasm after |
| --- | ---: | ---: | ---: | ---: |
| short, `Add 2 3` against `5` | 34 ms | 33 ms | 10 ms | 13 ms |
| equal lists | 175 ms | 158 ms | 189 ms | 200 ms |
| a list against `[]` | 97 ms | 94 ms | 91 ms | 105 ms |
| the first item differs | 152 ms | 146 ms | 166 ms | 162 ms |
| the last item differs | 152 ms | 147 ms | 165 ms | 167 ms |
| the rest is a variable | 75,360 ms | 520 ms | 73,257 ms | 372 ms |

In the rows that differ, the lists are arguments of an alias that ignores them, so the module is accepted. With an empty cache, a module without such lists takes about 1.5 s with either binary.

**Merged: no copies of what follows a constructor.** A list whose rest is unknown stays a chain of `Cons`. Normalizing it copied the rest at every constructor, and the comparison normalized the rest again at every constructor, which took cubic time. Both now borrow the rest and reduce only its end. The passes that expand aliases, name type variables and publish interfaces copied the rest in the same way and no longer do. Peak memory of the last row stays at 111 MiB. The pinned steps, depth and nodes of `cost_tests` and `wasm-parity.mjs` do not change.

**Not merged**, for lack of a benefit. These prototypes also ran on six workloads whose calls wait for a variable of the function until it is used.

| Prototype | Result |
| --- | --- |
| Reduce each side once per comparison instead of twice | no measurable difference |
| Compare the outer constructors first and stop when they differ | no measurable difference: the rest of the check takes the time |
| Keep the values of closed calls for the whole module | one workload of 13 improves, 410 → 147 ms |

The own modules of `advent-of-typescript-2023`, `type-level-records` and `type-recursion` check in the same time with the baseline, the merged change plus the first prototype, and the third prototype (537, 52 and 44 ms).

The controls of the issue hold: with `Down (Pred 0)`, a recursive `Down` and one that matches its argument report `FLICK-T096`, and `type let Down _ = 0` passes.

## WASM bundle and repository gates

- **`just wasm` / `just docs-wasm`**: passed (`flick_wasm.wasm`: **8,309,454 bytes raw** ≤ 10,000,000, **2,989,867 bytes gzipped** ≤ 2,990,000; `flick_vm_wasm.wasm`: **7,227,000 bytes raw** ≤ 7,260,000, **2,170,320 bytes gzipped** ≤ 2,200,000)
- **`just ratchet`**: passed (`no budget changed since origin/main`)
- **`just bundle-size`**: passed all 13 tracked JS bundles (`pure` 12.6/13 KB, `pure-rt` 5.5/6 KB, `counter` 116.6/118 KB, `counter-rt` 80.1/81 KB, `playground` 139.0/150 KB, `playground-rt` 102.4/150 KB, `atoms` 116.4/117 KB, `atoms-rt` 79.9/80 KB, `rpc` 55.6/56 KB, `rpc-rt` 7.8/8 KB, `email` 47.8/48 KB, `email-rt` 11.7/12 KB, `fullstack` 55.9/56 KB)
- **`just type-level-examples`**: passed all 8 projects (`type-level-basics`, `type-literals`, `type-recursion`, `type-library`, `row-policies`, `type-level-sonar`, `type-level-records`, `advent-of-typescript-2023`) across `check`, `prove`, `test`, and `run`
- **`just perf`** (WSL2 host): passed `check.corpus` (3,773 ms ≤ 4,250 ms), `build.scaling.ratio` (0.22× ≤ 1.5×), `lsp.soak.rss.growth` (0.0 MiB ≤ 1.5 MiB), `vm.dispatch` (379.8 ms ≤ 675 ms), `load.json.go.rps` (28,608 req/s), `load.json.go.binary` (9,620,214 bytes), `load.ssr.rps` (7,652 req/s), `load.ssr.rss.peak` (402.2 MiB), `load.*.cold_start` (16 ms / 429 ms), and `repl.first_eval` (189 ms ≤ 500 ms). Host-dependent WSL2/toolchain metrics exceeded CI runner budgets as on baseline (`build.mtl.{miss,emit,hit}`: 1,089 / 863 / 107 ms; `lsp.{hover,hover_after_edit,completion_after_dot,hover_after_interface_edit}.p95`: 2.4 / 84.8 / 877.7 / 719.5 ms; `lsp.rss.peak`: 158.8 MiB; `vm.runtime.binary`: 24,497,992 bytes; `console.go`: 28.4 ms); no budgets were loosened.

## Reproduction

```bash
cargo test -p flick-core --lib types::type_let::cost_tests
cargo test -p flick-wasm --lib ide::ide_tests::type_let
just docs-wasm
node tools/perf/type-reduction/wasm-parity.mjs --out tools/perf/type-reduction/results/wasm-parity.json
cargo build --release -p flick
node tools/perf/type-reduction/bench.mjs target/release/flick --runs 5 --lsp-samples 15 --out tools/perf/type-reduction/results/samples.json
just ratchet
just bundle-size
just perf
```
