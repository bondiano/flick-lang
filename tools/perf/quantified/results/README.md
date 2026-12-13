# Quantified constraint benchmark report (`baseline`)

Baseline measurements on `a2f37023038034aa26264bd85023f0c4bb11ce4d` (with minimal zero-overhead-when-off `--timings` frontend/solver counters) capturing raw machine-readable samples in [baseline.json](baseline.json).

## Key baseline findings

- **Go (`flick/go@0.3.0`, release) — 5.2× to 8.5× quantified runtime penalty (#1977/#1978)**: Because `CanonicalDict::from_static` returns `None` for `Dict::Lambda`/`Dict::Apply`, Variant `B` (quantified) stays unspecialized on concrete stacks and runs at the same speed as existential dynamic Variant `D` (`51.55 ms` vs `54.24 ms` at depth 2; `113.99 ms` vs `128.46 ms` at depth 8), compared to `9.89 ms` / `14.96 ms` for Variant `A` (explicit) and `10.08 ms` / `13.40 ms` for Variant `C` (concrete). Inspected Go code proxies confirm `Inst=176, Super=166` for `B` at depth 8 vs `Inst=16, Super=3` for `A` and `Inst=0, Super=0` for `C`.
- **JS (`flick/js@0.3.0`, `rt`, release) — 1.4× to 2.8× quantified runtime penalty & zero hoisting (#1977/#1978)**: Because `is_closed_dict` rejects `Dict::Lambda`/`Dict::Apply`, Variant `B` hoists zero dictionary constants (`$dc=0, $dm=0`) at every depth while `A` hoists `$dc=2..8` and `C` hoists `$dc=3..15, $dm=3`. At depth 2 (20,000 iterations), `B` takes `162.97 ms` CPU vs `91.96 ms` (`A`, 1.77×) and `58.15 ms` (`C`, 2.80×); at depth 8 (5,000 iterations), `B` takes `308.22 ms` vs `189.33 ms` (`A`, 1.63×) and `154.71 ms` (`C`, 1.99×).
- **VM (`flick-vm`, Engine interpreted & native)**: Direct leak-free (`allocations === frees`) interpreted counters separate dictionary work cleanly from Cranelift native regions: at depth 2, `B` executes `1,360,278` allocations and `680,156` frames (+28.3% allocs / +36.0% frames vs `A`; +51.1% allocs / +41.7% frames vs `C`); at depth 8, `B` executes `2,266,391` allocations (+41.6% vs `A`, +46.6% vs `C`). At depth 8, `B`'s `.fvm` image (`168,616 B`) is smaller than `A`'s (`198,718 B`) because `B` passes fewer explicit dictionary parameters.
- **Wasm (`flick/wasm@0.3.0`, `wasm/node`) — explicitly unsupported (`FLICK-P012`)**: All four variants are rejected during target lowering (`FLICK-P012`): `A`/`B`/`C` fail with `unsupported Wasm seed expression: runtime dictionary` on `<-` (`SpecExpr::MethodCall` for higher-kinded `Monad (ReaderT ...)`), and `D` fails with `Wasm seed cannot lower runtime class dictionaries` on `add_shipping`. The separate `flick-vm-wasm` wasm32 VM path was not run on this host (`wasm-bindgen` and `wasm-opt` unavailable).
- **Compile-time solver scaling & cache bypasses (#1979)**: All depths `1, 2, 4, 8, 16, 32` check cleanly within default solver limits (`steps=100,000`, `depth=256`). Variant `B` exhibits quadratic solver-step and IR `Dict::Apply` growth with depth (`51 → 1,353` steps and `3 → 1,088` `Dict::Apply` nodes from depth 1 to 32), and bypasses the ground entailment cache whenever quantified givens are active (`18 → 72 → 288` bypassed lookups for `repeats = 1, 4, 16` at depth 2, compared to `72 → 174 → 582` cache hits in `A`). At depth 32, however, `A`'s 65 explicit constraints spend more total entail time (`622.66 ms`) than `B`'s 33 constraints (`383.48 ms`) due to closure construction over larger explicit given lists.
- **Environment variance**: Deterministic counters (solver steps/cache counts, IR proxies, Go/JS static proxies, VM interpreted counters, and emitted byte counts) have zero variance. Wall/CPU timings were collected on a shared WSL2 host under elevated background load (`25.48` before, `29.36` after); runtime comparisons mitigate drift by running `A`/`B`/`C`/`D` in rotated alternated `tools/bench/rusage` groups (`7` runs after warm-up, taking minimum CPU ms), and compile timings report medians and IQR across `5` fresh processes. No regression budgets are added yet until clean-host noise bounds are collected alongside #1977/#1978/#1979.

## Environment and protocol

- **Revision**: `a2f37023038034aa26264bd85023f0c4bb11ce4d` (dirty working tree)
- **Date**: 2026-12-13T05:06:47.928Z
- **Hardware / OS**: AMD Ryzen 9 9950X3D 16-Core Processor (32 logical CPUs, 60.4 GiB RAM) · linux 6.6.87.2-microsoft-standard-WSL2 x64
- **Toolchains**: rustc 1.100.1 (20ddd0171 2026-11-25) · Node v24.22.3 · go version go1.27.4 linux/amd64 · `GOGC=400`
- **Binaries**: `target/release/flick` (sha256 `f010ebe958ed`) · `target/release/flick-vm` (sha256 `d32d4b7e493e`)
- **Host load average**: `25.48 25.21 17.44` before, `29.36 35.49 25.70` after
- **Workload & oracle**: subtotal `2500 + 200 = 2700`, dynamic bias witness `2500 + 200 + 1 = 2701`, base loop iterations `20000`, compile runs `5`, alternated runtime runs `7`, warmups `1`
- **Peak RSS**: python3 resource.getrusage(RUSAGE_CHILDREN).ru_maxrss

### Metric classification

- **Direct timing / direct size / direct counter**: measured wall/CPU time, exact emitted bytes, compiler `--timings` solver counters, `flick-vm --stats-json`, and Wasm `flick_heap_*` counters.
- **Structural proxy**: static counts over `program.ir.json`, emitted JS, inspected Go source, or Wasm binary sections (never presented as dynamic runtime call counts).
- **Unavailable / unsupported**: target instrumentation not emitted by the binary or backend diagnostics rejecting a variant (never marked passing).

## Compile-time phases: cold, warm, and module edits

| Variant | Phase | Wall median (ms) | IQR (ms) | Parse (ms) | Check (ms) | Entail (ms) | Peak RSS (MiB) | Solver steps | Cache hit / miss / quant-bypass |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | cold | 627.26 | 19.96 | 0.37 | 34.45 | 4.67 | 325.62 | 59 | 72 / 25 / 0 |
| A (explicit) | warm | 24.43 | 1.39 | 0.18 | — | — | 34.83 | — | — |
| A (explicit) | edit consumer | 39.78 | 2.44 | 0.18 | 13.04 | 1.85 | 48.83 | 31 | 62 / 20 / 0 |
| A (explicit) | edit upstream | 47.38 | 5.01 | — | 20.73 | 2.66 | — | — | — |
| B (quantified) | cold | 729.82 | 68.43 | 0.38 | 43.80 | 6.17 | 329.14 | 63 | 48 / 23 / 18 |
| B (quantified) | warm | 24.65 | 0.97 | 0.19 | — | — | 34.82 | — | — |
| B (quantified) | edit consumer | 39.81 | 0.68 | 0.20 | 14.06 | 2.46 | 48.76 | 31 | 38 / 18 / 18 |
| B (quantified) | edit upstream | 49.17 | 0.47 | — | 21.87 | 2.65 | — | — | — |
| C (concrete) | cold | 721.62 | 34.11 | 0.36 | 38.87 | 3.67 | 327.11 | 48 | 69 / 32 / 0 |
| C (concrete) | warm | 22.91 | 0.41 | 0.16 | — | — | 35.07 | — | — |
| C (concrete) | edit consumer | 37.62 | 0.21 | 0.17 | 11.79 | 0.57 | 48.57 | 20 | 59 / 27 / 0 |
| C (concrete) | edit upstream | 44.70 | 0.55 | — | 19.92 | 2.61 | — | — | — |
| D (dynamic) | cold | 653.76 | 45.54 | 0.55 | 53.42 | 10.01 | 327.05 | 109 | 40 / 36 / 42 |
| D (dynamic) | warm | 55.02 | 18.48 | 0.47 | — | — | 35.77 | — | — |
| D (dynamic) | edit consumer | 52.54 | 80.75 | 0.31 | 20.54 | 4.97 | 49.39 | 37 | 27 / 31 / 42 |
| D (dynamic) | edit upstream | 67.43 | 0.80 | — | 38.26 | 6.24 | — | — | — |

## Compile-time & IR depth scaling (warm stdlib)

| Depth | Variant | Status | Check (ms) | Entail (ms) | Steps | Closures (quant) | Cache bypass (quant) | Max depth | IR `Dict::Lambda` / `Dict::Apply` / `max_dict_depth` (proxy) |
| ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | A (explicit) | ok | 37.40 | 3.86 | 48 | 238 (0) | 0 | 2 | 0 / 0 / 4 |
| 1 | B (quantified) | ok | 60.37 | 6.91 | 51 | 237 (35) | 14 | 2 | 2 / 3 / 5 |
| 1 | C (concrete) | ok | 28.56 | 3.26 | 41 | 217 (0) | 0 | 2 | 0 / 0 / 4 |
| 1 | D (dynamic) | ok | 52.65 | 8.21 | 94 | 461 (68) | 38 | 2 | 5 / 3 / 5 |
| 2 | A (explicit) | ok | 32.25 | 4.73 | 59 | 272 (0) | 0 | 2 | 0 / 0 / 4 |
| 2 | B (quantified) | ok | 32.89 | 5.27 | 63 | 268 (51) | 18 | 3 | 2 / 8 / 6 |
| 2 | C (concrete) | ok | 29.58 | 3.32 | 48 | 239 (0) | 0 | 3 | 0 / 0 / 4 |
| 2 | D (dynamic) | ok | 51.82 | 10.03 | 109 | 513 (93) | 42 | 3 | 5 / 8 / 6 |
| 4 | A (explicit) | ok | 38.24 | 8.17 | 81 | 340 (0) | 0 | 2 | 0 / 0 / 5 |
| 4 | B (quantified) | ok | 38.74 | 9.59 | 93 | 330 (83) | 26 | 5 | 2 / 24 / 8 |
| 4 | C (concrete) | ok | 32.55 | 3.75 | 60 | 283 (0) | 0 | 5 | 0 / 0 / 5 |
| 4 | D (dynamic) | ok | 153.46 | 31.71 | 145 | 617 (143) | 50 | 5 | 5 / 24 / 8 |
| 8 | A (explicit) | ok | 59.74 | 22.85 | 125 | 476 (0) | 0 | 2 | 0 / 0 / 9 |
| 8 | B (quantified) | ok | 62.50 | 25.12 | 177 | 454 (147) | 42 | 9 | 2 / 80 / 12 |
| 8 | C (concrete) | ok | 83.01 | 10.63 | 84 | 371 (0) | 0 | 9 | 0 / 0 / 9 |
| 8 | D (dynamic) | ok | 183.21 | 73.58 | 241 | 825 (243) | 66 | 9 | 5 / 80 / 12 |
| 16 | A (explicit) | ok | 178.79 | 105.90 | 213 | 748 (0) | 0 | 2 | 0 / 0 / 17 |
| 16 | B (quantified) | ok | 149.92 | 86.60 | 441 | 702 (275) | 74 | 17 | 2 / 288 / 20 |
| 16 | C (concrete) | ok | 85.79 | 13.09 | 132 | 547 (0) | 0 | 17 | 0 / 0 / 17 |
| 16 | D (dynamic) | ok | 266.11 | 136.53 | 529 | 1241 (443) | 98 | 17 | 5 / 288 / 20 |
| 32 | A (explicit) | ok | 844.73 | 622.66 | 389 | 1292 (0) | 0 | 2 | 0 / 0 / 33 |
| 32 | B (quantified) | ok | 585.53 | 383.48 | 1353 | 1198 (531) | 138 | 33 | 2 / 1088 / 36 |
| 32 | C (concrete) | ok | 374.55 | 42.38 | 228 | 899 (0) | 0 | 33 | 0 / 0 / 33 |
| 32 | D (dynamic) | ok | 1123.37 | 611.72 | 1489 | 2073 (843) | 162 | 33 | 5 / 1088 / 36 |

## Repeated evidence uses & imported vs single-module classes

| Imported classes | Repeats | Variant | Check (ms) | Entail (ms) | Steps | Closures (quant) | Quant applies | Cache hit / miss / quant-bypass |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| cross-module | 1 | A (explicit) | 32.36 | 4.77 | 59 | 272 (0) | 0 | 72 / 25 / 0 |
| cross-module | 1 | B (quantified) | 33.88 | 5.29 | 63 | 268 (51) | 8 | 48 / 23 / 18 |
| cross-module | 4 | A (explicit) | 40.51 | 8.91 | 110 | 473 (0) | 0 | 174 / 25 / 0 |
| cross-module | 4 | B (quantified) | 45.35 | 11.85 | 132 | 463 (204) | 32 | 90 / 23 / 72 |
| cross-module | 16 | A (explicit) | 81.26 | 27.34 | 314 | 1277 (0) | 0 | 582 / 25 / 0 |
| cross-module | 16 | B (quantified) | 89.13 | 38.56 | 408 | 1243 (816) | 128 | 258 / 23 / 288 |
| single-module | 1 | A (explicit) | 62.52 | 8.48 | 59 | 272 (0) | 0 | 76 / 21 / 0 |
| single-module | 1 | B (quantified) | 50.56 | 8.64 | 63 | 268 (51) | 8 | 52 / 19 / 18 |
| single-module | 4 | A (explicit) | 39.75 | 9.66 | 110 | 473 (0) | 0 | 178 / 21 / 0 |
| single-module | 4 | B (quantified) | 53.13 | 17.50 | 132 | 463 (204) | 32 | 94 / 19 / 72 |
| single-module | 16 | A (explicit) | 150.52 | 59.20 | 314 | 1277 (0) | 0 | 586 / 21 / 0 |
| single-module | 16 | B (quantified) | 85.87 | 39.79 | 408 | 1243 (816) | 128 | 262 / 19 / 288 |

## Solver pass, missing, and overlap scaling

| Depth | Case | Expected | Observed | Check (ms) | Entail (ms) | Steps | Closures (quant) | Max depth |
| ---: | --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | pass | pass | pass | 12.98 | 0.69 | 6 | 20 (20) | 2 |
| 1 | missing | FLICK-C001 | FLICK-C001 | 11.90 | 0.71 | 11 | 23 (23) | 2 |
| 1 | overlap_quant | FLICK-C003 | FLICK-C003 | 12.98 | 1.17 | 6 | 22 (22) | 1 |
| 1 | overlap_global | FLICK-C003 | FLICK-C003 | 17.59 | 1.04 | 16 | 53 (22) | 2 |
| 2 | pass | pass | pass | 12.62 | 1.32 | 11 | 28 (28) | 3 |
| 2 | missing | FLICK-C001 | FLICK-C001 | 12.46 | 1.42 | 20 | 32 (32) | 3 |
| 2 | overlap_quant | FLICK-C003 | FLICK-C003 | 13.36 | 1.86 | 9 | 30 (30) | 2 |
| 2 | overlap_global | FLICK-C003 | FLICK-C003 | 16.76 | 1.65 | 19 | 61 (30) | 2 |
| 4 | pass | pass | pass | 19.53 | 5.16 | 24 | 44 (44) | 5 |
| 4 | missing | FLICK-C001 | FLICK-C001 | 15.12 | 4.09 | 44 | 50 (50) | 5 |
| 4 | overlap_quant | FLICK-C003 | FLICK-C003 | 15.36 | 4.19 | 18 | 46 (46) | 4 |
| 4 | overlap_global | FLICK-C003 | FLICK-C003 | 19.20 | 3.86 | 28 | 77 (46) | 4 |
| 8 | pass | pass | pass | 22.76 | 11.49 | 62 | 76 (76) | 9 |
| 8 | missing | FLICK-C001 | FLICK-C001 | 78.67 | 47.43 | 116 | 86 (86) | 9 |
| 8 | overlap_quant | FLICK-C003 | FLICK-C003 | 33.05 | 17.54 | 48 | 78 (78) | 8 |
| 8 | overlap_global | FLICK-C003 | FLICK-C003 | 28.93 | 12.13 | 58 | 109 (78) | 8 |
| 16 | pass | pass | pass | 114.50 | 80.47 | 186 | 140 (140) | 17 |
| 16 | missing | FLICK-C001 | FLICK-C001 | 99.69 | 78.85 | 356 | 158 (158) | 17 |
| 16 | overlap_quant | FLICK-C003 | FLICK-C003 | 65.06 | 48.19 | 156 | 142 (142) | 16 |
| 16 | overlap_global | FLICK-C003 | FLICK-C003 | 62.57 | 44.38 | 166 | 173 (142) | 16 |
| 32 | pass | pass | pass | 212.55 | 190.48 | 626 | 268 (268) | 33 |
| 32 | missing | FLICK-C001 | FLICK-C001 | 232.27 | 210.75 | 1220 | 302 (302) | 33 |
| 32 | overlap_quant | FLICK-C003 | FLICK-C003 | 247.98 | 225.10 | 564 | 270 (270) | 32 |
| 32 | overlap_global | FLICK-C003 | FLICK-C003 | 502.29 | 429.17 | 574 | 301 (270) | 32 |

## Multi-backend runtime, output bytes, and structural proxies

### Depth 1 · `release` · 20000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 7 / 19 | 0 | 5 | 26 | 38 | 4 |
| B (quantified) | 2 | 3 | 16 | 6 / 16 | 0 | 5 | 26 | 38 | 5 |
| C (concrete) | 0 | 0 | 10 | 7 / 17 | 0 | 2 | 26 | 38 | 4 |
| D (dynamic) | 5 | 3 | 31 | 15 / 18 | 3 | 8 | 48 | 75 | 5 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 977.68 | 21.46 | 113.93 native / 146.37 interp cpu | 5696 | 108,564 (.fvm) | interp: dispatches=3680852, allocs=580170, frames=240090; native regions=11 | — |
| vm | B (quantified) | ok | 259.18 | 127.12 | 113.60 native / 169.75 interp cpu | 5680 | 107,778 (.fvm) | interp: dispatches=4220916, allocs=700182, frames=340102; native regions=11 | — |
| vm | C (concrete) | ok | 224.72 | 129.11 | 107.00 native / 125.01 interp cpu | 5350 | 105,105 (.fvm) | interp: dispatches=3260774, allocs=500150, frames=200081; native regions=11 | — |
| vm | D (dynamic) | ok | 306.61 | 128.86 | 165.56 native / 211.83 interp cpu | 8278 | 163,761 (.fvm) | interp: dispatches=5261339, allocs=800256, frames=420149; native regions=12 | — |
| js-rt | A (explicit) | ok | 426.46 | 56.26 | 56.46 cpu / 47.21 wall | 2823 | 8,868 user / 14,207 total | unavailable | hoist($dc=1,$dm=0), super=13, instCalls=17, =>=78 |
| js-rt | B (quantified) | ok | 405.65 | 54.10 | 79.68 cpu / 60.43 wall | 3984 | 8,875 user / 14,214 total | unavailable | hoist($dc=0,$dm=0), super=16, instCalls=18, =>=80 |
| js-rt | C (concrete) | ok | 414.82 | 57.25 | 47.05 cpu / 41.01 wall | 2353 | 8,807 user / 14,146 total | unavailable | hoist($dc=0,$dm=3), super=10, instCalls=21, =>=78 |
| js-rt | D (dynamic) | ok | 427.21 | 57.16 | 80.74 cpu / 61.69 wall | 4037 | 16,919 user / 22,258 total | unavailable | hoist($dc=0,$dm=0), super=31, instCalls=40, =>=166 |
| go | A (explicit) | ok | 2543.69 | 61.98 | 4.86 cpu / 4.68 wall | 243 | 2,636,016 bin | unavailable | Inst=2, Super=3, Call=0, func=5 |
| go | B (quantified) | ok | 613.92 | 59.66 | 25.19 cpu / 21.96 wall | 1259 | 2,648,832 bin | unavailable | Inst=8, Super=12, Call=0, func=5 |
| go | C (concrete) | ok | 616.23 | 58.37 | 4.77 cpu / 4.62 wall | 238 | 2,635,939 bin | unavailable | Inst=0, Super=0, Call=0, func=3 |
| go | D (dynamic) | ok | 645.57 | 59.92 | 24.73 cpu / 24.14 wall | 1237 | 2,704,760 bin | unavailable | Inst=5, Super=6, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 390.38 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 385.99 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 417.04 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 489.78 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 1 · `debug` · 20000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 7 / 19 | 0 | 5 | 26 | 38 | 4 |
| B (quantified) | 2 | 3 | 16 | 6 / 16 | 0 | 5 | 26 | 38 | 5 |
| C (concrete) | 0 | 0 | 10 | 7 / 17 | 0 | 2 | 26 | 38 | 4 |
| D (dynamic) | 5 | 3 | 31 | 15 / 18 | 3 | 8 | 48 | 75 | 5 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 423.61 | 211.03 | 110.68 native / 142.15 interp cpu | 5534 | 108,564 (.fvm) | interp: dispatches=3680852, allocs=580170, frames=240090; native regions=11 | — |
| vm | B (quantified) | ok | 184.13 | 110.25 | 108.13 native / 170.58 interp cpu | 5407 | 107,778 (.fvm) | interp: dispatches=4220916, allocs=700182, frames=340102; native regions=11 | — |
| vm | C (concrete) | ok | 171.88 | 100.27 | 106.74 native / 122.82 interp cpu | 5337 | 105,105 (.fvm) | interp: dispatches=3260774, allocs=500150, frames=200081; native regions=11 | — |
| vm | D (dynamic) | ok | 187.25 | 99.94 | 163.39 native / 210.11 interp cpu | 8170 | 163,757 (.fvm) | interp: dispatches=5261339, allocs=800256, frames=420149; native regions=12 | — |
| js-rt | A (explicit) | ok | 522.91 | 90.82 | 78.74 cpu / 66.17 wall | 3937 | 7,307 user / 12,036 total | unavailable | hoist($dc=0,$dm=0), super=13, instCalls=7, =>=73 |
| js-rt | B (quantified) | ok | 533.36 | 111.81 | 96.23 cpu / 71.32 wall | 4811 | 7,234 user / 11,963 total | unavailable | hoist($dc=0,$dm=0), super=16, instCalls=6, =>=75 |
| js-rt | C (concrete) | ok | 648.68 | 61.84 | 82.99 cpu / 62.72 wall | 4149 | 7,032 user / 11,761 total | unavailable | hoist($dc=0,$dm=0), super=10, instCalls=7, =>=71 |
| js-rt | D (dynamic) | ok | 444.07 | 62.78 | 95.67 cpu / 71.78 wall | 4784 | 13,514 user / 18,243 total | unavailable | hoist($dc=0,$dm=0), super=31, instCalls=15, =>=151 |
| go | A (explicit) | ok | 649.50 | 45.88 | 3.12 cpu / 6.83 wall | 156 | 2,661,607 bin | unavailable | Inst=2, Super=3, Call=0, func=5 |
| go | B (quantified) | ok | 621.91 | 45.94 | 22.96 cpu / 23.64 wall | 1148 | 2,656,435 bin | unavailable | Inst=5, Super=6, Call=0, func=3 |
| go | C (concrete) | ok | 671.40 | 47.46 | 6.42 cpu / 6.08 wall | 321 | 2,644,495 bin | unavailable | Inst=2, Super=0, Call=0, func=3 |
| go | D (dynamic) | ok | 708.28 | 51.17 | 25.72 cpu / 24.09 wall | 1286 | 2,716,058 bin | unavailable | Inst=5, Super=6, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 417.07 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 396.27 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 397.80 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 444.85 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 2 · `release` · 20000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 13 / 25 | 0 | 7 | 28 | 38 | 4 |
| B (quantified) | 2 | 8 | 21 | 6 / 19 | 0 | 7 | 28 | 38 | 6 |
| C (concrete) | 0 | 0 | 10 | 12 / 21 | 0 | 4 | 28 | 38 | 4 |
| D (dynamic) | 5 | 8 | 36 | 15 / 21 | 6 | 10 | 50 | 75 | 6 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 182.55 | 104.49 | 194.52 native / 278.49 interp cpu | 9726 | 135,996 (.fvm) | interp: dispatches=6501276, allocs=1060245, frames=500133; native regions=11 | — |
| vm | B (quantified) | ok | 328.28 | 152.06 | 189.15 native / 334.27 interp cpu | 9457 | 133,565 (.fvm) | interp: dispatches=7641419, allocs=1360278, frames=680156; native regions=11 | — |
| vm | C (concrete) | ok | 474.73 | 275.91 | 182.72 native / 249.43 interp cpu | 9136 | 129,421 (.fvm) | interp: dispatches=5881143, allocs=900209, frames=480121; native regions=11 | — |
| vm | D (dynamic) | ok | 210.98 | 111.32 | 263.12 native / 400.12 interp cpu | 13156 | 209,397 (.fvm) | interp: dispatches=9142074, allocs=1480390, frames=860236; native regions=12 | — |
| js-rt | A (explicit) | ok | 450.75 | 61.30 | 91.96 cpu / 66.92 wall | 4598 | 9,297 user / 14,636 total | unavailable | hoist($dc=2,$dm=0), super=13, instCalls=18, =>=78 |
| js-rt | B (quantified) | ok | 446.69 | 61.49 | 162.97 cpu / 109.17 wall | 8149 | 9,236 user / 14,575 total | unavailable | hoist($dc=0,$dm=0), super=21, instCalls=18, =>=80 |
| js-rt | C (concrete) | ok | 675.39 | 111.90 | 58.15 cpu / 45.76 wall | 2908 | 9,303 user / 14,642 total | unavailable | hoist($dc=3,$dm=3), super=10, instCalls=26, =>=78 |
| js-rt | D (dynamic) | ok | 620.30 | 66.47 | 170.00 cpu / 119.16 wall | 8500 | 17,595 user / 22,934 total | unavailable | hoist($dc=0,$dm=0), super=36, instCalls=40, =>=166 |
| go | A (explicit) | ok | 968.45 | 94.90 | 9.89 cpu / 9.86 wall | 495 | 2,673,720 bin | unavailable | Inst=4, Super=3, Call=0, func=7 |
| go | B (quantified) | ok | 2122.21 | 283.59 | 51.55 cpu / 44.48 wall | 2577 | 2,691,268 bin | unavailable | Inst=20, Super=22, Call=0, func=5 |
| go | C (concrete) | ok | 732.75 | 63.39 | 10.08 cpu / 9.56 wall | 504 | 2,673,572 bin | unavailable | Inst=0, Super=0, Call=0, func=5 |
| go | D (dynamic) | ok | 742.98 | 66.92 | 54.24 cpu / 49.21 wall | 2712 | 2,764,867 bin | unavailable | Inst=12, Super=11, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 529.81 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 410.05 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 421.19 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 436.90 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 2 · `debug` · 20000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 13 / 25 | 0 | 7 | 28 | 38 | 4 |
| B (quantified) | 2 | 8 | 21 | 6 / 19 | 0 | 7 | 28 | 38 | 6 |
| C (concrete) | 0 | 0 | 10 | 12 / 21 | 0 | 4 | 28 | 38 | 4 |
| D (dynamic) | 5 | 8 | 36 | 15 / 21 | 6 | 10 | 50 | 75 | 6 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 179.34 | 102.51 | 198.17 native / 275.06 interp cpu | 9909 | 135,996 (.fvm) | interp: dispatches=6501276, allocs=1060245, frames=500133; native regions=11 | — |
| vm | B (quantified) | ok | 181.28 | 102.98 | 189.79 native / 330.67 interp cpu | 9489 | 133,565 (.fvm) | interp: dispatches=7641419, allocs=1360278, frames=680156; native regions=11 | — |
| vm | C (concrete) | ok | 187.65 | 108.58 | 183.80 native / 243.50 interp cpu | 9190 | 129,421 (.fvm) | interp: dispatches=5881143, allocs=900209, frames=480121; native regions=11 | — |
| vm | D (dynamic) | ok | 209.68 | 111.99 | 269.04 native / 390.41 interp cpu | 13452 | 209,398 (.fvm) | interp: dispatches=9142074, allocs=1480390, frames=860236; native regions=12 | — |
| js-rt | A (explicit) | ok | 759.59 | 85.76 | 134.90 cpu / 87.95 wall | 6745 | 8,091 user / 12,820 total | unavailable | hoist($dc=0,$dm=0), super=13, instCalls=13, =>=73 |
| js-rt | B (quantified) | ok | 449.48 | 64.88 | 174.24 cpu / 108.25 wall | 8712 | 7,658 user / 12,387 total | unavailable | hoist($dc=0,$dm=0), super=21, instCalls=6, =>=75 |
| js-rt | C (concrete) | ok | 447.16 | 60.33 | 132.61 cpu / 83.96 wall | 6631 | 7,635 user / 12,364 total | unavailable | hoist($dc=0,$dm=0), super=10, instCalls=12, =>=71 |
| js-rt | D (dynamic) | ok | 473.46 | 63.00 | 164.70 cpu / 106.29 wall | 8235 | 14,312 user / 19,041 total | unavailable | hoist($dc=0,$dm=0), super=36, instCalls=15, =>=151 |
| go | A (explicit) | ok | 1092.48 | 49.50 | 15.20 cpu / 15.97 wall | 760 | 2,693,361 bin | unavailable | Inst=4, Super=3, Call=0, func=7 |
| go | B (quantified) | ok | 685.77 | 48.83 | 51.48 cpu / 46.10 wall | 2574 | 2,697,711 bin | unavailable | Inst=12, Super=11, Call=0, func=3 |
| go | C (concrete) | ok | 650.23 | 46.35 | 12.24 cpu / 12.26 wall | 612 | 2,682,364 bin | unavailable | Inst=4, Super=0, Call=0, func=9 |
| go | D (dynamic) | ok | 1088.73 | 61.27 | 54.38 cpu / 65.96 wall | 2719 | 2,769,677 bin | unavailable | Inst=12, Super=11, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 870.46 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 830.77 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 1335.09 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 903.15 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 4 · `release` · 10000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 34 / 37 | 0 | 11 | 32 | 38 | 5 |
| B (quantified) | 2 | 24 | 37 | 6 / 25 | 0 | 11 | 32 | 38 | 8 |
| C (concrete) | 0 | 0 | 10 | 28 / 29 | 0 | 8 | 32 | 38 | 5 |
| D (dynamic) | 5 | 24 | 52 | 15 / 27 | 12 | 14 | 54 | 75 | 8 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 2016.96 | 1362.02 | 403.79 native / 486.94 interp cpu | 40379 | 151,943 (.fvm) | interp: dispatches=6862328, allocs=1200450, frames=550224; native regions=11 | — |
| vm | B (quantified) | ok | 1037.47 | 786.84 | 385.89 native / 599.62 interp cpu | 38589 | 143,050 (.fvm) | interp: dispatches=8302704, allocs=1620546, frames=760278; native regions=11 | — |
| vm | C (concrete) | ok | 769.60 | 545.12 | 404.36 native / 490.37 interp cpu | 40436 | 136,698 (.fvm) | interp: dispatches=6532140, allocs=1110404, frames=550212; native regions=11 | — |
| vm | D (dynamic) | ok | 702.22 | 497.40 | 506.39 native / 706.51 interp cpu | 50639 | 223,905 (.fvm) | interp: dispatches=9754067, allocs=1690754, frames=980453; native regions=12 | — |
| js-rt | A (explicit) | ok | 2698.04 | 480.54 | 156.46 cpu / 243.48 wall | 15646 | 10,126 user / 15,465 total | unavailable | hoist($dc=4,$dm=0), super=13, instCalls=20, =>=78 |
| js-rt | B (quantified) | ok | 1564.63 | 179.93 | 321.47 cpu / 420.48 wall | 32147 | 9,996 user / 15,335 total | unavailable | hoist($dc=0,$dm=0), super=37, instCalls=18, =>=80 |
| js-rt | C (concrete) | ok | 1845.62 | 275.01 | 139.38 cpu / 228.76 wall | 13938 | 10,070 user / 15,409 total | unavailable | hoist($dc=7,$dm=3), super=10, instCalls=34, =>=78 |
| js-rt | D (dynamic) | ok | 3147.23 | 178.12 | 357.46 cpu / 423.30 wall | 35746 | 19,012 user / 24,351 total | unavailable | hoist($dc=0,$dm=0), super=52, instCalls=40, =>=166 |
| go | A (explicit) | ok | 2293.70 | 229.59 | 17.07 cpu / 23.16 wall | 1707 | 2,714,499 bin | unavailable | Inst=8, Super=3, Call=0, func=11 |
| go | B (quantified) | ok | 1895.18 | 294.49 | 122.86 cpu / 136.27 wall | 12286 | 2,709,179 bin | unavailable | Inst=56, Super=54, Call=0, func=5 |
| go | C (concrete) | ok | 2070.91 | 239.80 | 20.94 cpu / 23.64 wall | 2094 | 2,714,167 bin | unavailable | Inst=0, Super=0, Call=0, func=9 |
| go | D (dynamic) | ok | 1533.60 | 188.20 | 127.25 cpu / 134.54 wall | 12725 | 2,782,024 bin | unavailable | Inst=32, Super=27, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 669.12 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 712.65 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 641.92 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 648.06 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 4 · `debug` · 10000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 34 / 37 | 0 | 11 | 32 | 38 | 5 |
| B (quantified) | 2 | 24 | 37 | 6 / 25 | 0 | 11 | 32 | 38 | 8 |
| C (concrete) | 0 | 0 | 10 | 28 / 29 | 0 | 8 | 32 | 38 | 5 |
| D (dynamic) | 5 | 24 | 52 | 15 / 27 | 12 | 14 | 54 | 75 | 8 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 268.36 | 141.17 | 278.73 native / 417.10 interp cpu | 27873 | 151,943 (.fvm) | interp: dispatches=6862328, allocs=1200450, frames=550224; native regions=11 | — |
| vm | B (quantified) | ok | 265.69 | 145.18 | 265.94 native / 514.66 interp cpu | 26594 | 143,050 (.fvm) | interp: dispatches=8302704, allocs=1620546, frames=760278; native regions=11 | — |
| vm | C (concrete) | ok | 241.48 | 134.78 | 253.94 native / 395.64 interp cpu | 25394 | 136,698 (.fvm) | interp: dispatches=6532140, allocs=1110404, frames=550212; native regions=11 | — |
| vm | D (dynamic) | ok | 281.04 | 121.17 | 379.44 native / 589.27 interp cpu | 37944 | 223,905 (.fvm) | interp: dispatches=9754067, allocs=1690754, frames=980453; native regions=12 | — |
| js-rt | A (explicit) | ok | 776.10 | 116.49 | 279.71 cpu / 331.87 wall | 27971 | 10,124 user / 14,853 total | unavailable | hoist($dc=0,$dm=0), super=13, instCalls=34, =>=73 |
| js-rt | B (quantified) | ok | 735.18 | 100.50 | 310.29 cpu / 382.18 wall | 31029 | 8,524 user / 13,253 total | unavailable | hoist($dc=0,$dm=0), super=37, instCalls=6, =>=75 |
| js-rt | C (concrete) | ok | 758.35 | 134.98 | 259.86 cpu / 240.24 wall | 25986 | 9,201 user / 13,930 total | unavailable | hoist($dc=0,$dm=0), super=10, instCalls=28, =>=71 |
| js-rt | D (dynamic) | ok | 813.69 | 138.44 | 330.12 cpu / 360.48 wall | 33012 | 16,034 user / 20,763 total | unavailable | hoist($dc=0,$dm=0), super=52, instCalls=15, =>=151 |
| go | A (explicit) | ok | 1906.37 | 125.19 | 22.94 cpu / 67.19 wall | 2294 | 2,703,343 bin | unavailable | Inst=8, Super=3, Call=0, func=11 |
| go | B (quantified) | ok | 2152.66 | 174.35 | 150.93 cpu / 343.23 wall | 15093 | 2,705,439 bin | unavailable | Inst=32, Super=27, Call=0, func=3 |
| go | C (concrete) | ok | 2964.31 | 175.64 | 26.89 cpu / 58.48 wall | 2689 | 2,704,870 bin | unavailable | Inst=8, Super=0, Call=0, func=17 |
| go | D (dynamic) | ok | 3702.88 | 322.33 | 194.53 cpu / 383.29 wall | 19453 | 2,782,845 bin | unavailable | Inst=32, Super=27, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 1639.45 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 971.40 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 775.96 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 713.66 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 8 · `release` · 5000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 112 / 61 | 0 | 19 | 40 | 38 | 9 |
| B (quantified) | 2 | 80 | 93 | 6 / 37 | 0 | 19 | 40 | 38 | 12 |
| C (concrete) | 0 | 0 | 10 | 84 / 45 | 0 | 16 | 40 | 38 | 9 |
| D (dynamic) | 5 | 80 | 108 | 15 / 39 | 24 | 22 | 62 | 75 | 12 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 657.87 | 391.88 | 401.40 native / 497.58 interp cpu | 80281 | 198,718 (.fvm) | interp: dispatches=8770467, allocs=1601058, frames=745508; native regions=11 | — |
| vm | B (quantified) | ok | 303.01 | 125.07 | 364.27 native / 603.76 interp cpu | 72855 | 168,616 (.fvm) | interp: dispatches=10881621, allocs=2266391, frames=1105699; native regions=11 | — |
| vm | C (concrete) | ok | 220.77 | 128.94 | 368.34 native / 481.79 interp cpu | 73668 | 156,625 (.fvm) | interp: dispatches=8585153, allocs=1545992, frames=765494; native regions=11 | — |
| vm | D (dynamic) | ok | 369.67 | 140.46 | 431.76 native / 712.67 interp cpu | 86351 | 260,905 (.fvm) | interp: dispatches=12750189, allocs=2316898, frames=1326109; native regions=12 | — |
| js-rt | A (explicit) | ok | 539.40 | 84.70 | 189.33 cpu / 155.40 wall | 37866 | 11,802 user / 17,141 total | unavailable | hoist($dc=8,$dm=0), super=13, instCalls=24, =>=78 |
| js-rt | B (quantified) | ok | 610.23 | 108.36 | 308.22 cpu / 313.70 wall | 61644 | 11,808 user / 17,147 total | unavailable | hoist($dc=0,$dm=0), super=93, instCalls=18, =>=80 |
| js-rt | C (concrete) | ok | 634.95 | 80.69 | 154.71 cpu / 181.15 wall | 30941 | 11,667 user / 17,006 total | unavailable | hoist($dc=15,$dm=3), super=10, instCalls=50, =>=78 |
| js-rt | D (dynamic) | ok | 732.14 | 158.93 | 445.05 cpu / 337.86 wall | 89010 | 22,160 user / 27,499 total | unavailable | hoist($dc=0,$dm=0), super=108, instCalls=40, =>=166 |
| go | A (explicit) | ok | 1115.10 | 120.56 | 14.96 cpu / 15.21 wall | 2992 | 2,759,088 bin | unavailable | Inst=16, Super=3, Call=0, func=19 |
| go | B (quantified) | ok | 964.97 | 83.96 | 113.99 cpu / 102.74 wall | 22799 | 2,748,872 bin | unavailable | Inst=176, Super=166, Call=0, func=5 |
| go | C (concrete) | ok | 803.62 | 80.40 | 13.40 cpu / 16.72 wall | 2681 | 2,759,044 bin | unavailable | Inst=0, Super=0, Call=0, func=17 |
| go | D (dynamic) | ok | 1214.70 | 73.39 | 128.46 cpu / 110.75 wall | 25693 | 2,816,784 bin | unavailable | Inst=96, Super=83, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 513.32 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 554.59 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 525.82 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 573.10 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

### Depth 8 · `debug` · 5000 iterations

**Portable IR structural proxies (`program.ir.json`, user modules):**

| Variant | `Dict::Lambda` | `Dict::Apply` | `Dict::Super` | `Dict::Instance` (args / const) | `Dict::Field` | `Expr::Dicts` | `Expr::Method` | `Expr::Lambda` | Max dict depth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A (explicit) | 0 | 0 | 13 | 112 / 61 | 0 | 19 | 40 | 38 | 9 |
| B (quantified) | 2 | 80 | 93 | 6 / 37 | 0 | 19 | 40 | 38 | 12 |
| C (concrete) | 0 | 0 | 10 | 84 / 45 | 0 | 16 | 40 | 38 | 9 |
| D (dynamic) | 5 | 80 | 108 | 15 / 39 | 24 | 22 | 62 | 75 | 12 |

**Targets (direct timings, exact output bytes, direct counters, and labeled codegen proxies):**

| Target | Variant | Status | Build (ms) | Emit / guest (ms) | Runtime CPU or Wall (ms) | ns / iter | Output bytes | Direct runtime counters | Codegen structural proxies |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| vm | A (explicit) | ok | 227.07 | 108.02 | 355.80 native / 440.09 interp cpu | 71159 | 198,718 (.fvm) | interp: dispatches=8770467, allocs=1601058, frames=745508; native regions=11 | — |
| vm | B (quantified) | ok | 224.19 | 111.72 | 299.68 native / 586.49 interp cpu | 59937 | 168,616 (.fvm) | interp: dispatches=10881621, allocs=2266391, frames=1105699; native regions=11 | — |
| vm | C (concrete) | ok | 204.79 | 112.94 | 308.30 native / 468.42 interp cpu | 61661 | 156,625 (.fvm) | interp: dispatches=8585153, allocs=1545992, frames=765494; native regions=11 | — |
| vm | D (dynamic) | ok | 316.77 | 110.16 | 391.02 native / 669.13 interp cpu | 78204 | 260,903 (.fvm) | interp: dispatches=12750189, allocs=2316898, frames=1326109; native regions=12 | — |
| js-rt | A (explicit) | ok | 693.87 | 89.53 | 307.55 cpu / 196.88 wall | 61510 | 16,858 user / 21,587 total | unavailable | hoist($dc=0,$dm=0), super=13, instCalls=112, =>=73 |
| js-rt | B (quantified) | ok | 611.48 | 71.56 | 371.32 cpu / 222.78 wall | 74265 | 10,659 user / 15,388 total | unavailable | hoist($dc=0,$dm=0), super=93, instCalls=6, =>=75 |
| js-rt | C (concrete) | ok | 652.29 | 91.62 | 326.51 cpu / 210.12 wall | 65302 | 14,536 user / 19,265 total | unavailable | hoist($dc=0,$dm=0), super=10, instCalls=84, =>=71 |
| js-rt | D (dynamic) | ok | 625.73 | 96.39 | 380.23 cpu / 231.28 wall | 76046 | 19,867 user / 24,596 total | unavailable | hoist($dc=0,$dm=0), super=108, instCalls=15, =>=151 |
| go | A (explicit) | ok | 920.80 | 63.36 | 18.48 cpu / 20.22 wall | 3696 | 2,715,467 bin | unavailable | Inst=16, Super=3, Call=0, func=19 |
| go | B (quantified) | ok | 881.94 | 67.75 | 138.83 cpu / 118.64 wall | 27765 | 2,742,775 bin | unavailable | Inst=96, Super=83, Call=0, func=3 |
| go | C (concrete) | ok | 781.40 | 68.03 | 16.97 cpu / 17.05 wall | 3393 | 2,721,869 bin | unavailable | Inst=16, Super=0, Call=0, func=33 |
| go | D (dynamic) | ok | 1116.81 | 72.13 | 135.43 cpu / 128.77 wall | 27086 | 2,828,141 bin | unavailable | Inst=96, Super=83, Call=0, func=6 |
| wasm | A (explicit) | **unsupported** (FLICK-P012) | 617.65 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | B (quantified) | **unsupported** (FLICK-P012) | 626.15 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | C (concrete) | **unsupported** (FLICK-P012) | 543.59 | — | — | — | — | unavailable (unsupported Wasm seed expression: runtime dictionary backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |
| wasm | D (dynamic) | **unsupported** (FLICK-P012) | 595.32 | — | — | — | — | unavailable (Wasm seed cannot lower runtime class dictionaries backend flick/wasm@0.3.0#89d675c1869bdf74392e54081ae473bbf3f29ee5a4c6823645a7595ea8790613) | — |

## Linkage to follow-up optimizations (#1977, #1978, #1979)

- **#1977 (normalize & specialize `Dict::Lambda`/`Dict::Apply`)**: Tracked by Variant B vs Variant A/C on IR `dict_apply` / `dict_lambda`, JS `super_projections` / `hoisted_dict_consts`, Go `flickrt_inst_calls` / `flickrt_super_calls`, VM `allocations` / `instructions_dispatched`, and Wasm `FLICK-P012` support (currently blocked when `CanonicalDict::from_static` returns `None` for `Dict::Lambda`/`Dict::Apply`).
- **#1978 (share & hoist repeated dictionary evidence)**: Tracked by repeated-use `ir_proxies`, JS `$dc_*`/`$dm_*` hoisting proxies, Go `flickrt.Inst`/`flickrt.Super` counts, VM allocations per iteration, and output byte growth with depth.
- **#1979 (canonical scoped solver cache for quantified givens)**: Tracked directly by `solver.cache_bypassed_quant`, `solver.steps`, `solver.closure_calls`, and `frontend entail` ms across depth scaling and repeated-use sweeps.
- **Variant D invariant**: Must retain dynamic dictionary dispatch (verified by the `TallyT` `+1` bias oracle) even after #1977/#1978/#1979 land.
