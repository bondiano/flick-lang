# Quantified constraint benchmark suite (#1982)

Reproducible fixture generator, structural inspector, and multi-backend benchmark runner measuring quantified superclass compilation cost, solver work, evidence construction, dispatch overhead, and output size across VM, JS, Go, and Wasm (`wasm/node`).

## Variants and workload

Every runtime fixture executes the same deterministic subtotal transformation (`2500 + 200 = 2700`) and a wrapping-safe 32-bit integer hot loop (`acc = (acc * 31 + (base + i % 17) + (fee + i % 5)) % 1000003`) over alternating `ReaderT Int` and `ExceptT String` layers on `Identity`. Arguments are read at runtime (`Platform.args ()` on VM/JS/Go; exported function parameters on `wasm/node`) so compile-time evaluation cannot constant-fold the benchmark loop away.

| Variant | Label | Evidence model | Purpose |
| --- | --- | --- | --- |
| `A` | `explicit` | `ExplicitTrans` + explicit intermediate `Monad` constraints for every layer | Separates generic dictionary-passing overhead from quantified superclass synthesis |
| `B` | `quantified` | `QuantTrans` with `forall m. Monad m => Monad (t m)` quantified superclass | Measures quantified dictionary construction (`Dict::Lambda`/`Dict::Apply`) and transitive `Applicative`/`Functor` superclasses |
| `C` | `concrete` | Monomorphic concrete stack type with statically known instances | Isolates intrinsic transformer wrapper cost (`ReaderT`/`ExceptT`/`Identity`) |
| `D` | `dynamic` | Existential GADT `DynStack` alternating `ReaderT`/`ExceptT` and `TagReaderT`/`TagExceptT`, plus a pre-loop `TallyT` witness returning `2701` | Verifies dynamic dictionary dispatch survives specialization and measures dynamic evidence floor |

All four variants assert the independent subtotal (`2700`), transitive `Functor` mapped subtotal (`2700`), repeated-helper sum (`2700 * repeats`), and hot-loop aggregate checksum before any timed sample is accepted. Variant `D` additionally asserts `run_dyn_bias 2500 200 == 2701` (`TallyT.quant_lift` records count `1`) so illegal static substitution fails immediately.

## Integration with existing tooling

- **Runtime CPU/wall timing**: reuses [`tools/bench/rusage`](../../bench/rusage/) via `buildRusage` and `measureGroup` from [`tools/bench/index.mjs`](../../bench/index.mjs), running variants `A`, `B`, `C`, `D` in rotated alternated order after 1 warm-up per variant (`GOGC=400` for Go).
- **Compile-time phases & solver counters**: uses `flick --timings --diagnostics json`, capturing `frontend parse`, `frontend check`, `frontend entail`, backend generation/lowering phases, module-cache decisions, and exact solver counters (`solver.steps`, `solver.entail_calls`, `solver.closure_calls`, `solver.quant_closures`, `solver.cache_hits`, `solver.cache_misses`, `solver.cache_bypassed_quant`, `solver.cache_inserts`, `solver.quant_applications`, `solver.instance_resolutions`, `solver.max_depth`).
- **VM counters**: uses `flick-vm run --stats-json -` via `collectVmStats` from [`vm/bench/perf/vm-benches.mjs`](../../../vm/bench/perf/vm-benches.mjs), asserting zero heap leaks (`allocations === frees`).
- **Wasm (`wasm/node`) execution**: instantiates `dist/program.wasm` in Node.js (matching [`tools/wasm-perceus/measure.mjs`](../../wasm-perceus/measure.mjs)), checking exact oracles, linear memory growth, and exported Perceus `flick_heap_*` counters when present. Variants rejected by `flick/wasm` (`FLICK-P012`) are recorded explicitly as `unsupported` with their diagnostic codes and messages.
- **Peak RSS**: captured per compiler process via Python `resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss` (Linux KiB / macOS bytes -> MiB), matching [`tools/perf/type-reduction/bench.mjs`](../type-reduction/bench.mjs).

## Metric classification

Reports and JSON outputs label every metric by provenance:

- `direct_timing`: OS `rusage` user+sys CPU time or monotonic wall-clock time.
- `direct_counter`: exact deterministic counter from compiler `--timings`, `flick-vm --stats-json`, or Wasm `flick_heap_*` exports.
- `direct_size`: exact artifact byte count on disk (`.fvm`, user/total `.js`, Go executable, `.wasm`).
- `structural_proxy`: static AST/IR/emitted-code counts from `program.ir.json`, emitted JS, `flick inspect --target go --emit output`, or Wasm binary sections. Proxies track dictionary/closure/indirect-call structure statically and are never reported as runtime call counts.
- `unavailable`: runtime instrumentation not exposed by the target binary (JS heap/dictionary call counts, Go `MemStats` allocations).
- `unsupported`: backend preflight/lowering refusal (`FLICK-P012`), never counted as passing.

## Reproduce

Build release binaries and JS runtime packages once from the repository root:

```sh
pnpm install --frozen-lockfile
pnpm -C runtime build
pnpm -C packages/effect-ts build
cargo build --release -p flick
cargo build --release -p flick-vm --bin flick-vm
```

Run the unit and end-to-end smoke tests (fast; opt-in deep runs stay out of default CI):

```sh
node --test tools/perf/quantified.test.mjs
```

Run the full baseline suite (depths `1, 2, 4, 8, 16, 32` for compile/solver/IR scaling; depths `1, 2, 4, 8` across `release` and `debug` on VM, JS `rt`, Go, and Wasm `wasm/node`):

```sh
just bench-quantified
# or directly:
node tools/perf/quantified/run.mjs target/release/flick \
  --config baseline \
  --out tools/perf/quantified/results/baseline.json \
  --summary-out tools/perf/quantified/results/README.md
```

Materialize any single generated project for manual inspection:

```sh
node tools/perf/quantified/generate.mjs --out /tmp/quant-b-d8 --variant B --depth 8
node tools/perf/quantified/generate.mjs --out /tmp/quant-overlap --solver-case overlap_quant --depth 4
```

Compare two optimization configurations (e.g. baseline vs #1977 normalization, #1978 sharing/hoisting, or #1979 solver cache):

```sh
node tools/perf/quantified/run.mjs target/release/flick --config normalization --out target/quantified-norm.json
node tools/perf/quantified/report.mjs --compare tools/perf/quantified/results/baseline.json target/quantified-norm.json
```

## Baseline results and follow-up links

- Baseline samples and interpretation: [results/README.md](results/README.md) · [results/baseline.json](results/baseline.json)
- Follow-up optimization targets: #1977 (normalize/specialize `Dict::Lambda`/`Dict::Apply`), #1978 (share/hoist repeated dictionary evidence), #1979 (canonical scoped solver cache), #1981 (deep higher-order transformer composition).
