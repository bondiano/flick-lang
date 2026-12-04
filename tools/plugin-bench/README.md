# Typed DSL plugin benchmark

The runner compares the Rust and Flick implementations of the `validate` block in [the typed DSL example](../../examples/typed-dsl/README.md). Both components implement the same plugin world and run on the production compiler host. The benchmark measures latency, guest fuel, release build times and component size.

The [4 December 2026 baseline](results/typed-dsl-2026-12-04/README.md) includes median and p95 timings, guest fuel, release component sizes and the raw observations.

## Run

Use the repository's pinned Rust and Node toolchains. Install the example dependencies, build the release host with plugin support, and build both guests. From the repository root:

```sh
pnpm install --frozen-lockfile
pnpm -C runtime build
pnpm -C packages/effect-ts build
cargo build --locked --release -p flick --features wasm-plugins
cargo build --locked --release -p flick-example-typed-dsl --features guest --target wasm32-wasip2
export FLICK_STD_PATH="$PWD/packages/std"
target/release/flick --offline --project examples/typed-dsl/plugin/flick build --profile release

node --test tools/plugin-bench/summary.test.mjs
node tools/plugin-bench/run.mjs --quick
node tools/plugin-bench/run.mjs --out target/plugin-bench/full
```

Choose an empty results directory. After building the release inputs, `just plugin-bench` runs the full protocol in a timestamped directory under `target/plugin-bench/`. Run a published baseline on an otherwise idle machine from the measured commit. The runner verifies the example's output, diagnostics and editor behavior before timing, then checks that the compiler, official backend components and both guest binaries retain their initial SHA-256 through the run. Its scratch workspace is removed at exit.

| Pairs or invocations per guest | Full | Quick | Option |
| --- | ---: | ---: | --- |
| Cold component compilation | 20 | 2 | `--cold` |
| Discarded warmup pairs per hook | 100 | 2 | `--warmup` |
| Recorded pairs per hook | 1,000 | 5 | `--samples` |
| CLI pairs per command | 20 | 2 | `--cli` |
| Authoring pairs | 10 | 2 | `--author` |

`FLICK_BIN`, `FLICK_PLUGIN_BENCH_RUST_COMPONENT` and `FLICK_PLUGIN_BENCH_FLICK_COMPONENT` override the release inputs passed to parity, CLI and hook measurements. Defaults use `target/release/flick`, `target/wasm32-wasip2/release/flick_example_typed_dsl.wasm` and `examples/typed-dsl/plugin/flick/dist/component.wasm`. The author measurements always build this repository's example sources. Each count option also accepts a corresponding `FLICK_PLUGIN_BENCH_<UPPERCASE_OPTION>` environment variable. Explicit options take precedence.

## What each sample measures

- **Component compilation.** Wasmtime compiles in-memory component bytes in a fresh production-configured engine with disk caching disabled. Engine creation and file reads occur before the timer.
- **Instantiation and hooks.** Each guest uses its precompiled production component and linker. A fresh store, parser fixture and resource budget are ready before the instantiation timer starts. A separate timer covers the typed WIT call, lifting its result and any parser callbacks it invokes. The host checks expected results after stopping the timer, including the declined expansion diagnostic and editor hit/miss behavior. `fuel` is the Wasmtime fuel delta for the guest call. The same setup runs for discarded warmups. Every recorded call starts from a fresh instance.
- **End-to-end check and build.** Every cold pair uses two identical scratch consumer projects with separate project, package, compiler and Wasmtime caches. The prebuilt component is already installed in each library. A new process runs `flick --offline check` or `flick --offline build`. The primed sample immediately repeats the same command in another process. Process launch, filesystem reads, output capture and normal production cache lookups are timed. Fixture creation, staging the binary, subsequent expansion verification and cleanup are outside the timer. Build samples also check for the emitted JS entry point. The OS page cache is shared throughout.
- **Author rebuild and no-op.** Both author projects are copied into a scratch workspace. One untimed release build primes each toolchain and its dependencies. Each pair appends the same new numbered comment to each implementation's source file, leaving behavior unchanged. The timer covers an offline release build and then an immediate no-op build. Rust uses the workspace release profile, a private Cargo target directory, the pinned Cargo and rustc executables, disabled wrappers and disabled incremental compilation. Cargo's JSON output must report a rebuilt guest and fresh dependencies for the edit, and a fresh guest on the no-op. Flick runs with `--timings`. Its report must show backend emission for the edit and artifact restoration on the no-op. Dependency bootstrap, source edits and output validation are outside the timers. Filesystem caches stay primed.
- **Static size.** Size is the length of the actual release component and its gzip level 9 representation in bytes. Both guests use the same compression implementation and settings. The SHA-256 identifies the original component.

Within each scenario, pairs alternate Rust/Flick then Flick/Rust. CLI measures cold then primed for a given guest. Authoring measures edit then no-op. The hook test runs on one process for both guests. The harness imposes no performance thresholds.

## Output

`samples.jsonl.gz` contains one JSON object per observation. Rows carry `guest`, `phase`, `hook`, zero-based paired `iteration` and wall time `ns`. Hook call rows also carry `fuel`. The gzip header has zero modification time and a neutral OS marker. `summary.json` records sample counts, median and nearest-rank p95 per guest and metric. Ratios divide Flick's statistic by Rust's statistic. A ratio above one means more time, fuel or bytes. The arithmetic mean of the middle two observations is used for an even-count median. Missing or duplicate pairs fail validation.

The summary also records the compressed raw sample digest, source revision and content digests, compiler and component SHA-256, toolchain versions, OS, CPU and physical memory. Performance reflects the recorded machine and configuration. Smoke runs check the workflow and have too few observations for a tail-latency comparison.
