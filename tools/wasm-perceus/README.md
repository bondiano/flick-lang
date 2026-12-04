# Direct Wasm ownership benchmark

The Node workload builds immutable four-field records in one guest tail loop.
A snapshot shares the accumulator halfway through the loop. The checksum reads
both versions after 200,000 updates. The script warms the compiled module on a
separate instance, times one guest call, and records the linear memory size of
the measured instance before and after the call. A Wasm memory grows in whole
pages, so its final size also records the high-water mark. On a counted build,
the script checks the number and payload bytes of live objects after the call.
It reports allocator block reuse separately from in-place updates of unique values.

The Wasmtime workload calls a real WIT component. It sends a 4,096-code-unit
UTF-16 string and receives the same string with a suffix. After 15 warmup
calls, it times 500 calls, checking the complete result each time. It then
times a single export that imports 500 strings of 3,072 UTF-16 code units each.
The guest sums their lengths and the host checks the total. Host conversion, post-return and
result checks are in the timings. Compilation and instantiation are outside.
The store records linear memory growth for both phases.

## Reproduce

From the checkout to measure, build the release host with its distributed
backend. Use the Node version from `.tool-versions`. To measure an older
checkout, set `FLICK_BACKENDS_PATH` and `FLICK_STD_PATH` to that checkout's
`backends` and `packages/std` directories, use its `flick` binary, and compile
these same two fixture projects in a fresh directory.

```sh
cargo build --locked --release -p flick
target/release/flick build --offline --profile release --project tools/wasm-perceus
target/release/flick build --offline --profile release --project tools/wasm-perceus/wit
cargo build --locked --profile e2e -p flick-wasm-profile --example perceus_boundary
for sample in 1 2 3 4 5 6 7 8 9; do
  node tools/wasm-perceus/measure.mjs tools/wasm-perceus/dist/program.wasm
  target/e2e/examples/perceus_boundary tools/wasm-perceus/wit/dist/component.wasm
done
```

Each process prints one JSON record. Compare medians on the same host, retain
the fixture checksums, and report emitted artifact sizes alongside timings.

## Measurements

On an Apple M4 Max (arm64, macOS 26.6.2), nine pairs of fresh processes ran
the baseline and counted workloads in alternating order. Times below are
medians. Node was 24.18.0 (V8 13.6.233.17-node.50), embedded Wasmtime was
48.0.8, and Rust was 1.100.1. The baseline uses commit `feaee23e3`. Both
versions used the same release CLI, fixture sources and benchmark runners.

| Workload or artifact | Baseline | Counted Wasm |
| --- | ---: | ---: |
| 200,000 guest record updates | 1.385 ms | 0.819 ms |
| Guest record loop peak linear memory | 74 pages | 2 pages |
| 500 WIT exports with string results | 11.458 ms | 11.610 ms |
| WIT export peak linear memory | 1 page | 3 pages |
| 500 WIT imports within one guest call | 5.368 ms | 4.558 ms |
| WIT import peak linear memory | 188 pages | 4 pages |
| Emitted core module | 1,389 bytes | 3,492 bytes |
| Emitted WIT component | 3,109 bytes | 4,876 bytes |

Each WebAssembly page is 65,536 bytes. Both core modules returned 600,044,
including the retained midpoint. The counted run allocated three managed
objects, reused one allocator block and updated unique records in place
199,998 times. It reached 32 live payload bytes and returned to zero live
objects. The two WIT measurements use the same instance and report cumulative
peak memory. Export and import timings include Wasmtime's conversions.

| Emitted artifact | Baseline SHA-256 | Counted SHA-256 |
| --- | --- | --- |
| Core | `9ae7c73782d369f8348a25394e0a461ea415a4c4294b007dc5134d00ad84f4aa` | `765d00001b2bd26850d456a2e0f2cefb9bad30e7a40e1c0bbc7a18dfca394148` |
| Component | `b17b0a096fb03c8d3f03797432a908de428d2e0cff93347afad75c578e6b36d3` | `e9877f2eca56b41602188cb993b2b5ec7edf47f1cfab0900761fd3af3fb47345` |
