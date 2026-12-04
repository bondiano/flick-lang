# Typed validation plugin baseline, 4 December 2026

The Flick component used 63% fewer bytes than the Rust component and compiled in Wasmtime in 104 ms versus 230 ms. Rust handled a valid expansion in 2.83 µs versus 4.00 µs for Flick. In the consumer project, a build with primed caches took about 360 ms with either plugin. The timings are medians for this validation rule on one machine.

Both implementations expose the same WIT world and run on the native compiler's Wasmtime host. Before timing, the runner checked `Ok 42`, `Err NotPositive`, local name resolution, diagnostics and UTF-8 ranges, completion and hover against the same expectations. A separate control verifies that both guests call the host parser to parse the operand. [Flick and Rust example](../../../../examples/typed-dsl/README.md)

## Component and authoring size

| Release artifact | Rust | Flick | Flick / Rust |
| --- | ---: | ---: | ---: |
| Component bytes | 288,175 | 107,266 | 0.37× |
| Gzip level 9 bytes | 97,042 | 24,433 | 0.25× |

The handwritten implementation has 75 lines in Flick and 86 in Rust, counting nonblank, non-comment lines and excluding the Rust unit-test module. Flick also has an 84-line generated WIT entry module by the same count. Rust generates its entry points through the SDK export macro.

## Compilation, loading and builds

Each timing cell gives the median and p95. The ratio divides the Flick median by the Rust median. Each pair runs both guests once. The starting guest alternates between pairs.

| Operation | Pairs | Rust median / p95 | Flick median / p95 | Flick / Rust |
| --- | ---: | ---: | ---: | ---: |
| Compile component in a fresh engine | 20 | 229.50 / 234.26 ms | 103.94 / 104.86 ms | 0.45× |
| Instantiate the compiled component for expansion | 1,000 | 34.13 / 36.42 µs | 28.17 / 30.54 µs | 0.83× |
| Consumer `flick check`, cold caches | 20 | 5,277.57 / 5,296.23 ms | 5,148.95 / 5,174.59 ms | 0.98× |
| Consumer `flick check`, primed caches | 20 | 27.14 / 29.26 ms | 25.88 / 27.15 ms | 0.95× |
| Consumer `flick build`, cold caches | 20 | 7,812.78 / 7,839.44 ms | 7,700.25 / 7,752.92 ms | 0.99× |
| Consumer `flick build`, primed caches | 20 | 361.12 / 384.35 ms | 360.34 / 384.91 ms | 1.00× |
| Rebuild plugin after editing a source comment | 10 | 1,466.29 / 1,496.88 ms | 668.72 / 689.07 ms | 0.46× |
| Build plugin again with no edit | 10 | 94.15 / 94.63 ms | 16.44 / 16.90 ms | 0.17× |

Cold component compilation starts with a fresh engine and caching disabled. The instantiation timer starts after creating the store and installing its resource budget. A cold CLI trial starts a fresh process in an isolated project with its own store and Wasmtime cache. A primed CLI trial repeats the same command in another process. The operating system's file cache is shared. Authoring begins with built dependencies. The edit triggers a verified re-emission or recompilation and the immediate repeat verifies a cache hit. With ten authoring pairs the nearest-rank p95 is the slowest recorded sample.

## Compiler hooks

Each hook had 100 warmup pairs followed by 1,000 recorded pairs. Each measured call uses a fresh instance of the already compiled component. Wall time includes the typed WIT invocation and any parser callbacks. Wasmtime fuel measures guest execution. All 1,000 calls for a given guest and hook consumed the same fuel. The production compiler caches metadata after reading it.

| Hook | Rust median / p95, µs | Flick median / p95, µs | Flick / Rust median | Rust fuel | Flick fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| Read metadata | 1.88 / 2.25 | 0.71 / 0.75 | 0.38× | 3,626 | 2,540 |
| Collect state | 1.75 / 2.17 | 1.04 / 1.08 | 0.59× | 4,052 | 4,606 |
| Expand a valid rule | 2.83 / 3.25 | 4.00 / 4.08 | 1.41× | 7,266 | 18,966 |
| Reject an unknown rule | 2.04 / 2.54 | 2.46 / 2.58 | 1.20× | 4,766 | 13,461 |
| Offer the keyword | 1.96 / 2.46 | 1.71 / 1.75 | 0.87× | 4,378 | 7,052 |
| Complete after a dot | 1.75 / 2.13 | 1.33 / 1.38 | 0.76× | 2,898 | 4,921 |
| Hover over the keyword | 1.83 / 2.29 | 2.46 / 2.54 | 1.34× | 3,643 | 11,295 |
| Hover outside the keyword | 1.75 / 2.25 | 2.08 / 2.17 | 1.19× | 3,051 | 9,045 |

## Reproduction and data

The run used an Apple M4 Max with 16 logical CPUs and 64 GiB of RAM, Darwin 25.6.0 arm64, Flick 0.2.0, embedded Wasmtime 48.0.8, rustc and Cargo 1.100.1, and Node 24.18.0. The source checkout was clean. The release host was copied before the run so all CLI trials used the same executable. [Measured source revision](https://github.com/bondiano/flick-lang/commit/463b876c06378010efe4e2d1b3d161074e6027d4) · [Plugin authoring support](https://github.com/bondiano/flick-lang/pull/1674)

Build the two release components, runtime packages and native host using the benchmark instructions. From the repository root, reproduce the full run with an empty output directory. [Setup and measurement protocol](../../README.md)

```sh
cp target/release/flick target/typed-dsl-baseline-flick
FLICK_BIN="$PWD/target/typed-dsl-baseline-flick" node tools/plugin-bench/run.mjs --out target/plugin-bench/reproduction
```

The archive holds 32,240 observations across 23 scenarios. The summary records all 31 time and fuel statistics, source and binary digests, toolchains and the archive SHA-256. [Summary JSON](summary.json) · [Raw JSON Lines, gzip](samples.jsonl.gz)
