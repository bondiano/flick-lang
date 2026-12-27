# Browser LLVM and LLD Distribution (WebAssembly-only)

Flick's playground can lower LLVM IR to standalone `wasm32-unknown-unknown`
modules inside a browser Web Worker without invoking Clang or shipping
non-WebAssembly compiler backends. This document specifies the reproducible
build, artifact manifest, size ablations, latency and memory measurements, and
sandboxed WASI Preview 1 worker adapter introduced in `#2536`.

## Architecture

- **Single-entry WASI Preview 1 compiler+linker (`llvm-wasm-driver.wasm`)**:
  Cross-compiled from upstream LLVM 21.1.8 and LLD 21.1.8 with
  `LLVM_TARGETS_TO_BUILD=WebAssembly`, `-fno-exceptions -fno-rtti`,
  `LLVM_ENABLE_THREADS=OFF`, and all unrelated targets, Clang, host C++
  headers, ELF/COFF/Mach-O/MinGW LLD drivers, and WASI sysroots excluded.
  Source: [llvm_wasm_driver.cpp](../../tools/browser-llvm/driver/llvm_wasm_driver.cpp).
- **Precompiled freestanding `wasm32-unknown-unknown` C99 runtime archives**:
  `libflick_rt_managed.a`, `libflick_rt_cps.a`, and `libflick_rt_cabi.a` are
  built offline once with host `clang --target=wasm32-unknown-unknown
  -ffreestanding -Oz` and deterministic `llvm-ar rcsD` so browser builds never
  require Clang. Source: [build-rt-archives.mjs](../../tools/browser-llvm/build-rt-archives.mjs).
- **Zero-ambient-capability WASI Preview 1 worker adapter**:
  [wasm-export.worker.ts](../src/playground/wasm-export.worker.ts) compiles
  and links inside a confined in-memory filesystem
  ([wasm-export-vfs.ts](../src/playground/wasm-export-vfs.ts)) and WASI
  Preview 1 host ([wasm-export-wasi.ts](../src/playground/wasm-export-wasi.ts))
  with zero ambient filesystem, network, or environment access. Each job runs
  in a fresh `WebAssembly.Instance` created from a cached `WebAssembly.Module`,
  so a malformed IR error or trap can never poison subsequent builds.
- **Lazy opt-in loading and explicit unconfigured refusal**:
  [wasm-export.ts](../src/playground/wasm-export.ts) fetches zero bytes until
  an explicit `Build Wasm` action. Hosts without a configured
  `BrowserLlvmManifest` return an explicit configuration error rather than
  loading unpinned assets or bloating the default playground bundle.

## Reproducible Build and Offline Path

The distribution is pinned to `flake.lock` (`nixpkgs` rev
`0bb2eedc20e4739f29e8045034f2828ad7054f8f`, `llvmPackages_21` 21.1.8,
`pkgsCross.wasi32` Clang 21.1.8 + `wasilibc` 32 + `libcxx` 21.1.8 +
`compiler-rt` 21.1.8, `binaryen` 133, `cmake` 4.4.4, `ninja` 1.13.2; `emscripten`
6.0.9 is also exposed in the dev shell).

### Pure Nix build (recommended)

```bash
# Build the WebAssembly-only LLVM/LLD binaries, runtime archives, and manifest.json
nix build .#browser-llvm

# Or enter the pinned cross-compilation shell (WASI-SDK toolchain + Emscripten + Binaryen)
nix develop .#browser-llvm
```

The Nix derivation ([browser-llvm.nix](../../nix/browser-llvm.nix)) is registered
as an opt-in output (`packages.<system>.browser-llvm` and
`devShells.<system>.browser-llvm`) in [flake.nix](../../flake.nix) for
`x86_64-linux`, `aarch64-linux`, and `aarch64-darwin`.

### Offline / local script build

To rebuild offline from unpacked LLVM 21.1.8 and LLD 21.1.8 source trees (without
re-invoking Nix):

```bash
# Inside `nix develop .#browser-llvm` (or with WASI_CC/WASI_CXX/LLVM_TABLEGEN set):
node tools/browser-llvm/build.mjs \
  --llvm-src /path/to/llvm-21.1.8-src \
  --lld-src  /path/to/lld-21.1.8-src \
  --out-dir  target/browser-llvm/dist

# Build only the deterministic freestanding wasm32 C99 runtime static archives:
node tools/browser-llvm/build-rt-archives.mjs --out-dir target/browser-llvm/dist/runtime

# Run the full size ablation matrix (-O2, -Oz, stripping, Binaryen, ThinLTO):
UV_THREADPOOL_SIZE=16 node tools/browser-llvm/ablations.mjs \
  --llvm-src /path/to/llvm-21.1.8-src \
  --lld-src  /path/to/lld-21.1.8-src

# Run the WASI verification & browser-worker benchmark harness:
node --experimental-strip-types tools/browser-llvm/bench.mjs --iterations 20
```

Pinned upstream release tarballs used for the local measurement run:

| Archive | SHA-256 |
| - | - |
| `llvm-21.1.8.src.tar.xz` | `d9022ddadb40a15015f6b27e6549a7144704ded8828ba036ffe4b8165707de21` |
| `cmake-21.1.8.src.tar.xz` | `85735f20fd8c81ecb0a09abb0c267018475420e93b65050cc5b7634eab744de9` |
| `third-party-21.1.8.src.tar.xz` | `7fe99424384aea529ffaeec9cc9dfb8b451fd1852c03fc109e426fe208a1f1a7` |
| `lld-src-21.1.8` (`nixpkgs` `llvmPackages_21.lld.src`) | Pinned via `flake.lock` rev `0bb2eedc20e4739f29e8045034f2828ad7054f8f` |

### Key WASI Build Details

- **Zero-patch WASI compatibility headers** (`tools/browser-llvm/wasi-compat/`):
  `pkgsCross.wasi32` builds `libcxx` with `_LIBCPP_HAS_THREADS=0`. Thin header
  shims supply single-threaded `<mutex>`, `<condition_variable>`, `<future>`,
  `<shared_mutex>`, `<thread>`, anonymous/read-only `mmap` (`<sys/mman.h>`
  rejecting `MAP_SHARED` so LLVM's `FileOutputBuffer` cleanly falls back to
  `InMemoryBuffer`), and POSIX stubs (`<dlfcn.h>`, `<pwd.h>`, `<signal.h>`,
  `<sys/statvfs.h>`, `<sys/resource.h>`, `<fcntl.h>`, `<unistd.h>`) without
  patching LLVM or LLD sources.
- **Stack-first 8 MiB C stack (`-Wl,--stack-first -Wl,-z,stack-size=8388608`)**:
  `wasm-ld` defaults to a 64 KiB C stack placed above static data/BSS. Deep
  recursion in LLVM `-O2` passes and SelectionDAG overflows 64 KiB and corrupts
  static `llvm::cl::Option` globals before `lld::wasm::link` runs. Placing an
  8 MiB stack at address 0 prevents silent BSS corruption and guarantees an
  immediate trap on overflow.
- **Generated binaries are not committed to git**:
  Multi-MB `.wasm` tool binaries remain in `target/browser-llvm/dist/` or the
  Nix store and are verified at runtime via SHA-256 digests in `manifest.json`.

## Artifact Inventory, Hashes, and Licenses

Measured from the winning `-Oz` + `-ffunction-sections -fdata-sections` +
`--gc-sections --strip-all` + Binaryen `wasm-opt -Oz` build (LLVM/LLD 21.1.8,
Binaryen 133):

| Artifact (`manifest.json` path) | Tool ID | Raw (bytes) | Gzip-6 (bytes) | Gzip-9 (bytes) | Brotli-11 (bytes) | SPDX License | SHA-256 |
| - | - | -: | -: | -: | -: | - | - |
| `bin/llvm-wasm-driver.wasm` | `llvm-wasm-driver` | 16,372,611 | 6,436,396 | **6,415,332** | **4,911,684** | `Apache-2.0 WITH LLVM-exception AND MIT` | `1aa4d0a1a0941809dba359c16f0e0236267b9b42f02693b85715dc165ca32e57` |
| `bin/llc.wasm` | `llvm-llc` | 15,746,497 | 6,218,027 | 6,195,242 | 4,727,342 | `Apache-2.0 WITH LLVM-exception AND MIT` | `efd7894cb8f5d1eea7511f5c61ed28faafc8eb55af23261af26892b506d17865` |
| `bin/wasm-ld.wasm` | `wasm-ld` | 16,389,193 | 6,449,264 | 6,425,600 | 4,903,856 | `Apache-2.0 WITH LLVM-exception AND MIT` | `e928b7641f3493cd4624db56405867cb05aeffa76e0d550d237fa23ab4c40455` |
| `bin/opt.wasm` | `llvm-opt` | 15,673,192 | 6,179,281 | 6,155,846 | 4,681,052 | `Apache-2.0 WITH LLVM-exception AND MIT` | `15b4b19374526044c2284ba61e48dc182767c9dadb6a78c891241024568d07ee` |
| `runtime/libflick_rt_managed.a` | `rt-managed` | 33,132 | 6,806 | 6,793 | 5,883 | `MIT` | `a720978926c0b40deb645260f642fc7c90d355e84ebd8089bac3b6a824294bb0` |
| `runtime/libflick_rt_cps.a` | `rt-cps` | 6,400 | 2,866 | 2,859 | 2,536 | `MIT` | `ebf15525ee029d9f72ba17fce9f30130b4d133954ac14b10ceb6e0a4a620e9ac` |
| `runtime/libflick_rt_cabi.a` | `rt-cabi` | 7,840 | 3,125 | 3,120 | 2,809 | `MIT` | `5485bdcc6c5c311db15b42f497c4a59d0a135bd4c9095d0db439a6ef0d8d65eb` |

All three freestanding runtime archives combined total **47,372 bytes raw**
(**12,772 bytes gzip-9**, **11,228 bytes Brotli-11**), expose 132 defined
symbols (`83 + 22 + 27`), import **0** WASI/libc symbols, and are verified
bit-for-bit reproducible across independent build directories.

## Size Ablation Matrix

### Build-flag ablations (`llvm-wasm-driver.wasm`)

| Ablation variant | Raw | Gzip-6 | Gzip-9 | Brotli-11 | Delta vs `-O2` unstripped (gzip-9) |
| - | -: | -: | -: | -: | -: |
| `-O2` unstripped (no sections, no gc/strip) | 47,264,351 B (45.07 MiB) | 11,926,027 B | 11,840,716 B (11.84 MB) | 7,873,935 B (7.87 MB) | baseline |
| `-Oz` unstripped (`-ffunction-sections -fdata-sections`) | 58,159,412 B (55.47 MiB) | 10,330,814 B | 10,202,694 B (10.20 MB) | 6,991,926 B (6.99 MB) | -13.8% |
| `-Oz` + `--gc-sections --strip-all` | 23,357,018 B (22.27 MiB) | 7,637,568 B | 7,582,806 B (7.58 MB) | 5,264,894 B (5.26 MB) | -36.0% |
| `-Oz` + ThinLTO + `--gc-sections --strip-all` | 21,336,323 B (20.35 MiB) | 7,413,756 B | 7,376,275 B (7.38 MB) | 5,319,548 B (5.32 MB) | -37.7% |
| `-Oz` + ThinLTO + `--gc-sections --strip-all` + `wasm-opt -Oz` | 16,802,482 B (16.02 MiB) | 6,621,946 B | 6,594,328 B (6.59 MB) | 5,027,986 B (5.03 MB) | -44.3% |
| **`-Oz` + `--gc-sections --strip-all` + `wasm-opt -Oz` (shipped)** | **16,372,611 B (15.61 MiB)** | **6,436,396 B** | **6,415,332 B (6.42 MB)** | **4,911,684 B (4.91 MB)** | **-45.8%** |

### Single-module vs modular packaging (`-Oz` + `--gc-sections --strip-all` + `wasm-opt -Oz`)

| Distribution topology | Raw | Gzip-9 | Brotli-11 | Relative to single driver (gzip-9) |
| - | -: | -: | -: | -: |
| **Single `llvm-wasm-driver.wasm` (full: verify + `-O2`/`-Oz` + codegen + link)** | **16.37 MB** | **6.42 MB** | **4.91 MB** | **1.00×** |
| Single `llvm-wasm-driver.wasm` + all 3 freestanding runtime `.a` archives | 16.42 MB | **6.43 MB** | **4.92 MB** | 1.00× |
| Single `llvm-wasm-driver-slim.wasm` (`FLICK_DRIVER_SLIM`, no explicit NewPM) | 16.37 MB | 6.41 MB | 4.91 MB | 1.00× (-4.3 KB) |
| Modular `llc.wasm` + `wasm-ld.wasm` (2 modules, no standalone `opt`) | 32.14 MB | 12.62 MB | 9.63 MB | **1.97×** |
| Modular `opt.wasm` + `llc.wasm` + `wasm-ld.wasm` (3 modules) | 47.81 MB | 18.78 MB | 14.31 MB | **2.93×** |

### Comparison to the 10–15 MB Gzip Research Target

- **Target met with substantial margin**: the full single-module
  `llvm-wasm-driver.wasm` plus all three freestanding runtime archives is
  **6.43 MB gzip-9 (6.13 MiB)** and **4.92 MB Brotli-11 (4.69 MiB)** — **35.7%
  below the 10 MB gzip lower bound** and **57.1% below the 15 MB ceiling**.
- **Why single-module beats modular by 2×–3×**: upstream `lldWasm` links
  `LLVMLTO`, which pulls in `LLVMCore`, `LLVMPasses`, and
  `LLVMWebAssemblyCodeGen`. Separate `llc.wasm` + `wasm-ld.wasm` therefore
  duplicate almost the entire LLVM backend twice (`12.62 MB` gzip-9), and adding
  `opt.wasm` duplicates it three times (`18.78 MB` gzip-9, breaking the 15 MB
  target). The same transitive link explains why `FLICK_DRIVER_SLIM` saves only
  4.3 KB gzip: keeping LLVM's full New Pass Manager `-O2`/`-Oz` optimizer inside
  `llvm-wasm-driver.wasm` is essentially free.
- **Why non-LTO + Binaryen beats ThinLTO + Binaryen**: ThinLTO shrinks the
  pre-Binaryen binary by 2.02 MB raw (-206 KB gzip-9), but cross-module inlining
  specializes call sites into distinct function bodies that reduce Binaryen's
  `MergeSimilarFunctions` deduplication and dictionary compressibility. After
  `wasm-opt -Oz`, non-LTO is smaller on every metric (-430 KB raw, -179 KB
  gzip-9, -116 KB Brotli-11).

## Verification, Latency, and Memory Measurements

Measured on `linux-x64` (`Node v24.22.3` / V8, same WebAssembly engine as
Chromium) using `tools/browser-llvm/bench.mjs --iterations 20` and a 50-build
sustained session run against the real built `llvm-wasm-driver.wasm` inside
`createBrowserWasiLlvmAdapter` (`docs/src/playground/wasm-export.worker.ts`):

### Functional verification cases

| Case | Runtime archive linked | Output `.wasm` | Imports | Observed result |
| - | - | -: | -: | - |
| (a) Freestanding scalar (`#2530 control_probe`, `-O2`) | none | 218 B | **0** | `score(1048576, 12345) === 15158` |
| (b) Managed closure + UTF-16 (`run_managed`, `-O2`) | `libflick_rt_managed.a` | 2,298 B | **0** | `run_managed(30, 12) === 42090` (`0` live RC objects) |
| (c) Malformed LLVM IR + immediate recovery build | none | error -> 218 B | **0** | Exit 1 with line/col type diagnostic; next build succeeds (`score29 === 59228`) |

### Latency and linear memory

| Metric | Min | Median | p95 | Max | Notes |
| - | -: | -: | -: | -: | - |
| Cold `WebAssembly.compile` (16.37 MB module, 3 samples) | 45.9 ms | **56.2 ms** | 56.2 ms | 170.5 ms | One-time per worker / CacheStorage load |
| Cold compile + first scalar `-O2` build (3 samples) | 90.1 ms | **224.6 ms** | 224.6 ms | 460.0 ms | First build including V8 tier-up |
| Cached `WebAssembly.Module` -> fresh `Instance` (20 samples) | 2.8 ms | **12.0 ms** | 33.7 ms | 37.5 ms | Zero cross-job state carryover |
| Repeat scalar `-O2` compile+link (20 samples) | 22.7 ms | **41.0 ms** | 71.4 ms | 74.7 ms | Single `llvm-wasm-driver.wasm` invocation |
| Repeat managed closure `-O2` compile+link (5 samples) | 27.3 ms | **33.2 ms** | 49.7 ms | 51.8 ms | Links `libflick_rt_managed.a` from VFS |
| Modular `llc.wasm` + `wasm-ld.wasm` scalar `-O2` (5 samples) | 32.0 ms | 34.4 ms | 35.2 ms | 235.4 ms | Requires 2× download & 2× compilation |

- **Linear memory capacity**: every full `-O2` compile+link run peaks at exactly
  **181 Wasm pages = 11,862,016 bytes (11.31 MiB)** (8 MiB stack-first C stack +
  ~3.3 MiB static data/heap); malformed IR early-exit runs peak at 163 pages
  (10.19 MiB). Modular `llc.wasm` peaks at 11.19 MiB and `wasm-ld.wasm` at
  10.38 MiB.
- **Sustained multi-build memory stability**: across 50 consecutive mixed builds
  (35 scalar, 10 managed closure, 5 deliberate malformed-IR failures after 5
  warmup runs), host process RSS settled flat (`361.5 MiB` at iter 10, `329.9 MiB`
  at iter 20, `330.1 MiB` at iter 30, `333.8 MiB` at iter 40, `330.3 MiB` at
  iter 50; JS heap flat at `8.1–8.3 MiB`), confirming fresh per-job instances
  reclaim linear memory cleanly without monotonic growth.

## Security Boundary and Manifest Schema

`llvm-wasm-driver.wasm` imports exactly **26 `wasi_snapshot_preview1`
functions** (`args_*`, `environ_*`, `clock_time_get`, `fd_*`, `path_*`,
`proc_exit`, `random_get`) and zero Emscripten or host JS glue imports.
`createWasiPreview1Host` ([wasm-export-wasi.ts](../src/playground/wasm-export-wasi.ts))
provides:

- Empty `environ` (0 host env variables), fixed deterministic clock/PRNG seeds,
  and confined `/work` + `/tmp` VFS preopens rejecting `..` escapes, leading `/`
  host paths, NUL bytes, and byte-quota overflows (`ERRNO_NOSPC`).
- Pinned `BrowserLlvmManifest` schema v1 validation
  ([wasm-export-manifest.ts](../src/playground/wasm-export-manifest.ts)):
  rejects non-HTTPS/non-relative URLs, unknown tool IDs, invalid SHA-256 hex,
  wrong magic headers (`\0asm` for `.wasm`, `!<arch>\n` for `.a`), and size
  overruns before caching or compiling.
