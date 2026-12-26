# VM Hot-Region LLVM Evaluation and Decision Record (`#2539`)

This document records the architecture refactoring and empirical evaluation of
using LLVM for hot VM regions on native hosts and in the browser (`#2539`,
part of `#2525`).

## Architecture change: pre-Wasm compilation seam

`RegionBackend` (`vm/engine/src/native/backend.rs`) previously received finished
WebAssembly bytes (`&[u8]` / `RegionImage`). This change moves backend selection
**before** Wasm byte emission:

- `RegionBackend::compile_loop_plan(&self, plan: &ValidatedLoopPlan<'_>)` and
  `RegionBackend::compile_region_plan(&self, plan: &ValidatedRegionPlan<'_>)`
  receive validated plans carrying stable site IDs (`RegionSiteId`), typed
  input/output signatures (`RegionValueType`), safepoint mappings
  (`SafepointMapping`), `#2531` boundary descriptors
  (`RuntimeBoundaryDescriptor`), cache generation IDs, and lazy Wasm/LLVM
  producers.
- Default trait methods invoke `(plan.emit_wasm)()` and forward to
  `instantiate_loop` / `compile_regions`, keeping `WasmtimeBackend` (Cranelift)
  and `BrowserRegionBackend` (`flick-vm-wasm`) unchanged and LLVM-free.
- `NativeRegionCache` (`vm/engine/src/native/region/invalidation.rs`) tracks
  monotonic generations and boundary ABI versions so stale background
  compilations after edits, evictions, or ABI bumps are discarded before
  installation (`try_insert_for_generation`).
- Opt-in `LlvmLoopRegionBackend` (`vm/engine/src/native/llvm_backend.rs`)
  consumes `ValidatedLoopPlan` directly via `llvm_loop_ir.rs`, compiles through
  pinned `opt -passes=verify,default<O2>` → `llc` → `wasm-ld` with zero
  `unsafe` and zero LLVM crate dependencies, and instruments compile, execution,
  bailout, and value-transfer counts (`TransferMetrics`).

## Measurements

Recorded on `2026-12-26` (`x86_64-unknown-linux-gnu`, Linux, LLVM/Clang/LLD
`23.1.3` from `devShells.llvm`, Wasmtime `48.0.8` Cranelift, `hot_int_loop`
LCG `% 65521` matching Reference across all tiers; `vm/flick-vm/tests/llvm_regions_eval.rs`):

| Workload | Bytecode Engine | VM Wasm + Cranelift | LLVM `-O2` → Wasm + Wasmtime | Notes |
| --- | ---: | ---: | ---: | --- |
| Compile latency (1 loop) | 0 µs | 11,377 µs (11.38 ms) | 46,397 µs (46.40 ms) | LLVM subprocesses add +35.0 ms |
| Artifact / cache size | — | core Wasm | 428 B core Wasm | Separate from portable `.fvm` |
| `short_1k` (1,000 iters) | 1,413 µs | 94 µs | 41 µs | LLVM compile dominates by ~875× |
| `repl_10k` (10,000 iters) | 12,138 µs | 193 µs | 111 µs | LLVM compile dominates by ~420× |
| `sustained_1m` (1,000,000 iters) | 1,193,908 µs | 3,562 µs | 3,472 µs | 2.5% faster exec (`90 µs` saved) |
| `sustained_10m` (10,000,000 iters) | 12,947,912 µs | 32,058 µs | 31,958 µs | 0.3% faster exec (`100 µs` saved) |

### Break-even and transfer analysis

- **Break-even call count (LLVM→Wasm vs Cranelift):** Recouping `+35.0 ms` of
  LLVM compilation overhead at `~0.09 ms` saved per 1M-iteration loop invocation
  requires **~390 invocations × 1M iterations (~390M loop iterations)** when
  both paths ultimately execute inside Wasmtime's Cranelift JIT.
- **Why execution times converged at 10M iterations:** Both the hand-written
  `wasm-encoder` emitter and LLVM→Wasm emit clean core `wasm32` loops that
  Wasmtime compiles to x86_64 via Cranelift, where guarded signed remainder
  (`i32.rem_s`) dominates the loop body.
- **Value transfer cost:** Passing `[8 x i32] + i64` through linear memory adds
  minimal per-call overhead (`41–111 µs` including Wasmtime store lock), well
  below interpreter dispatch once iterations exceed `~1,000`.
- **Standalone AOT contrast:** Whole-program native AOT (`flick build --target
  native`, `#2533`–`#2535`) bypasses Wasmtime completely, emits direct x86_64
  machine code with range-proven `urem` (`#2535`), and incurs zero runtime
  compilation pause.

## Per-host decision (ship / narrow / defer)

| Host / Profile | Decision | Threshold & Fallback Policy |
| --- | --- | --- |
| **Native CLI & REPL (short-lived / edit loop)** | **Defer** LLVM JIT; keep Cranelift (`WasmtimeBackend`) default | Keep `WasmtimeBackend` + interpreter (LLVM-free VM). `46 ms` LLVM compile latency regresses CLI startup and interactive REPL edits with no throughput benefit below ~390M iterations. |
| **Native long-lived server / sustained compute** | **Narrow (opt-in seam only)** | Keep the pre-Wasm `RegionBackend::compile_*_plan` seam and `NativeRegionCache` generation/ABI invalidation shipped. Do not enable LLVM-based VM JIT by default unless an in-process native ORC JIT (bypassing Wasmtime re-compilation) or `#2535` range-specialized native code proves >2× sustained speedup over Cranelift with background-only compilation (`threshold >= 10M` iterations or persistent server profile). Recommend standalone AOT (`flick build --target native`) for peak native throughput. |
| **Browser Playground / Web REPL (`flick-vm-wasm`)** | **Defer** LLVM hot-region JIT | Never load LLVM in the browser VM hot path. Downloading a browser LLVM toolchain violates the `2,435,000 B` gzip VM budget and adds multi-second cold-start latency. Keep lazy `BrowserRegionBackend` (`wasm-region-emit`, `BROWSER_REGION_CALL_THRESHOLD = 8`) for interactive VM acceleration, and keep browser LLVM strictly behind explicit on-demand "Build Wasm" export (`#2538`). |

## Verified contract invariants

`vm/flick-vm/tests/llvm_regions_eval.rs` verifies against Reference:

- Pre-Wasm compilation seam invokes `compile_loop_plan` / `compile_region_plan`
  before Wasm byte emission; forced compilation failure falls back seamlessly to
  interpreted Engine bytecode.
- Stale background compilation results, explicit evictions, and ABI version
  changes (`#2531`) are rejected before cache installation.
- Debugger breakpoints reconstruct exact source frames and complete cleanly.
- Forced traps and mid-loop fuel bailouts deoptimize with live values and end
  at zero heap leaks (`Heap::finish().is_ok()`).
- Hot swap preserves live closures from previous generations while new calls
  execute swapped definitions.
- Effectful functions remain excluded from pure native region compilation.
