# vm

The virtual machine for Flick's ownership IR (`flick-ir/src/memory/`), its C99
and WebAssembly embedders, test fixtures, verification tools, and benchmarks.
Public crate and binary names stay `flick-vm`, `flick-vm-c`, `flick-vm-wasm`,
and `flick-test-vm-fixture`; `flick-vm` itself is a facade over seven focused
internal workspace crates (`flick-vm-heap`, `flick-vm-core`, `flick-vm-stdlib`,
`flick-vm-kernel`, `flick-vm-reference`, `flick-vm-engine`, `flick-vm-host`)
with Cargo-enforced acyclic boundaries.

The VM splits into shared value/heap/sandbox data (`core`), a tier-neutral
standard primitive/runtime/CLI library (`stdlib`), one shared semantic kernel
(`kernel`: fibers, groups, handlers/continuations, layers, scopes/arenas,
generators, coords/race, recovery, unwind/async ends, scheduler/cleanup, lazy
cells/resources, c_ffi/plugins, debugger/sandbox hooks), two execution tiers —
Reference (`reference`), the reference-counted executor specified in
[docs/formal/memory.md](../docs/formal/memory.md) and the oracle of every
differential test, and the Engine (`engine`), which runs verified register
bytecode interpreted or with native code (`engine::native`) — plus native OS
host services and C FFI (`host`) and the top-level session/image/embed/CLI
facade (`flick-vm`).

## Workspace crate graph

```text
flick-scalar (../flick-scalar: no_std, no dependencies, verified with Aeneas)
flick-vm-alloc (no dependencies, wasm32-clean; unsafe strictly in system.rs)
flick-vm-map (non-wasm32; unsafe strictly in mapped.rs)
flick-vm-heap (wasm32-clean without `pinned`; unsafe strictly in reserve.rs)
  ▲
flick-vm-core (forbid(unsafe_code), wasm32-clean)
  ▲
flick-vm-stdlib (forbid(unsafe_code), wasm32-clean)
  ▲
flick-vm-kernel (forbid(unsafe_code), wasm32-clean)
  ▲                      ▲
flick-vm-reference     flick-vm-engine (wasm-region-emit wasm32-clean;
(forbid(unsafe_code),   native-regions non-wasm32; forbid(unsafe_code))
 wasm32-clean)            ▲
  ▲                       │
  └───────┬───────────────┘
          │ (non-wasm32, native-host)
     flick-vm-host (non-wasm32; unsafe strictly in ffi/raw.rs)
          ▲
     flick-vm (facade + standalone binary; forbid(unsafe_code))
```

## Layout

- `alloc/` (`flick-vm-alloc`) — `Counting`, the system allocator with a count of
  the bytes a process has. The `flick-vm` binary installs it, and only a run
  with `FLICK_MEMORY` starts the count (`memory_log.rs` of the facade). `unsafe`
  stays in `src/system.rs`, its `GlobalAlloc`.
- `map/` (`flick-vm-map`) — `MappedFile`, a read-only mapping of a prepared
  image for `flick-vm run --mapped`. Its bytes can change, so it gives only
  copies and never a reference. `unsafe` stays in `src/mapped.rs`.
- `heap/` (`flick-vm-heap`) — the word buffer of the flat heap (`HeapWords`):
  a `Vec` that `pin()` moves once into reserved address space, after which
  growth never moves a word (`pinned` feature, 64-bit Unix and Windows).
  `src/native.rs` (`wasmtime` feature) instantiates modules over those words.
  `unsafe` stays in `src/reserve.rs`, whose documentation states its invariant.
- `core/` (`flick-vm-core`) — shared value representation (`Value`, `ObjectId`,
  `ObjectToken`), reference-counted heap (`heap/*`), `causes`, `dict_labels`,
  `record_shapes`, heap graph snapshots (`heap_snap/`), tier-neutral debugger
  state/hooks (`debug/`), the contents of `Bytes` (`shared_bytes.rs`: slices of
  at least half share them), sandbox capabilities and resource limits (`sandbox/`),
  accounting (`accounting.rs`), CLI spec data (`cli_data.rs`), safe
  `NativeHandle`/`NativeFinalizer`, `plugins_abi`, `RegionInvalidator`, and
  `outcome`. Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean.
  The NaN-boxed word (`flat::layout` tags, `make_tagged_bits`, the native
  `val_*` helpers) lives in `flick-scalar` and is re-exported there; change it
  in that crate and keep its Aeneas proof passing (`flick-scalar/AGENTS.md`).
- `stdlib/` (`flick-vm-stdlib`) — tier-neutral shared primitive library,
  caller-supplied fuel/allocation/host hooks (`hooks.rs`: `Accounting`,
  `HostEnv`, `VmHooks`, `FuelCounter`, `CountingHooks`, `HostContext`,
  `Unmetered`), pure primitives (`primitives/`), shared CLI command/parser/
  help/completion/runner engine (`cli.rs`, `cli/`), cooperative runtime helpers
  (`runtime/{context,coop,layers}.rs`), host interruption
  (`runtime/interrupt.rs`), value formatting (`format/`), `session_types`,
  safe `ffi_abi` + `ffi_layout`, `foreign_bridge` (`ForeignBridge`,
  `HostRuntime` hook registration), and pure/deterministic `host` fallback +
  `NativeHostOps` seam. Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean.
- `kernel/` (`flick-vm-kernel`) — shared runtime semantic kernel parameterized over
  representation/host traits (`value`, `observer`, `evidence`, `arenas`,
  `fibers`, `fibers_wake`, `fiber_groups`, `fiber_groups_stop`, `handlers`,
  `scalar_handlers`, `continuations`, `layers`, `layer_context`, `layer_build`,
  `layer_merge`, `scopes`, `scope_close`, `scope_finalizers`, `manual_scope`,
  `deferred`, `generators`, `race`, `coords`, `coords_done`, `recovery`,
  `unwind`, `async_ends`, `lazy`, `resources`, `scheduler`, `scheduler_fibers`,
  `cleanup`, `c_ffi`, `plugins`, `debug`, `sandbox`). Depends only on
  `flick-vm-core` and `flick-vm-stdlib`; strictly `#![forbid(unsafe_code)]` and
  `wasm32`-clean.
- `reference/` (`flick-vm-reference`) — Reference: the AST/CFG reference-counted
  executor (`program/*`, including `program/embed_step.rs` and
  `program/debugger.rs`), `lean_rules/*`, `standalone.rs`, `dictionaries`,
  `evidence`, `handlers`, `layers`, `recovery`, and `reuse`. Depends only on
  `flick-vm-core`, `flick-vm-stdlib`, and `flick-vm-kernel`; strictly
  `#![forbid(unsafe_code)]` and `wasm32`-clean.
- `engine/` (`flick-vm-engine`) — the Engine: register bytecode compiler
  (`prepare.rs`, `prepare_ops.rs`, `prepare_ops_data.rs`, `prepare_fuse.rs`,
  `block_table.rs`), eight guarded preparation passes (closed-dictionary
  pooling, closure specialization, direct multi-argument calls & in-place tail
  calls `opt_direct_{call,body,rec}.rs`, scalarized aggregate arguments &
  multi-register returns `opt_scalarize_{call,ret,match,synth}.rs`, short pure
  application splicing, owned projection elision, scalar integer tail handlers,
  and fused `try`/unit-arm memoization), opcode/error types (`opcode.rs`),
  single authoritative opcode metadata table and exhaustive structural
  visitors/remappers (`opcode_meta.rs`, `opcode_visit.rs`, `opcode_pc.rs`,
  `opcode_refs.rs`, `opcode_remap.rs`, `opcode_sample.rs`), bytecode verifier
  and fuzzer (`verify_bytecode*`, `bytecode_fuzz.rs`), register machine and
  kernel bridges (`machine*.rs`, `bridge_*.rs`, `stepper_loop.rs`,
  `worker_support.rs`), bytecode test runner (`test_runner.rs`, `test_runner/`),
  Lean recomputation certificates of the unfused translation (`lean_cert.rs`,
  `lean_cert_instr.rs`, `lean_cert_ir.rs`, `lean_cert_tests.rs`), and
  `native/` — native integer loop and pure region emitter/executor
  (`wasm-region-emit` pure-Rust `wasm-encoder`, `wasm32`-compatible;
  `native-regions` native `wasmtime` + Cranelift + `wasmparser` validation on
  non-`wasm32`; hot plugin intrinsic splicing in `native/region/hot.rs`; regions
  over the VM heap itself in `native/region/heap/`, which never write memory and
  reject the module if an emitter does). Depends only on `flick-vm-core`,
  `flick-vm-stdlib`, and `flick-vm-kernel` (`native-regions` adds
  `flick-vm-heap`); strictly
  `#![forbid(unsafe_code)]`.
- `host/` (`flick-vm-host`) — native OS host services (`host/*`), HTTP server
  (`host/http*.rs`, plus worker VM certification and execution in
  `http_certify.rs` and `http_worker.rs`), SQLite (`host/sqlite*.rs` under
  `sqlite`), persistent Node `HostBridge` (`host_bridge.rs`, `host_bridge/`),
  and in-process C FFI on Linux, macOS and Windows (`ffi/`, with `unsafe` isolated exclusively to
  `ffi/raw.rs` under `ffi`). Gated off on `wasm32` and non-`native-host`
  builds; wired into `flick-vm-stdlib` and `flick-vm-engine` via `install()`.
- `flick-vm/` (`flick-vm`) — facade library re-exporting the exact public API
  (`attach`, `debug`, `embed`, `engine`, `ffi`, `image`, `plugins`, `quickbin`,
  `record_shapes`, `reference`, `repl_host`, `runner`, `sandbox`, `session`,
  `stdlib`) and forwarding all Cargo features (`native-host`, `record-shapes`,
  `http`, `sqlite`, `ffi`, `wasm-region-emit`, `native-regions`, `vm-plugins`),
  plus the standalone `flick-vm` executable (`src/bin/flick-vm.rs`,
  `quickbin*`, `runner.rs`):
  - `src/repl_host/` — shared `wasm32`-clean REPL VM host (`ReplHost`) used by
    both the CLI (`flick/src/repl/vm_*.rs`) and `flick-vm-wasm`
    (`vm/wasm/src/repl/`).
  - `src/embed/` — safe Rust embedding API (`EmbeddedVm`) and host-owned
    non-blocking scheduler (non-`wasm32`). `embed/device/` lists the host
    functions of `packages/device`: change both together
    (`tests/embed_device.rs`).
  - `src/attach/` — opt-in authenticated REPL attach listener (`native-host`).
  - `src/session/`, `src/image/`, `src/sandbox/` — persistent `VmSession`
    hot-swap/migrations, `.fvm` image save/load/unload, and CBOR/image
    verifiers. `image/prepared/` is the `.fvb` format of bytecode: a change of
    an instruction or a table changes its version (`layout.rs`), and what
    follows from the code is derived in `engine/src/restore.rs`, never read.
    A mapped image leaves code on a `Shelf` (`engine/src/functions.rs`): what
    runs at a start asks `Functions::look`, since an index keeps the function.
  - `src/plugins/` (`vm-plugins` feature) — `flick:vm-plugin@0.1.0` component
    host and double-run verified preparation passes.
  - `tests/` — integration and audit suites (`kernel_primitives.rs`,
    `http_server.rs`, `http_limits.rs`, `engine_numeric.rs`, `native_loops.rs`,
    `native_regions.rs`, `vm_plugins.rs`, `c_ffi_sample.rs`, `c_ffi_copies.rs`, `c_ffi_safety.rs`, `wasm_deps.rs`,
    `lean_rules_coverage.rs`, `debugger.rs`, `sqlite.rs`, `fuzz_vm.rs`).
- `c/` (`flick-vm-c`) — thin C99 ABI wrapper (`cdylib`, `staticlib`, `rlib`)
  around `flick_vm::embed` (`include/flick_vm.h`, `src/{lib,handles,config,vm,call,values}.rs`,
  `tests/header_and_abi.rs`).
- `embedded-test/` (`flick-embedded-test`) — a board made of software for
  `packages/device`: programs (`programs/`), scenarios with the trace each has
  to leave (`scenarios/*.json`) and their runner. A scenario names no part of
  this board, so a real one can run it too. Write the expected trace by hand,
  never from the output of a run. `FLICK_EMBEDDED_REPORT=<file>` keeps the
  traces and the peak of each region as JSON.
- `wasm/` (`flick-vm-wasm`) — `wasm-bindgen` wrapper around `flick-vm`
  (`default-features = false`, `features = ["record-shapes", "wasm-region-emit"]`)
  exposing single-threaded cooperative `VmSession` and `ReplVmSession`, browser
  `WebAssembly` native regions (`src/regions.rs`), and JS host callback bridges.
- `tests/http/` — loopback HTTP server project that VM, JS, and Go must answer
  alike (`flick-vm/tests/http_server.rs`, `flick/tests/cli/vm_http.rs`).
- `tests/ffi-sample/` — `flick-test-ffi-sample`, a C-ABI library written in
  Rust (`cdylib`, `extern "C"`) that `flick-vm/tests/c_ffi_sample.rs` builds
  with cargo and calls on every tier; VM CI runs it on macOS and Windows,
  `test (crates)` on Linux. Keep it free of dependencies.
- `tests/plugin-fixture/` — Flick app and its path package `vm-fixture`
  (`plugin/`: `[package] vm-plugin`, bindings in `plugin/flick/`, pinned
  `flick-test-vm-fixture` component `plugin/package/{component.wasm,vm-plugin.json}`)
  exercised by `flick-vm/tests/vm_plugins.rs`, `tools/wasm/plugins_check.mjs`
  and `flick run --target vm` in `flick/tests/cli/vm_extensions.rs`.
- `tests/plugin-bytes/` — the same layout for the package `vm-bytes`
  (`flick-test-vm-bytes`: `checksum` and an in-place `mix` over `Bytes`,
  with a record wrapper), the baseline of the plugin call path:
  `flick-vm/tests/vm_bytes_plugin.rs` asserts the boundary calls and payload
  copies of each call on every tier, and its ignored test measures a call.
- `tools/cases/` — `tests/run/model.txt` corpus runner (`just vm-cases`).
- `tools/wasm/` — Node verification harnesses for `flick-vm-wasm`
  (`just vm-wasm`, `just vm-wasm-plugins`).
- `bench/` — VM performance workloads and microbenchmark studies: tracked perf
  benchmarks (`perf/vm-benches.mjs`, `perf/vm-benches/`, `perf/vm-dispatch.fl`,
  imported by `tools/perf/index.mjs`), record-shape and closed-slot benchmarks
  (`record-shapes.{md,mjs}`, `record-shapes/*.csv`, `record-slots.{md,mjs}`),
  save-to-value latency of REPL project watches (`watch-latency.{md,py}`,
  `watch-latency/`, `just repl-watch-bench`) and ownership heap probes
  (`ownership/`).

## Rules

- Keep every `.rs` file across all VM crates
  (`vm/{alloc,map,heap,core,stdlib,kernel,reference,engine,host,flick-vm}`) at or below 20,000 bytes
  (`flick-vm/tests/c_ffi_safety.rs` enforces this); split at coherent module
  boundaries rather than growing monolithic files.
- Keep `#![forbid(unsafe_code)]` across `vm/{core,stdlib,kernel,reference,engine,flick-vm}`.
  Isolate all `unsafe` strictly to `vm/host/src/ffi/raw.rs`,
  `vm/heap/src/reserve.rs`, `vm/alloc/src/system.rs` and
  `vm/map/src/mapped.rs`, each block with an adjacent `// SAFETY:` comment
  (`flick-vm/tests/c_ffi_safety.rs` enforces this). In `vm/c/`, keep an adjacent
  `// SAFETY:` comment on every `unsafe` block, wrap every
  `#[unsafe(no_mangle)] pub extern "C" fn` in `catch_unwind` (`ffi_status`,
  `ffi_ptr`, `ffi_or`), keep `include/flick_vm.h` strictly C99-clean and 1-to-1
  with exported symbols, and never include `flick-vm-c` in `wasm32` builds.
- Preserve the acyclic crate graph: `flick-vm-kernel` depends only on
  `flick-vm-core` and `flick-vm-stdlib`, and `flick-vm-reference` and
  `flick-vm-engine` depend only on `flick-vm-core`, `flick-vm-stdlib`, and
  `flick-vm-kernel` (never on each other or on `flick-vm-host`). All std
  primitives, cooperative context/layer helpers, and host seams belong under
  `vm/stdlib/` (and shared execution semantics under `vm/kernel/`, with native
  OS services under `vm/host/`), never duplicated inside `vm/reference/` or
  `vm/engine/`.
- `flick-vm-reference` executes explicit `dup`/`drop`/`reuse` instructions as
  written. `Heap::finish` checks for zero live slots and never sweeps leaks.
- Describe every Engine instruction once in `vm/engine/src/opcode_meta.rs`
  (`InstrKind` / `INSTR_META`) and its exhaustive visitors/remappers
  (`opcode_visit.rs`, `opcode_pc.rs`, `opcode_refs.rs`, `opcode_remap.rs`,
  `opcode_sample.rs`). A new Engine instruction stays off HTTP worker VMs
  (default-deny via `WorkerSafety`) until explicitly audited there and in
  `vm/host/src/http_certify.rs`.
- `flick-vm-engine` must never silently fall back to `flick-vm-reference`; any
  reachable unsupported operation must fail `engine::prepare` with
  `PrepareError::Unsupported` naming the operation and its source span. Keep
  one `translate_*` function per IR operation: `Flick.Bytecode.translate`
  (`formal/Formal/Bytecode/`) mirrors each translator, `just model-certs`
  recomputes `prepare`'s unfused output in Lean, and `translate_correct` proves
  that translation correct, so a translator change needs the Lean translation
  and its proof updated too.
- Changes to ownership, scope-close, arena, or reuse semantics must keep
  [docs/formal/memory.md](../docs/formal/memory.md) and the Lean proofs in
  `formal/Formal/Memory*.lean` aligned.
- A debugger must not change what a program does: a stop pauses before an
  instruction, which then runs paying its fuel and quantum once, and a step
  loop without an attached debugger checks nothing per instruction.
- `flick-vm-wasm` must depend on `flick-vm` with `default-features = false`
  (enabling only `wasm32`-safe features such as `record-shapes` and
  `wasm-region-emit`) so zero OS-only or native-codegen crates (`tokio`,
  `hyper`, `wasmtime`, `wasmparser`, `libffi`, `rustix`, `mio`,
  `flick-vm-host`) enter the `wasm32-unknown-unknown` dependency graph
  (`flick-vm/tests/wasm_deps.rs` enforces this across all `wasm32`-clean VM
  crates). Keep VM execution and sandboxing semantics in the VM crates and stay
  within the raw and gzipped byte budgets enforced by `just wasm`.

## Checks

- `cargo test -p flick-vm -- --include-ignored`
- `cargo test -p flick-vm --all-features`
- `cargo test -p flick-vm-heap -p flick-vm-core -p flick-vm-stdlib -p flick-vm-kernel -p flick-vm-reference -p flick-vm-engine -p flick-vm-host`
- `cargo test -p flick-vm --features vm-plugins --lib --test vm_plugins --test vm_bytes_plugin`,
  and `just check-component vm-fixture` (`vm-bytes`) after changing
  `tests/plugin-fixture/plugin` (`tests/plugin-bytes/plugin`)
- `cargo test -p flick-vm-c`, `cargo clippy -p flick-vm-c --all-targets -- -D warnings`,
  and `just vm-embed`
- `just embedded-test` after changing `embed/device/` or `packages/device`
- `cargo clippy -p flick-vm-wasm --target wasm32-unknown-unknown -- -D warnings`,
  `cargo test -p flick-vm-wasm`, `cargo test -p flick-vm --test wasm_deps`,
  `just vm-wasm`, and `just vm-wasm-plugins`
- `just language-vm` and `just vm-cases`
- `just model` (runs both `flick-vm` and `flick-model`, including corpus,
  kernel conformance, and counted-memory integration suites)
- `just kernel` (verifies JS, Go, and `flick-vm`'s shared primitive library
  against `tests/kernel` and `tests/kernel/language.txt`)
- `just check` and `just lean` when formal memory contracts are touched.
