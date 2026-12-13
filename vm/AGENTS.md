# vm

The virtual machine for Flick's ownership IR (`flick-ir/src/memory/`), its C99
and WebAssembly embedders, test fixtures, verification tools, and benchmarks.
Crate and binary names stay `flick-vm`, `flick-vm-c`, `flick-vm-wasm`, and
`flick-test-vm-fixture`.

`flick-vm` splits into a tier-neutral standard primitive/runtime/host library
(`stdlib`) and two tiers: Reference (`reference`), the reference-counted
executor specified in [docs/formal/memory.md](../docs/formal/memory.md) and the
oracle of every differential test, and the Engine (`engine`), which runs
verified register bytecode, interpreted or with native code (`engine::native`).

## Layout

- `flick-vm/` — core runtime library (`flick-vm`) and standalone executable:
  - `src/lib.rs` — exports `pub mod attach` (`native-host`), `pub mod debug`,
    `pub mod embed` (non-`wasm32`), `pub mod image`, `pub mod quickbin`,
    `pub mod record_shapes`, `pub mod repl_host`, `pub mod runner`,
    `pub mod sandbox`, `pub mod session`, `pub mod stdlib`,
    `pub mod reference`, and `pub mod engine` (declaring `pub mod native`).
  - `src/repl_host/` — shared REPL VM host (`ReplHost`, `ReplHostConfig`,
    `ReplHostDebugger`, `ActivePhrase`, `ReplHostStep`, `SaveSummary`) used by
    both the CLI (`flick/src/repl/vm_*.rs`) and `flick-vm-wasm`
    (`vm/wasm/src/repl/`): preserves tier/sandbox/host_mode/args across reset
    and atomic `.fvm` image load, unifies cooperative stepping, interruption,
    debugger stops/frames/breakpoints, ephemeral measurement, and live
    hot-swap/redef helpers (`wasm32`-clean, no `Session`/`std::fs`).
  - `src/embed/` — safe Rust embedding API (`EmbeddedVm`, `ExportedFunction`,
    `EmbedValue`, `HostCallOutcome`, `EmbedStepOutcome`, `EmbedError`) and
    host-owned non-blocking scheduler (`start_call`, `step`, `run_until_idle`,
    `wake_host_task`, `fail_host_task`, `abandon_call`), backed by
    `src/reference/program/embed_step.rs` and gated to non-`wasm32` targets.
  - `src/bin/flick-vm.rs`, `src/quickbin.rs`, `src/quickbin_stamp.rs`,
    `src/runner.rs` — standalone `flick-vm` runtime executable, `FLKQ` Quickbin
    trailer pack/unpack, compile-time revision stamp, and standalone image
    runner.
  - `src/attach/` — opt-in authenticated REPL attach listener (`server.rs`,
    `auth.rs`, `config.rs`), `Content-Length` + CBOR wire protocol (`wire.rs`),
    and safe-point evaluation/hot-swap execution (`handler.rs`, `runner.rs`).
  - `src/debug.rs`, `src/debug/` — tier-neutral debugger core: breakpoint and
    step types, stop decision consulted before each instruction while attached
    (`run.rs`), and frame snapshots (`frames.rs`). Reference reads it in
    `reference/program/debugger.rs`, the Engine in `engine/machine_debug.rs`
    and `engine/stepper_loop.rs`; `session/debug.rs` exposes the `VmSession`
    API, and `tests/debugger.rs` covers every tier.
  - `src/stdlib.rs`, `src/stdlib/` — tier-neutral shared primitive library,
    caller-supplied fuel/allocation/host hooks (`hooks.rs`: `Accounting`,
    `HostEnv`, `VmHooks`, `FuelCounter`, `CountingHooks`, `HostContext`,
    `Unmetered`), pure primitives (`primitives/`), shared CLI command/parser/
    help/completion/runner engine (`cli.rs`, `cli/`), cooperative runtime
    helpers (`runtime/{context,coop,layers}.rs`), host interruption
    (`runtime/interrupt.rs`), host modes (`host.rs`), and the persistent Node
    `HostBridge` (`host_bridge.rs`, `host_bridge/`).
  - `src/stdlib/host/http*.rs` — the `http` feature's HTTP server: host
    operations (`http.rs`), listener/acceptor/inbox (`http_server.rs`), worker
    threads with connection framing and limits (`http_worker.rs`), readiness
    waits (`http_net.rs`), request/response values (`http_values.rs`), parser
    and router (`http_parse.rs`, `http_route.rs`). `src/engine/http_certify.rs`
    decides which callbacks a worker VM may run; `src/engine/http_worker.rs`
    snapshots them at `HttpBind` and runs them in instruction batches on a
    worker's private heap.
  - `src/stdlib/host/sqlite*.rs` — `Vm.Sqlite` of `packages/vm-host`: the
    `sqlite` feature's connections, authorizer file policy and progress-handler
    interruption (`sqlite.rs`), value/row conversion (`sqlite_values.rs`), and
    typed errors a runtime without the feature fails with too
    (`sqlite_error.rs`). `tests/sqlite.rs` (with `tests/sqlite_support/typed.rs`)
    runs `tests/fixtures/sqlite_app.fl` and `tests/fixtures/sqlite_typed_app.fl`.
  - `src/reference.rs`, `src/reference/` — Reference: the reference-counted
    heap, pattern matcher, and program/fiber/scope/layer executor. Re-exports
    `HostBridge`, `HostMode`, and deterministic host constants from `stdlib`
    for API compatibility.
  - `src/engine/` — the Engine: register bytecode compiler (`prepare.rs`,
    `prepare_ops.rs`, `prepare_ops_data.rs`, `prepare_fuse.rs`,
    `block_table.rs`), eight guarded preparation passes (closed-dictionary
    pooling, closure specialization, direct multi-argument calls & in-place
    tail calls `opt_direct_{call,body,rec}.rs`, scalarized aggregate
    arguments & multi-register returns `opt_scalarize_{call,ret,match,synth}.rs`,
    short pure application splicing, owned projection elision, scalar integer
    tail handlers, and fused `try`/unit-arm memoization), opcode/error types
    (`opcode.rs`), single authoritative opcode metadata table and exhaustive
    structural visitors/remappers (`opcode_meta.rs`, `opcode_visit.rs`,
    `opcode_pc.rs`, `opcode_refs.rs`, `opcode_remap.rs`, `opcode_sample.rs`),
    register machine (`machine*.rs`, including compact `RegVal` with
    `RegVal::Empty` sentinel and lean `Frame`/`End` in `machine_state.rs`,
    attention bitmask in `machine_attention.rs`, cached-frame batched inner
    loop in `machine_fast_loop.rs`, direct/multi-return fast paths in
    `machine_direct.rs`, hot register/scalar helpers in `machine_regs.rs`, and
    single-level flat dispatch in `machine_ops*.rs`), bytecode test runner
    (`test_runner.rs`, `test_runner/`) over `reference::Heap` and
    `crate::stdlib`, and Lean recomputation certificates of the unfused
    translation (`lean_cert.rs`, `lean_cert_instr.rs`, `lean_cert_ir.rs`).
  - `src/engine/native/` — native integer loop and pure region emitter/executor
    (`mod.rs`, `backend.rs`, `wasmtime_backend.rs`, `plan.rs`, `period.rs`,
    `ref_globals.rs`, `wasm.rs`, `compiled.rs`, `hooks.rs`, `region/`): core
    Wasm emission and `ArenaHost`/`RegionBackend` sit behind `wasm-region-emit`
    (pure-Rust `wasm-encoder`, `wasm32`-compatible), while native `wasmtime` +
    Cranelift + `wasmparser` validation sits behind `native-regions`. Emits
    core Wasm importing only from `"flick_vm"`, with period unrolling
    (`2..=8`), curried closure devirtualization, 1-word nominal wrappers, a
    64 MiB linear-memory arena with loop watermark compaction, serialized
    concurrent region entry execution, live `NativeRegionCache`
    (`RegionInvalidator`), and clean bailout replay on the interpreted Engine.
  - `src/plugins/` (`vm-plugins` feature) — VM plugins, components of
    `flick:vm-plugin` (`flick-plugin/wit/vm/`): loading under the sandbox's
    `plugins` capability, linking against the program's interfaces, value ABI
    `flick.vm-plugin`, passes (CBOR of `engine::Prepared`, run twice and
    verified), and the pinned wasmtime host; hot intrinsics splice into native
    regions in `src/engine/native/region/hot.rs`.
  - `tests/` — integration and audit suites (`kernel_primitives.rs`,
    `http_server.rs`, `http_limits.rs`, `engine_numeric.rs`, `native_loops.rs`,
    `native_regions.rs`, `vm_plugins.rs`, `c_ffi_safety.rs`, `wasm_deps.rs`,
    `lean_rules_coverage.rs`, `debugger.rs`, `sqlite.rs`, `fuzz_vm.rs`).
- `c/` (`flick-vm-c`) — thin C99 ABI wrapper (`cdylib`, `staticlib`, `rlib`)
  around `flick_vm::embed` for C/C++ embedding: hand-written C99 header
  `include/flick_vm.h`, `#[repr(C)]` ABI types and panic-catching wrappers
  (`src/lib.rs`), opaque handle counters (`src/handles.rs`), `extern "C"`
  entry points (`src/{config,vm,call,values}.rs`), and 1-to-1 header/symbol
  drift + strict C99 (`-std=c99 -Wall -Wextra -Werror`) end-to-end test
  (`tests/header_and_abi.rs`).
- `wasm/` (`flick-vm-wasm`) — `wasm-bindgen` wrapper around `flick-vm`
  (`default-features = false`, `features = ["record-shapes", "wasm-region-emit"]`)
  exposing single-threaded cooperative `VmSession` and `ReplVmSession` (backed
  by `flick_vm::repl_host::ReplHost`), browser/Node
  `WebAssembly.Module`/`Instance` native region execution (`src/regions.rs`),
  `#992` capabilities and `performance.now()` deadlines, JS host callback
  bridges, and bounded fuel stepping (`start_eval`, `step`, `abandon`).
- `tests/http/` — loopback HTTP server project that VM, JS, and Go must answer
  alike (`flick-vm/tests/http_server.rs`, `flick/tests/cli/vm_http.rs`).
- `tests/plugin-fixture/` — Flick app and pinned `flick-test-vm-fixture`
  component (`plugin/package/{component.wasm,vm-plugin.json}`) exercised by
  `flick-vm/tests/vm_plugins.rs` and `tools/wasm/plugins_check.mjs`.
- `tools/cases/` — `tests/run/model.txt` corpus runner (`just vm-cases`).
- `tools/wasm/` — Node verification harnesses for `flick-vm-wasm`
  (`just vm-wasm`, `just vm-wasm-plugins`).
- `bench/` — VM performance workloads and microbenchmark studies: tracked perf
  benchmarks (`perf/vm-benches.mjs`, `perf/vm-benches/`, `perf/vm-dispatch.fl`,
  imported by `tools/perf/index.mjs`), record-shape and closed-slot benchmarks
  (`record-shapes.{md,mjs}`, `record-shapes/*.csv`, `record-slots.{md,mjs}`),
  and ownership heap probes (`ownership/`).

## Rules

- Keep every `.rs` file under `vm/flick-vm/` at or below 20,000 bytes
  (`flick-vm/tests/c_ffi_safety.rs` enforces this); split at coherent module
  boundaries rather than growing monolithic files.
- Keep `#[forbid(unsafe_code)]` in `vm/flick-vm/src/embed/`; inside
  `vm/flick-vm/src/`, isolate all `unsafe` blocks to `src/ffi/raw.rs` with an
  adjacent `// SAFETY:` comment. In `vm/c/`, keep an adjacent `// SAFETY:`
  comment on every `unsafe` block, wrap every `#[unsafe(no_mangle)] pub extern
  "C" fn` in `catch_unwind` (`ffi_status`, `ffi_ptr`, `ffi_or`), keep
  `include/flick_vm.h` strictly C99-clean and 1-to-1 with exported symbols, and
  never include `flick-vm-c` in `wasm32` builds.
- All std primitives, cooperative context/layer helpers, and host modes/bridge
  belong under `flick-vm/src/stdlib/`, never inside `src/reference/` or
  `src/engine/` executor modules. Both `reference` and `engine` call only
  `crate::stdlib` through its `Accounting`/`VmHooks` adapters.
- `reference` executes explicit `dup`/`drop`/`reuse` instructions as written.
  `Heap::finish` checks for zero live slots and never sweeps leaks.
- Describe every Engine instruction once in
  `flick-vm/src/engine/opcode_meta.rs` (`InstrKind` / `INSTR_META`) and its
  exhaustive visitors/remappers (`opcode_visit.rs`, `opcode_pc.rs`,
  `opcode_refs.rs`, `opcode_remap.rs`, `opcode_sample.rs`). A new Engine
  instruction stays off HTTP worker VMs (default-deny via `WorkerSafety`) until
  explicitly audited there and in `flick-vm/src/engine/http_certify.rs`.
- `engine` must never silently fall back to `reference`; any reachable
  unsupported operation must fail `engine::prepare` with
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
  `hyper`, `wasmtime`, `wasmparser`, `libffi`, `rustix`, `mio`) enter the
  `wasm32-unknown-unknown` dependency graph (`flick-vm/tests/wasm_deps.rs`
  enforces this). Keep VM execution and sandboxing semantics in `flick-vm` and
  stay within the raw and gzipped byte budgets enforced by `just wasm`.

## Checks

- `cargo test -p flick-vm -- --include-ignored`
- `cargo test -p flick-vm --all-features`
- `cargo test -p flick-vm --features vm-plugins --lib --test vm_plugins`, and
  `just check-component vm-fixture` after changing `tests/plugin-fixture/plugin`
- `cargo test -p flick-vm-c`, `cargo clippy -p flick-vm-c --all-targets -- -D warnings`,
  and `just vm-embed`
- `cargo clippy -p flick-vm-wasm --target wasm32-unknown-unknown -- -D warnings`,
  `cargo test -p flick-vm-wasm`, `cargo test -p flick-vm --test wasm_deps`,
  `just vm-wasm`, and `just vm-wasm-plugins`
- `just language-vm` and `just vm-cases`
- `just model` (runs both `flick-vm` and `flick-model`, including corpus,
  kernel conformance, and counted-memory integration suites)
- `just kernel` (verifies JS, Go, and `flick-vm`'s shared primitive library
  against `tests/kernel` and `tests/kernel/language.txt`)
- `just check` and `just lean` when formal memory contracts are touched.
