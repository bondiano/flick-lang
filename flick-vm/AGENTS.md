# flick-vm

The virtual machine for Flick's ownership IR (`flick-ir/src/memory/`), split
into a tier-neutral standard primitive/runtime/host library (`stdlib`) and two
tiers: Reference (`reference`), the reference-counted executor specified in
[docs/formal/memory.md](../docs/formal/memory.md) and the oracle of every
differential test, and the Engine (`engine`), which runs verified register
bytecode, interpreted or with native code (`engine::native`).

## Layout

- `src/lib.rs` — crate entry exporting `pub mod attach` (`native-host`),
  `pub mod debug`, `pub mod embed` (non-`wasm32`), `pub mod image`,
  `pub mod quickbin`, `pub mod record_shapes`, `pub mod runner`,
  `pub mod sandbox`, `pub mod session`, `pub mod stdlib`, `pub mod reference`,
  and `pub mod engine` (which declares `pub mod native`).
- `src/embed/` — safe Rust embedding API (`EmbeddedVm`, `ExportedFunction`,
  `EmbedValue`, `HostCallOutcome`, `EmbedStepOutcome`, `EmbedError`) and
  host-owned non-blocking scheduler (`start_call`, `step`, `run_until_idle`,
  `wake_host_task`, `fail_host_task`, `abandon_call`), backed by
  `src/reference/program/embed_step.rs` and gated to non-`wasm32` targets.
- `src/bin/flick-vm.rs`, `src/quickbin.rs`, `src/quickbin_stamp.rs`,
  `src/runner.rs` — standalone `flick-vm` runtime executable, `FLKQ` Quickbin
  trailer pack/unpack, compile-time revision stamp, and standalone image runner.
- `src/attach/` — opt-in authenticated REPL attach listener (`server.rs`,
  `auth.rs`, `config.rs`), `Content-Length` + CBOR wire protocol (`wire.rs`),
  and safe-point evaluation/hot-swap execution (`handler.rs`, `runner.rs`).
- `src/debug.rs`, `src/debug/` — tier-neutral debugger core: breakpoint and
  step types, the stop decision a tier's step loop consults before each
  instruction while a debugger is attached (`run.rs`), and frame snapshots
  (`frames.rs`). Reference reads it in `reference/program/debugger.rs`, the Engine in
  `engine/machine_debug.rs` and `engine/stepper_loop.rs`; `session/debug.rs` is
  the `VmSession` API, and `tests/debugger.rs` covers every tier.
- `src/stdlib.rs`, `src/stdlib/` — tier-neutral shared primitive library,
  caller-supplied fuel/allocation/host hooks (`hooks.rs`: `Accounting`,
  `HostEnv`, `VmHooks`, `FuelCounter`, `CountingHooks`, `HostContext`,
  `Unmetered`), pure primitives (`primitives/`), shared CLI command/parser/help/
  completion/runner engine (`cli.rs`, `cli/`), Stage 4 cooperative runtime
  helpers (`runtime/{context,coop,layers}.rs`), host interruption
  (`runtime/interrupt.rs`), Stage 5 host modes (`host.rs`), and the
  persistent Node `HostBridge` (`host_bridge.rs`, `host_bridge/`).
- `src/stdlib/host/http*.rs` — the `http` feature's HTTP server: host
  operations (`http.rs`), listener, acceptor and inbox (`http_server.rs`),
  worker threads with connection framing and limits (`http_worker.rs`),
  readiness waits (`http_net.rs`), request records and responses
  (`http_values.rs`), parser and router (`http_parse.rs`, `http_route.rs`).
  `src/engine/http_certify.rs` decides which callbacks a worker VM may run;
  `src/engine/http_worker.rs` snapshots them at `HttpBind` and runs them in
  instruction batches on a worker's private heap.
- `src/stdlib/host/sqlite*.rs` — `Vm.Sqlite` of `packages/vm-host`: the
  `sqlite` feature's connections, authorizer file policy and progress-handler
  interruption (`sqlite.rs`), value and row conversion (`sqlite_values.rs`),
  and the typed errors a runtime without the feature fails with too
  (`sqlite_error.rs`). `tests/sqlite.rs` (with `tests/sqlite_support/typed.rs`)
  runs `tests/fixtures/sqlite_app.fl` and `tests/fixtures/sqlite_typed_app.fl`.
- `src/reference.rs`, `src/reference/` — Reference: the reference counted heap,
  pattern matcher, and program/fiber/scope/layer executor. Re-exports `HostBridge`, `HostMode`, and
  deterministic host constants from `stdlib` for API compatibility.
- `src/engine/` — the Engine: register bytecode compiler (`prepare.rs`, `prepare_ops.rs`,
  `prepare_ops_data.rs`, `prepare_fuse.rs`), opcode/error types (`opcode.rs`),
  register machine (`machine.rs`, `machine_entry.rs`, `machine_ops.rs`,
  `machine_cli.rs`, `machine_dict.rs`, `machine_call.rs`, `machine_recovery.rs`,
  `machine_native.rs`, etc.), bytecode test runner (`test_runner.rs`,
  `test_runner/`) running over `reference::Heap` and `crate::stdlib`, and the
  Lean recomputation certificates of the unfused translation (`lean_cert.rs`,
  `lean_cert_instr.rs`, `lean_cert_ir.rs`).
- `src/engine/native/` — the Engine's native code: integer loop and pure region
  emitter/executor (`mod.rs`, `backend.rs`, `wasmtime_backend.rs`, `plan.rs`,
  `period.rs`, `ref_globals.rs`, `wasm.rs`, `compiled.rs`, `hooks.rs`, `region/`): core Wasm
  emission and the shared `ArenaHost`/`RegionBackend` seam sit behind
  `wasm-region-emit` (pure-Rust `wasm-encoder`, `wasm32`-compatible), while
  native `wasmtime` + Cranelift + `wasmparser` validation sits behind
  `native-regions`. Emits core Wasm importing only from `"flick_vm"`, with
  period unrolling (`2..=8`), curried closure devirtualization, 1-word nominal
  wrappers, a 64 MiB linear-memory arena with loop watermark compaction,
  serialized concurrent region entry execution, live `NativeRegionCache`
  (`RegionInvalidator`), and clean bailout replay on the interpreted Engine.
- `src/plugins/` (`vm-plugins` feature) — VM plugins, components of
  `flick:vm-plugin` (`flick-plugin/wit/vm/`): loading under the sandbox's
  `plugins` capability, linking against the program's interfaces, the value
  ABI `flick.vm-plugin`, passes (CBOR of `engine::Prepared`, run twice and
  verified) and the pinned wasmtime host; hot intrinsics splice into native
  regions in `src/engine/native/region/hot.rs`. `tests/vm_plugins.rs` runs the
  pinned fixture of `tests/plugins/vm_fixture` on every tier.
- `tests/kernel_primitives.rs` — direct primitive-kernel boundary tests against
  `flick_vm::stdlib` and its accounting/host hooks.
- `tests/http_server.rs`, `tests/http_limits.rs`, `tests/http_support/` —
  the HTTP server over loopback: the fixture of `tests/vm-http`, worker and
  owner parity, keep-alive, limits, draining, cancellation and interruption.
- `tests/engine_numeric.rs` — numeric-policy boundary tests, unsupported-operation
  `PrepareError` span tests, intra-block fusion, tail-call frame reuse, and
  zero-leak checks for `engine`.
- `tests/native_loops.rs`, `tests/native_loops_support/`, `tests/native_regions.rs`,
  `tests/native_regions_support/` — differential tests against `reference`, period
  unrolling, curried MTL regions, closed-record slot loads, cell identity,
  64 MiB arena compaction and limit bailouts, forced/natural bailout hooks,
  standalone Wasm validation, and `examples/mtl` parity tests for native code.

## Rules

- Keep every file under `flick-vm/` at or below 20,000 bytes; split at
  coherent module boundaries rather than growing monolithic files.
- All std primitives, Stage 4 pure context/layer helpers, and Stage 5 host
  modes/bridge belong under `src/stdlib/`, never inside `src/reference/` or
  `src/engine/` executor modules. Both `reference` and `engine` call only
  `crate::stdlib` through its `Accounting`/`VmHooks` adapters.
- `reference` executes explicit `dup`/`drop`/`reuse` instructions as written.
  `Heap::finish` checks for zero live slots and never sweeps leaks.
- A new Engine instruction stays off HTTP worker VMs until
  `engine/http_certify.rs` lists it as worker-safe.
- `engine` must never silently fall back to `reference`; any reachable unsupported
  operation must fail `engine::prepare` with `PrepareError::Unsupported` naming
  the operation and its source span. Keep one `translate_*` function per IR
  operation: `Flick.Bytecode.translate` (`formal/Formal/Bytecode/`) mirrors
  each translator, `just model-certs` recomputes `prepare`'s unfused
  output in Lean, and `translate_correct` proves that translation correct, so
  a translator change needs the Lean translation and its proof updated too.
- Changes to ownership, scope-close, arena, or reuse semantics must keep
  [docs/formal/memory.md](../docs/formal/memory.md) and the Lean proofs in
  `formal/Formal/Memory*.lean` aligned.
- A debugger must not change what a program does: a stop pauses before an
  instruction, which then runs paying its fuel and quantum once, and a step
  loop without an attached debugger checks nothing per instruction.

## Checks

- `cargo test -p flick-vm -- --include-ignored`
- `cargo test -p flick-vm --features vm-plugins --lib --test vm_plugins`,
  and `just check-component vm-fixture` after changing the fixture plugin
- `just model` (runs both `flick-vm` and `flick-model`, including corpus,
  kernel conformance, and counted-memory integration suites).
- `just kernel` (verifies JS, Go, and `flick-vm`'s shared primitive library
  against `tests/kernel` and `tests/kernel/language.txt`).
- `just check` and `just lean` when formal memory contracts are touched.
