---
title: VM execution tiers
description: How the Flick VM combines a Reference oracle, a flat register bytecode Engine, and WebAssembly/Cranelift native regions, what Lean proves versus what differential suites check, measured performance, runtime comparisons, and how to choose flags.
---

The Flick virtual machine (`flick-vm`, selected with `--target vm`) runs
Perceus ownership IR (`flick-ir/src/memory/`) without a tracing garbage
collector. Rather than forcing one interpreter to serve both as a formal
specification and as a fast production runtime, the VM splits execution into
two named tiers — **Reference** and the **Engine** — with optional **native
code** compilation inside the Engine.

This chapter explains why those tiers exist, how instructions move through the
pipeline and deoptimize cleanly on bailout, where mechanized Lean 4 proofs stop
and differential tests take over, how fast the VM runs against hand-written
Rust and other runtimes, how it compares to seven production and research
runtimes, and which flags to pick. For the full CLI, manifest, embedding, and
sandbox reference, see [Virtual machine](../../reference/vm/).

## Why two tiers, and how the pipeline works

A single executor faces an inherent tension. Formal verification wants small,
compositional transition rules that map one to one onto a mechanized
operational semantics and check every reference-count invariant on every step.
Production execution wants compact 8-byte registers, interned tags and field
tables, specialized calling conventions, and compiled native code for hot pure
loops and regions.

Flick separates those responsibilities over one shared semantic foundation:

- **Shared VM core (`vm/core`, `vm/stdlib`, `vm/kernel`):** Both tiers share
  the same `#![forbid(unsafe_code)]`, `wasm32`-clean semantic kernel for
  fibers, fiber groups, effect handlers, one-shot continuations, layers,
  C0–C6 scopes and arenas, lazy cells, resources, cooperative scheduling,
  sandboxing, and debugging, plus the tier-neutral `flick.kernel@0.1.0`
  primitive library.
- **Reference (`vm/reference/src/`, `--vm-tier reference`):** Steps directly
  over validated `flick_ir::memory::Program` AST/CFG blocks on the counted
  `reference::Heap` (`Value`/`Data`). Its transition rules match the Lean
  memory machine (`Flick.MemoryMachine`) one to one, and `Heap::finish` asserts
  zero leaked heap slots and host handles. Reference is the default (and only)
  tier for `flick repl` and serves as the executable oracle for differential
  suites and Lean trace certificates.
- **Engine (`vm/engine/src/`, `--vm-tier engine`, default):** Lowers reachable
  memory-IR functions through `prepare_base`, twelve guarded preparation passes
  (eleven modeled in Lean's `optimizeAll` plus `dict_spec`), and intra-block
  peephole fusion, then runs `verify_bytecode` before execution. Any reachable
  operation outside the Engine's contract fails preparation up front with
  `FLICK-P012` and its source span; **the Engine never silently falls back to
  Reference**. At runtime, the Engine interpreter executes contiguous 8-byte
  NaN-boxed `FlatVal` registers over `FlatHeap` with interned
  `TagId`/`FieldId`/`ShapeId` tables (zero string allocations on hot
  construct/match/field paths), marshaling to cold `Heap`/`Value` only at host,
  FFI, plugin, session, and `.fvm` image boundaries. Any optimization guard
  miss falls back cleanly to unspecialized bytecode. `List.set`,
  `List.map` and `List.map_indexed` change a list that nothing else has instead
  of making another one. A record update in the callback of a map then changes
  the record too, if only the list had it. A list of records, of tuples or of
  values of a type with one constructor, with up to 8 fields each, keeps the
  fields of all items side by side, without an object for each item. The Engine
  picks this layout from the first item while the program runs, so generic
  functions work on such lists too. An item that looks different turns the list
  into an ordinary one. Reference always makes new objects.
- **Engine native code (`vm/engine/src/native/`, `--native on`, default with
  `native-regions` and in `flick-vm-wasm`):** Compiles only
  `verify_bytecode`-verified 32-bit integer loops (`IntLoopPlan`, including
  bitwise/shift operations, structured forward branches, and period unrolling)
  and eligible pure regions (including `Int`/`Int64` arithmetic, `ListGetBranch`,
  and `CompareOrdBranch`) into core WebAssembly importing only from
  `"flick_vm"`. Regions read the objects of the VM heap in place and make new
  ones there, without a copy. On native hosts, `wasmparser` validates the
  module and Wasmtime + Cranelift compiles it; in browsers and Node `wasm32`,
  `flick-vm-wasm` instantiates it through the host's synchronous `WebAssembly`
  engine. `flick run`, `flick test` and `flick-vm run` without resource limits or
  `--stats-json` start the program on the interpreter at once. After four calls
  for each instruction of the program, another thread compiles all of it, and
  the program enters the native code once that is ready. A browser compiles at
  the same moment, but the program waits. Where a function comes to something
  that native code does not cover, the interpreter goes on from there. A task
  that a host runs in steps leaves a long native loop at the end of its step. A
  debugger attached during that pause stops in the middle of the loop.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 456" role="img" aria-label="Flick VM execution pipeline from Memory IR and .fvm images to the Reference oracle and to the Engine register bytecode interpreter and WebAssembly/Cranelift native code with zero-leak deoptimization over shared vm/core, vm/stdlib, and vm/kernel crates">
  <path class="arch-rail arch-cobalt" d="M 246 62 L 276 62"/>
  <path class="arch-rail-thin arch-cobalt" d="M 269 57 L 275 62 L 269 67"/>
  <path class="arch-rail arch-violet" d="M 130 108 L 130 130 M 270 202 L 294 202"/>
  <path class="arch-rail-thin arch-violet" d="M 125 123 L 130 129 L 135 123 M 287 197 L 293 202 L 287 207"/>
  <path class="arch-rail arch-green" d="M 568 172 L 604 172"/>
  <path class="arch-rail-thin arch-green" d="M 597 167 L 603 172 L 597 177"/>
  <path class="arch-rail-dash arch-coral" d="M 604 232 L 568 232"/>
  <path class="arch-rail-thin arch-coral" d="M 575 227 L 569 232 L 575 237"/>
  <path class="arch-rail-dash arch-coral" d="M 725 274 L 725 288 M 431 288 L 431 274"/>
  <path class="arch-rail-thin arch-coral" d="M 426 281 L 431 275 L 436 281"/>
  <path class="arch-rail-thin arch-cobalt" d="M 142 274 L 142 362 M 431 346 L 431 362 M 725 346 L 725 362"/>
  <rect class="arch-box" x="14" y="16" width="232" height="92"/>
  <rect class="arch-bar-violet" x="14" y="16" width="4" height="92"/>
  <text class="arch-title" x="26" y="37">Memory IR &amp; .fvm</text>
  <text class="arch-mono" x="26" y="56">flick-ir/src/memory/</text>
  <text class="arch-sub" x="26" y="75">dup/drop, FBIP Reuse, C0–C6</text>
  <text class="arch-muted" x="26" y="95">Validated Program · FLKM image</text>
  <rect class="arch-box" x="276" y="16" width="570" height="92"/>
  <rect class="arch-bar-cobalt" x="276" y="16" width="4" height="92"/>
  <text class="arch-title" x="288" y="37">Reference Tier (--vm-tier reference, REPL default)</text>
  <text class="arch-mono" x="288" y="56">vm/reference/src/ · AST/CFG stepper over counted reference::Heap</text>
  <text class="arch-sub" x="288" y="75">1:1 with Lean Flick.MemoryMachine · asserts 0 live slots and host handles on finish</text>
  <text class="arch-muted" x="288" y="95">Executable specification and oracle for differential suites &amp; just model-certs</text>
  <rect class="arch-box" x="14" y="130" width="256" height="144"/>
  <rect class="arch-bar-violet" x="14" y="130" width="4" height="144"/>
  <text class="arch-title" x="26" y="151">Prepare &amp; Verify</text>
  <text class="arch-mono" x="26" y="170">prepare_base -&gt; 12 opt passes</text>
  <text class="arch-sub" x="26" y="189">11 modeled in Lean (optimizeAll)</text>
  <text class="arch-sub" x="26" y="207">+ dict_spec + block fusion</text>
  <text class="arch-sub" x="26" y="225">verify_bytecode checks bounds,</text>
  <text class="arch-sub" x="26" y="243">arities, handlers before run</text>
  <text class="arch-muted" x="26" y="261">Unsupported op -&gt; FLICK-P012</text>
  <rect class="arch-box-hub" x="294" y="130" width="274" height="144"/>
  <rect class="arch-bar-violet" x="294" y="130" width="5" height="144"/>
  <text class="arch-title" x="308" y="151">Engine Interpreter (--native off)</text>
  <text class="arch-mono" x="308" y="170">vm/engine/src/ · default tier</text>
  <text class="arch-sub" x="308" y="189">8 B NaN-boxed FlatVal registers</text>
  <text class="arch-sub" x="308" y="207">FlatHeap + interned Tag/Field/Shape</text>
  <text class="arch-sub" x="308" y="225">Zero string allocs on hot paths</text>
  <text class="arch-sub" x="308" y="243">Guard miss -&gt; unspecialized bytecode</text>
  <text class="arch-muted" x="308" y="261">Never falls back silently to Reference</text>
  <text class="arch-muted" x="586" y="162" text-anchor="middle">hot</text>
  <text class="arch-muted" x="586" y="250" text-anchor="middle">deopt</text>
  <rect class="arch-box" x="604" y="130" width="242" height="144"/>
  <rect class="arch-bar-green" x="604" y="130" width="4" height="144"/>
  <text class="arch-title" x="616" y="151">Engine Native (--native on)</text>
  <text class="arch-mono" x="616" y="170">vm/engine/src/native/</text>
  <text class="arch-sub" x="616" y="189">IntLoopPlan (i32) + pure regions</text>
  <text class="arch-sub" x="616" y="207">Core Wasm ("flick_vm" only)</text>
  <text class="arch-sub" x="616" y="225">Native: Wasmtime + Cranelift</text>
  <text class="arch-sub" x="616" y="243">Browser: host WebAssembly</text>
  <text class="arch-muted" x="616" y="261">Regions work in the FlatHeap itself</text>
  <rect class="arch-box-sandbox" x="294" y="288" width="552" height="58"/>
  <text class="arch-title" x="308" y="308">Zero-Leak Bailout &amp; Adaptive Backoff</text>
  <text class="arch-sub" x="308" y="325">The Engine goes on from a guard miss or fuel limit, replays after a trap</text>
  <text class="arch-muted" x="308" y="339">Repeated bailouts or too little work per call back off for the run</text>
  <rect class="arch-box" x="14" y="362" width="832" height="80"/>
  <rect class="arch-bar-cobalt" x="14" y="362" width="4" height="80"/>
  <text class="arch-title" x="26" y="383">Shared VM Core (#![forbid(unsafe_code)], wasm32-clean)</text>
  <text class="arch-mono" x="26" y="401">vm/core (Heap, FlatVal/FlatHeap, shapes, sandbox) · vm/stdlib (flick.kernel@0.1.0, CLI, pure host seams)</text>
  <text class="arch-sub" x="26" y="418">vm/kernel: fibers, groups, handlers, one-shot continuations, layers, C0–C6 scopes/arenas, lazy cells, debugger</text>
  <text class="arch-muted" x="26" y="434">Cold marshaling (FlatHeap &lt;-&gt; Heap/Value) at vm/host (OS, HTTP, SQLite, C FFI), VM plugins, sessions, and .fvm</text>
  <circle class="arch-station" cx="130" cy="108" r="4.5"/>
  <circle class="arch-station" cx="246" cy="62" r="4.5"/>
</svg>
</div>
<figcaption><b>VM tier architecture and execution pipeline.</b> Validated memory IR runs directly on Reference or prepares into verified Engine bytecode over <code>FlatVal</code>/<code>FlatHeap</code>. Native code compiles eligible integer loops and pure regions from verified bytecode and bails out without leaks to the interpreted Engine whenever a guard or resource boundary fires.</figcaption>
</figure>

### Deoptimization and adaptive backoff

Native code never changes an object that existed before the call. It counts
references only to the objects it makes, in free blocks and past the end of the
heap.

When a runtime guard misses or a fuel slice expires, native code stops where it
is. Each function from there up to the first one keeps what its registers hold,
the heap takes over the new objects, and the interpreted Engine goes on with a
frame of each function. Nothing runs twice.

Some places cannot be handed over: a WebAssembly trap, a full stack, or the
middle of an instruction that already changed something. There the heap forgets
the new objects, older variables and `Ref`s get back what they held, and the
interpreted Engine runs the call again with its original inputs.

To prevent native calls from slowing down small functions, `RegionBackoffTable`
(`vm/engine/src/machine_native_region.rs`) tracks per-entry bailouts and fuel
consumed. Entries that bail out three times consecutively, exceed a 50% bailout
rate after eight calls, or perform too little work per high-frequency call back
off to the interpreted Engine for the remainder of the run.

## What Lean proves and what is checked differentially

Every claim about the VM distinguishes between **mechanized proofs over formal
models** and **differential or suite checks over the Rust implementation**:

- **Proved in Lean (formal model only):** Checked by `just lean`
  (`lake build --wfail` in `formal/`, zero `sorry`) under the three standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) pinned with
  `#guard_msgs` in
  [`Formal/Axioms.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms.lean),
  [`Formal/Axioms/Memory.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Memory.lean),
  and
  [`Formal/Axioms/Bytecode.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Bytecode.lean).
  **A Lean theorem proves a property of the abstract mathematical model, not of
  the Rust compiler (`flick-core`), the Rust VM (`flick-vm` / `flick-vm-wasm`),
  Cranelift code generation, or the JS and Go runtimes.**
- **Differential (not proved in Lean):** Executes the Rust VM against
  Reference, `flick-model`, other targets, or per-program Lean certificate
  replays (`just model-certs`). Differential suites catch implementation drift
  on tested and generated programs; they are not mechanized proofs of the Rust
  codebase.
- **Tested (not proved in Lean):** Integration, CLI, browser E2E, security, and
  1,000,000-input mutation fuzzing suites covering runtime components outside
  the formal calculi.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 468" role="img" aria-label="Map of formal Lean 4 proofs over abstract models versus differential checks, Lean certificate replays, and runtime tests over the Rust VM implementation">
  <rect class="arch-bar-cobalt" x="14" y="18" width="14" height="14"/>
  <text class="arch-sub" x="34" y="29">Proved in Lean 4 (abstract model)</text>
  <rect class="arch-box-diff" x="276" y="18" width="14" height="14"/>
  <text class="arch-sub" x="296" y="29">Differential / Lean cert replay</text>
  <rect class="arch-box-sandbox" x="538" y="18" width="14" height="14"/>
  <text class="arch-sub" x="558" y="29">Outside Lean models (diff &amp; tested)</text>
  <path class="arch-rail-dash arch-amber" d="M 416 96 L 444 96 M 416 198 L 444 198 M 416 311 L 444 311"/>
  <path class="arch-rail-thin arch-amber" d="M 437 91 L 443 96 L 437 101 M 437 193 L 443 198 L 437 203 M 437 306 L 443 311 L 437 316"/>
  <rect class="arch-box" x="14" y="52" width="402" height="88"/>
  <rect class="arch-bar-cobalt" x="14" y="52" width="4" height="88"/>
  <text class="arch-title" x="26" y="72">Core, Ownership, Scopes &amp; Hot Swap (Model)</text>
  <text class="arch-sub" x="26" y="91">λFlick (T1, T2a, T2b, T4') · λRT (T5, R9)</text>
  <text class="arch-sub" x="26" y="109">Perceus dup/drop, FBIP reuse, C0–C6 LIFO (Memory*)</text>
  <text class="arch-mono" x="26" y="128">HotSwap: SchemeSubsumes, 2-ver frames, rollback</text>
  <rect class="arch-box" x="14" y="154" width="402" height="88"/>
  <rect class="arch-bar-cobalt" x="14" y="154" width="4" height="88"/>
  <text class="arch-title" x="26" y="174">Reference Memory Machine (Model)</text>
  <text class="arch-mono" x="26" y="193">Formal/MemoryMachine.lean (Axioms/Memory.lean)</text>
  <text class="arch-sub" x="26" y="211">Determinism, validated progress, LIFO C0–C6 all exits</text>
  <text class="arch-sub" x="26" y="229">One-shot control, 50-op rules, trace checker soundness</text>
  <rect class="arch-box" x="14" y="256" width="402" height="110"/>
  <rect class="arch-bar-cobalt" x="14" y="256" width="4" height="110"/>
  <text class="arch-title" x="26" y="276">Engine Bytecode &amp; FlatHeap (Model)</text>
  <text class="arch-mono" x="26" y="295">Formal/Bytecode.lean: translate_correct (base)</text>
  <text class="arch-mono" x="26" y="313">Bytecode/Opt/Pipeline.lean: 11 passes (optimizeAll)</text>
  <text class="arch-mono" x="26" y="331">Formal/FlatHeap.lean: flatBytecode_run_refines</text>
  <text class="arch-sub" x="26" y="350">8 B FlatVal tag injectivity · 0 hot string allocs</text>
  <rect class="arch-box-diff" x="444" y="52" width="402" height="88"/>
  <text class="arch-title" x="456" y="72">Reference Traces &amp; Hot Swap — Differential</text>
  <text class="arch-mono" x="456" y="91">just model-certs: Lean replays Reference traces</text>
  <text class="arch-sub" x="456" y="109">lean_rules_coverage.rs: 50 IR ops -&gt; Lean rules</text>
  <text class="arch-sub" x="456" y="128">hotswap_vm_diff: VM vs flick-model session oracle</text>
  <rect class="arch-box-diff" x="444" y="154" width="402" height="104"/>
  <text class="arch-title" x="456" y="174">Engine Bytecode &amp; FlatHeap — Differential</text>
  <text class="arch-mono" x="456" y="193">bytecode_certs.rs: Lean recomputes prepare_base</text>
  <text class="arch-sub" x="456" y="211">Peephole fusion, dict_spec (12th), guards, FlatHeap</text>
  <text class="arch-sub" x="456" y="229">memory_tier1_diff*, just language-vm, just vm-cases</text>
  <text class="arch-sub" x="456" y="246">just kernel · just vm-wasm (browser vs Reference)</text>
  <rect class="arch-box-sandbox" x="444" y="272" width="402" height="94"/>
  <text class="arch-title" x="456" y="292">Outside Lean Models — Differential &amp; Tested</text>
  <text class="arch-sub" x="456" y="311">Native code (Cranelift &amp; browser Wasm): native_loops,</text>
  <text class="arch-sub" x="456" y="328">native_regions, native_region_backoff, int64_native_diff</text>
  <text class="arch-sub" x="456" y="346">.fvm roundtrip (350 seeds) · vm/host, FFI, plugins, fuzz</text>
  <rect class="arch-box-hub" x="14" y="384" width="832" height="68"/>
  <rect class="arch-bar-violet" x="14" y="384" width="5" height="68"/>
  <text class="arch-title" x="28" y="405">Explicit Model-to-Implementation Boundary</text>
  <text class="arch-sub" x="28" y="424">Lean 4 proves the mathematical models (formal/, axioms pinned in Formal/Axioms/*.lean to propext, Classical.choice, Quot.sound).</text>
  <text class="arch-sub" x="28" y="441">Rust code in flick-core, flick-vm, flick-vm-wasm, Cranelift emission, and JS/Go runtimes is verified differentially and by tests.</text>
</svg>
</div>
<figcaption><b>Proved model guarantees versus differential implementation checks.</b> Solid cobalt boxes live in <code>formal/</code> and are verified by <code>just lean</code>; dashed amber and coral boxes check the Rust compiler and VM tiers differentially against Reference, <code>flick-model</code>, and per-program Lean certificates.</figcaption>
</figure>

| Layer | Status | Scope and reference |
| - | - | - |
| Core types, regions, ownership, and C0–C6 scopes | **Proved in Lean (model)** | [`docs/formal/core.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/core.md), [`docs/formal/regions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/regions.md), [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`formal/README.md`](https://github.com/bondiano/flick-lang/blob/main/formal/README.md) |
| Reference memory-IR machine (50 ops, determinism, progress, LIFO finalization, one-shot `control`, trace replay) | **Proved in Lean (model)** | [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`Formal/MemoryMachine.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/MemoryMachine.lean) |
| Engine base translation (`translate_correct`), eleven modeled preparation passes (`optimizeAll_sim`, `optimizeAll_translate_correct`), and `FlatHeap` refinement (`flatBytecode_run_refines`) | **Proved in Lean (model)** | [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`Formal/Bytecode/Opt/Pipeline.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Bytecode/Opt/Pipeline.lean), [`Formal/FlatHeap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/FlatHeap.lean) |
| Live hot-swap `SchemeSubsumes`, two-version frame typing, and atomic migration rollback | **Proved in Lean (model)** | [`docs/formal/hot-swap.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/hot-swap.md), [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`Formal/HotSwap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/HotSwap.lean) |
| Rust Reference trace replay & op-to-rule exhaustiveness | **Differential** | `just model-certs` (`memory_certs.rs`, `lean_rules_coverage.rs`) |
| Rust Engine `prepare_base` certificates, peephole fusion, `dict_spec` (12th pass), guard fallbacks, `FlatHeap`, and browser Wasm VM parity | **Differential** | `just model-certs` (`bytecode_certs.rs`), `just model-vm`, `memory_tier1_diff*`, `just language-vm`, `just vm-cases`, `just kernel`, `just vm-wasm` |
| Engine native code (Cranelift & browser Wasm loops/regions, bailouts, backoff, `Int64` boundaries) | **Differential** | `native_loops.rs`, `native_regions.rs`, `native_region_backoff.rs`, `int64_native_diff.rs`, `vm_native.rs` |
| `.fvm` save/load roundtrip (350 generated seeds, DAG sharing, `Ref` cycles, zero leaks) & runtime hot-swap session parity | **Differential** | `memory_image_roundtrip.rs`, `hotswap_vm_diff` |
| Sandbox limits, HTTP server, SQLite, C FFI, VM plugins, Quickbin packaging, and 1M-input bytecode/image mutation fuzzing | **Tested** | `sandbox*.rs`, `http_*.rs`, `sqlite.rs`, `c_ffi*.rs`, `vm_plugins.rs`, `vm_exe.rs`, `just fuzz` |

## Performance: per-instruction cost and workload comparisons

Performance is tracked through the
[flick-bench](https://github.com/bondiano/flick-bench) corpus (pinned in
[`tools/perf/bench-pin.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/bench-pin.json),
commit `1327182`) and the in-repo VM benchmark suite (`vm/bench/perf/`). The
[#1805](https://github.com/bondiano/flick-lang/issues/1805) performance targets
are **≤ 5 ns per interpreted instruction** and **≤ 1.5× hand-written Rust** on
compiled native code.

### Method, machine, and revisions

- **Machine:** Linux 6.6 `x86_64`, AMD Ryzen 9 9950X3D (16 cores / 32 threads).
- **Date and revision:** Measured on **2026-12-16 (UTC)** at Flick `main`
  commit `1e16defed`, against the recorded `#1817` baseline on the same CPU
  model (`09be0b43b`, 2026-12-09).
- **Corpus and harnesses:** `flick-bench` commit `1327182` (`fast` level,
  `small` and `small2` scales, 1 thread). Because `main` commit `bd22a9fd2`
  made `std` an explicit dependency before `flick-bench` updated its manifests,
  the scratch checkout added `[dependencies] std = "0.3.0"`,
  `[lint] no-let-assert = false`, and the missing `import` lines via
  `flick check --fix` without modifying any benchmark algorithm.
- **Toolchains on this host:** `rustc 1.100.1`, `go 1.27.4`, Node.js `v24.22.3`,
  Erlang/OTP `29` (BEAM with busy-waiting disabled: `+sbwt none +sbwtdcpu none +sbwtdio none`),
  CPython `3.13.18`, and Lua `5.5.1` (timed with the same `wait4` single-process
  harness against the exact `flick-bench` `lua/fast.lua` scripts and
  `expected.toml` answers).
- **Headline metric:** One fresh OS process per run with startup included,
  taking minimum user + system CPU time via `wait4` for single-threaded tasks
  (`aoc2024-d06`, `render-keyed-diff`) and minimum wall time for `mt-histogram`
  (`threads = 1`).
- **ns per instruction:** Computed from the slope
  `(CPU(small2) - CPU(small)) / (dispatched(small2) - dispatched(small))` with
  `--native off`. Taking the slope cancels process startup and `.fvm` loading;
  instructions that call into `stdlib` (such as sorting or hashing) count as
  one dispatch, so the corpus slope measures **VM + stdlib** per instruction,
  whereas `vm-dispatch.fl` (`fib 22 + count 500000 0`) isolates pure bytecode
  dispatch.

### Nanoseconds per interpreted instruction

Across the three `flick-bench` workloads, the Engine interpreter's cost dropped
from a **63.1 ns/instr** geometric mean at `09be0b43b` to **16.5 ns/instr** at
`1e16defed` (3.8× faster per instruction), while single-threaded instructions
dispatched on `aoc2024-d06 + render-keyed-diff` fell from `872,490,826` to
`208,672,124` (4.2× fewer instructions). On pure bytecode dispatch
(`vm/bench/perf/vm-dispatch.fl`, `4,930,038` instructions, 36 heap allocations),
median wall time including process startup and image load is **25.8 ms**
(**5.2 ns/instr**), down from 386.6 ms before batched checks and 58.5–61.8 ms
(11.9–12.5 ns/instr) before flat NaN-boxed `FlatVal`/`FlatHeap`.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 344" role="img" aria-label="Horizontal bar chart comparing nanoseconds per interpreted VM instruction between baseline commit 09be0b43b and current commit 1e16defed against the 5 ns per instruction target">
  <rect class="arch-chart-bar-muted" x="220" y="14" width="14" height="10"/>
  <text class="arch-sub" x="240" y="23">Baseline (#1817, 09be0b43b / post-#1819 for vm-dispatch)</text>
  <rect class="arch-bar-violet" x="598" y="14" width="14" height="10"/>
  <text class="arch-sub" x="618" y="23">Current main (1e16defed, 2026-12-16)</text>
  <line class="arch-chart-grid" x1="220" y1="42" x2="220" y2="306"/>
  <line class="arch-chart-grid" x1="292" y1="42" x2="292" y2="306"/>
  <line class="arch-chart-grid" x1="364" y1="42" x2="364" y2="306"/>
  <line class="arch-chart-grid" x1="436" y1="42" x2="436" y2="306"/>
  <line class="arch-chart-grid" x1="508" y1="42" x2="508" y2="306"/>
  <line class="arch-chart-grid" x1="580" y1="42" x2="580" y2="306"/>
  <line class="arch-chart-grid" x1="652" y1="42" x2="652" y2="306"/>
  <line class="arch-chart-grid" x1="724" y1="42" x2="724" y2="306"/>
  <line class="arch-chart-axis" x1="220" y1="306" x2="760" y2="306"/>
  <line class="arch-chart-target" x1="256" y1="38" x2="256" y2="306"/>
  <text class="arch-chart-target-label" x="261" y="47">#1805 target &lt;= 5 ns</text>
  <text class="arch-chart-label" x="14" y="74">Corpus geomean (3 tasks)</text>
  <text class="arch-chart-sublabel" x="14" y="88">small -&gt; small2 slope</text>
  <rect class="arch-chart-track" x="220" y="61" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="61" width="454.3" height="12"/>
  <text class="arch-chart-tick" x="680" y="71">63.1 ns</text>
  <rect class="arch-chart-track" x="220" y="76" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="76" width="118.8" height="13"/>
  <text class="arch-chart-val" x="345" y="87">16.5 ns (3.8x)</text>
  <text class="arch-chart-label" x="14" y="122">aoc2024-d06</text>
  <text class="arch-chart-sublabel" x="14" y="136">grid simulation, fast</text>
  <rect class="arch-chart-track" x="220" y="109" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="109" width="402.5" height="12"/>
  <text class="arch-chart-tick" x="628" y="119">55.9 ns</text>
  <rect class="arch-chart-track" x="220" y="124" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="124" width="95.8" height="13"/>
  <text class="arch-chart-val" x="322" y="135">13.3 ns (4.2x)</text>
  <text class="arch-chart-label" x="14" y="170">mt-histogram</text>
  <text class="arch-chart-sublabel" x="14" y="184">map-reduce, 1 thread</text>
  <rect class="arch-chart-track" x="220" y="157" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="157" width="463.7" height="12"/>
  <text class="arch-chart-tick" x="690" y="167">64.4 ns</text>
  <rect class="arch-chart-track" x="220" y="172" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="172" width="103.7" height="13"/>
  <text class="arch-chart-val" x="330" y="183">14.4 ns (4.5x)</text>
  <text class="arch-chart-label" x="14" y="218">render-keyed-diff</text>
  <text class="arch-chart-sublabel" x="14" y="232">keyed UI list diff, fast</text>
  <rect class="arch-chart-track" x="220" y="205" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="205" width="502.6" height="12"/>
  <text class="arch-chart-tick" x="729" y="215">69.8 ns</text>
  <rect class="arch-chart-track" x="220" y="220" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="220" width="169.2" height="13"/>
  <text class="arch-chart-val" x="395" y="231">23.5 ns (3.0x)</text>
  <line class="arch-chart-grid" x1="14" y1="248" x2="846" y2="248"/>
  <text class="arch-chart-label" x="14" y="271">vm-dispatch.fl (pure)</text>
  <text class="arch-chart-sublabel" x="14" y="285">4.93M instrs, wall incl. load</text>
  <rect class="arch-chart-track" x="220" y="258" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="258" width="90.0" height="12"/>
  <text class="arch-chart-tick" x="316" y="268">12.5 ns (post-#1819)</text>
  <rect class="arch-chart-track" x="220" y="273" width="540" height="13"/>
  <rect class="arch-bar-cobalt" x="220" y="273" width="37.4" height="13"/>
  <text class="arch-chart-val" x="264" y="284">5.2 ns (25.8 ms median)</text>
  <text class="arch-chart-tick" x="216" y="324">0</text>
  <text class="arch-chart-tick" x="285" y="324">10</text>
  <text class="arch-chart-tick" x="357" y="324">20</text>
  <text class="arch-chart-tick" x="429" y="324">30</text>
  <text class="arch-chart-tick" x="501" y="324">40</text>
  <text class="arch-chart-tick" x="573" y="324">50</text>
  <text class="arch-chart-tick" x="645" y="324">60</text>
  <text class="arch-chart-tick" x="717" y="324">70 ns/instr</text>
</svg>
</div>
<figcaption><b>Nanoseconds per interpreted instruction on AMD Ryzen 9 9950X3D (<code>--vm-tier engine --native off</code>).</b> Linear scale; shorter bars are faster. Corpus rows use the <code>small</code> to <code>small2</code> CPU-time slope (<code>flick-bench</code> <code>1327182</code>, 2026-12-16 vs <code>09be0b43b</code> on 2026-12-09). <code>vm-dispatch.fl</code> measures median wall time over 4,930,038 instructions including startup.</figcaption>
</figure>

### Workloads against CPython, Lua, BEAM, Go, and JS

On the same AMD Ryzen 9 9950X3D machine (`1e16defed`, 2026-12-16), the chart
below compares Flick's targets (VM interpreter, VM with native code, Go, and
JS) alongside hand-written Go, Node.js, Lua 5.5.1, CPython 3.13, and BEAM
(Erlang/OTP 29), expressed as multiples of hand-written Rust (`1.0×`) on a
logarithmic scale. Weekly cross-platform runs (including Java and OCaml on
GitHub-hosted runners) are published at
[bondiano.github.io/flick-bench](https://bondiano.github.io/flick-bench/).

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 442" role="img" aria-label="Log-scale horizontal grouped bar chart of runtime slowdowns relative to hand-written Rust across aoc2024-d06, render-keyed-diff, and mt-histogram for Go, Flick Go, Node.js, Lua, Flick JS, CPython, BEAM, Flick VM interpreter, and Flick VM native">
  <rect class="arch-bar-cobalt" x="210" y="14" width="12" height="10"/>
  <text class="arch-sub" x="228" y="23">aoc2024-d06</text>
  <rect class="arch-bar-violet" x="342" y="14" width="12" height="10"/>
  <text class="arch-sub" x="360" y="23">render-keyed-diff</text>
  <rect class="arch-bar-amber" x="506" y="14" width="12" height="10"/>
  <text class="arch-sub" x="524" y="23">mt-histogram (1T)</text>
  <line class="arch-chart-grid" x1="210" y1="42" x2="210" y2="394"/>
  <line class="arch-chart-grid" x1="291.1" y1="42" x2="291.1" y2="394"/>
  <line class="arch-chart-grid" x1="380" y1="42" x2="380" y2="394"/>
  <line class="arch-chart-grid" x1="461.1" y1="42" x2="461.1" y2="394"/>
  <line class="arch-chart-grid" x1="550" y1="42" x2="550" y2="394"/>
  <line class="arch-chart-grid" x1="631.1" y1="42" x2="631.1" y2="394"/>
  <line class="arch-chart-grid" x1="720" y1="42" x2="720" y2="394"/>
  <line class="arch-chart-axis" x1="210" y1="394" x2="720" y2="394"/>
  <line class="arch-chart-target" x1="239.9" y1="38" x2="239.9" y2="394"/>
  <text class="arch-chart-target-label" x="245" y="47">#1805 native &lt;= 1.5x</text>
  <text class="arch-chart-label" x="14" y="76">Go (hand-written)</text>
  <rect class="arch-bar-cobalt" x="210" y="59" width="40.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="68" width="68.5" height="7"/>
  <rect class="arch-bar-amber" x="210" y="77" width="4.0" height="7"/>
  <text class="arch-chart-val" x="732" y="75">1.6x gm</text>
  <text class="arch-chart-label" x="14" y="114">Flick Go target</text>
  <rect class="arch-bar-cobalt" x="210" y="97" width="72.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="106" width="132.2" height="7"/>
  <rect class="arch-bar-amber" x="210" y="115" width="67.6" height="7"/>
  <text class="arch-chart-val" x="732" y="113">3.4x gm</text>
  <text class="arch-chart-label" x="14" y="152">JS (Node.js 24)</text>
  <rect class="arch-bar-cobalt" x="210" y="135" width="217.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="144" width="151.1" height="7"/>
  <rect class="arch-bar-amber" x="210" y="153" width="142.9" height="7"/>
  <text class="arch-chart-val" x="732" y="151">10.0x gm</text>
  <text class="arch-chart-label" x="14" y="190">Lua 5.5.1</text>
  <rect class="arch-bar-cobalt" x="210" y="173" width="222.1" height="7"/>
  <rect class="arch-bar-violet" x="210" y="182" width="151.5" height="7"/>
  <rect class="arch-bar-amber" x="210" y="191" width="143.0" height="7"/>
  <text class="arch-chart-val" x="732" y="189">10.3x gm</text>
  <text class="arch-chart-label" x="14" y="228">Flick JS target</text>
  <rect class="arch-bar-cobalt" x="210" y="211" width="279.9" height="7"/>
  <rect class="arch-bar-violet" x="210" y="220" width="207.6" height="7"/>
  <rect class="arch-bar-amber" x="210" y="229" width="144.7" height="7"/>
  <text class="arch-chart-val" x="732" y="227">17.4x gm</text>
  <text class="arch-chart-label" x="14" y="266">CPython 3.13</text>
  <rect class="arch-bar-cobalt" x="210" y="249" width="315.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="258" width="169.2" height="7"/>
  <rect class="arch-bar-amber" x="210" y="267" width="311.1" height="7"/>
  <text class="arch-chart-val" x="732" y="265">36.3x gm</text>
  <text class="arch-chart-label" x="14" y="304">BEAM (Erlang OTP 29)</text>
  <rect class="arch-bar-cobalt" x="210" y="287" width="399.3" height="7"/>
  <rect class="arch-bar-violet" x="210" y="296" width="265.5" height="7"/>
  <rect class="arch-bar-amber" x="210" y="305" width="212.2" height="7"/>
  <text class="arch-chart-val" x="732" y="303">52.4x gm</text>
  <text class="arch-chart-label" x="14" y="342">Flick VM (--native off)</text>
  <rect class="arch-bar-cobalt" x="210" y="325" width="448.8" height="7"/>
  <rect class="arch-bar-violet" x="210" y="334" width="425.1" height="7"/>
  <rect class="arch-bar-amber" x="210" y="343" width="407.7" height="7"/>
  <text class="arch-chart-val" x="732" y="341">325.7x gm</text>
  <text class="arch-chart-label" x="14" y="380">Flick VM (--native on)</text>
  <rect class="arch-bar-cobalt" x="210" y="363" width="458.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="372" width="428.2" height="7"/>
  <rect class="arch-bar-amber" x="210" y="381" width="415.1" height="7"/>
  <text class="arch-chart-val" x="732" y="379">356.1x gm</text>
  <text class="arch-chart-tick" x="200" y="412">1x (Rust)</text>
  <text class="arch-chart-tick" x="284" y="412">3x</text>
  <text class="arch-chart-tick" x="370" y="412">10x</text>
  <text class="arch-chart-tick" x="451" y="412">30x</text>
  <text class="arch-chart-tick" x="537" y="412">100x</text>
  <text class="arch-chart-tick" x="618" y="412">300x</text>
  <text class="arch-chart-tick" x="703" y="412">1000x</text>
  <text class="arch-chart-sublabel" x="210" y="430">Log10 scale · shorter bars are faster · right column shows 3-task geometric mean vs Rust (1.0x)</text>
</svg>
</div>
<figcaption><b><code>flick-bench</code> workloads relative to hand-written Rust (<code>fast</code> level, <code>small</code> scale, 1 thread, AMD Ryzen 9 9950X3D, Flick <code>1e16defed</code>, 2026-12-16).</b> At the #1817 baseline (<code>09be0b43b</code>, 2026-12-09), Flick VM measured 2,807× (interpreter) and 3,761× (native) gated single-threaded geometric mean; on <code>1e16defed</code> those same two single-threaded tasks measure 371.7× and 404.2× (7.6× and 9.3× faster).</figcaption>
</figure>

| Runtime | `aoc2024-d06` (`small`) | `render-keyed-diff` (`small`) | `mt-histogram` (`small`, 1T) | 3-task geomean |
| - | -: | -: | -: | -: |
| Rust `1.100.1` (baseline) | `1.5 ms` (`1.0×`) | `12.4 ms` (`1.0×`) | `8.7 ms` (`1.0×`) | `1.0×` |
| Go `1.27.4` (hand-written) | `2.6 ms` (`1.7×`) | `31.4 ms` (`2.5×`) | `8.4 ms` (`1.0×`) | `1.6×` |
| Flick Go target (`1e16defed`) | `4.0 ms` (`2.6×`) | `74.2 ms` (`6.0×`) | `21.7 ms` (`2.5×`) | `3.4×` |
| JS (Node.js `24.22.3`) | `28.7 ms` (`18.9×`) | `95.9 ms` (`7.7×`) | `60.3 ms` (`6.9×`) | `10.0×` |
| Lua `5.5.1` | `30.8 ms` (`20.2×`) | `96.5 ms` (`7.8×`) | `60.4 ms` (`6.9×`) | `10.3×` |
| Flick JS target (`1e16defed`) | `67.4 ms` (`44.3×`) | `206.3 ms` (`16.6×`) | `61.8 ms` (`7.1×`) | `17.4×` |
| CPython `3.13.18` | `108.3 ms` (`71.3×`) | `122.7 ms` (`9.9×`) | `588.6 ms` (`67.6×`) | `36.3×` |
| BEAM (Erlang/OTP `29`) | `339.5 ms` (`223.4×`) | `452.1 ms` (`36.4×`) | `154.1 ms` (`17.7×`) | `52.4×` |
| Flick VM (`engine --native off`) | `663.5 ms` (`436.5×`) | `3925.7 ms` (`316.5×`) | `2177.3 ms` (`250.2×`) | `325.7×` |
| Flick VM (`engine --native on`) | `751.9 ms` (`494.7×`) | `4095.9 ms` (`330.2×`) | `2405.8 ms` (`276.4×`) | `356.1×` |
| Flick VM baseline (`09be0b43b`, interp) | `2128×` | `3703×` | `1837×` | `2437×` |

### What runs as native code and what stays interpreted

A function runs as native code when some path through it performs no effect, and
up to the effect on the others. Mutable
variables, `Ref`, typed errors under `try` and iterators over lists are part of
native code. So is a loop of a function that performs effects itself, as long as
the turns of the loop do not: the Engine enters the loop natively and gets it
back about every million units of fuel, which keeps interruption prompt.

Performing an operation declared without `control` stays in native code too, when
native code can run the arm that answers it to the end. Such an arm raises no
error, runs no loop, performs no operation itself and calls no function that it
got from elsewhere; its state can be in a `Ref`. A loop of a million such
operations takes 0.36 s instead of 0.80 s, as long as the same loop without the
effect, and 0.15 s instead of 1.28 s with a counter in a `Ref` (2026-12-29).

Native code also runs `try … with` for an effect itself, with operations declared
`control` and `abort`. An arm may call `resume` at any place, once or not at all;
it may not store it or pass it on. A million operations under 62,500 handlers,
whose arms still have work to do after `resume`, take 0.31 s instead of 1.25 s
(2026-12-29). The interpreter does the rest: a handler that also catches errors,
an operation performed inside of `try` for errors, of a comprehension or of a
function that `List.map` and the like call, and a handler that was installed
before its function had native code, such as one around the whole program.

A release build (`--profile release`) copies a generic function for the instances
it is called with, and calls the copy. `List.sort` of tuples then compares their
fields, not through the methods of a dictionary, and the whole sort is native
code: 200,000 pairs take 0.1 s instead of 6.0 s (2026-12-29, a machine under
load). A sort is native only when native code covers its comparison. Debug
builds, the REPL and the browser pass dictionaries.

The function given to `List.map`, `List.fold_left` and the like is often known
where it is used: a `fun`, a section or a top-level function. Native code calls
such a function directly for each item, with both arguments at once in a fold.

In a list that keeps the fields of its items side by side, native code reads
and replaces them in place. That covers short functions given to list functions
that only use fields of the item, record and tuple patterns, and reads of the
fields of an item that a `for` loop or `List.at` finds, also in the branches
after it. An item that is needed as a whole, to be kept or passed on, gets an
object of its own then. 10,000 records are 25 objects instead of 20,025, and a
pass that changes a field of each and sums them up takes half the time it takes
with an object for each. `List.sort_by` moves the fields once, when the order is
known, and takes a third less time. `List.set` with a new record takes 1.25 times
longer, as that record is an object for a moment, and without native code work on
such lists takes up to 1.2 times longer (2026-12-30). Records with a `Ref` in a
field stay objects, as what changes in them is in the `Ref`.

A text or `BigInt` literal is an object too. Native code makes it at most twice in
a call, however often the call comes back to it.

These stay in the interpreter:

- code that performs other effects, with the comprehensions written directly in
  it, and lazy sequences;
- operations on `BigInt` of several hundred digits and more;
- calls that make `Ref`s and need more than 64 MiB for new objects: `Ref`s that
  hold themselves are only freed outside native code;
- functions so small that entering native code costs more than they do.

The table above was measured before native code covered `Ref`, such loops and
lists of more than 65,533 items. Now native code takes 95 ms instead of 599 ms
for `aoc2024-d06`, 195 ms instead of 2,024 ms for `mt-histogram` and 933 ms
instead of 3,131 ms for `render-keyed-diff`, whose lists have 80,401 items
(`fast`, `small`, 2026-12-27, a machine under load).

On pure computational loops and the in-repo VM workloads (`vm/bench/perf/`),
the split across all three execution modes shows where each tier pays off:

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 286" role="img" aria-label="Log-scale bar chart comparing Reference, Engine interpreter, and Engine native code wall times in milliseconds on numeric, vm-dispatch, validation, and mtl benchmarks">
  <rect class="arch-chart-bar-muted" x="210" y="14" width="12" height="10"/>
  <text class="arch-sub" x="228" y="23">Reference (--vm-tier reference)</text>
  <rect class="arch-bar-violet" x="456" y="14" width="12" height="10"/>
  <text class="arch-sub" x="474" y="23">Engine (--native off)</text>
  <rect class="arch-bar-green" x="636" y="14" width="12" height="10"/>
  <text class="arch-sub" x="654" y="23">Engine (--native on)</text>
  <line class="arch-chart-grid" x1="210" y1="40" x2="210" y2="238"/>
  <line class="arch-chart-grid" x1="364.5" y1="40" x2="364.5" y2="238"/>
  <line class="arch-chart-grid" x1="519.0" y1="40" x2="519.0" y2="238"/>
  <line class="arch-chart-grid" x1="673.5" y1="40" x2="673.5" y2="238"/>
  <line class="arch-chart-axis" x1="210" y1="238" x2="720" y2="238"/>
  <text class="arch-chart-label" x="14" y="68">numeric (1M i32 loop)</text>
  <rect class="arch-chart-bar-muted" x="210" y="48" width="481.0" height="9"/>
  <text class="arch-chart-tick" x="697" y="56">1298.9 ms</text>
  <rect class="arch-bar-violet" x="210" y="60" width="313.4" height="9"/>
  <text class="arch-chart-tick" x="529" y="68">106.8 ms (12.2x)</text>
  <rect class="arch-bar-green" x="210" y="72" width="145.2" height="9"/>
  <text class="arch-chart-val" x="361" y="80">8.7 ms (150x vs Ref)</text>
  <text class="arch-chart-label" x="14" y="116">vm-dispatch (fib + loop)</text>
  <rect class="arch-chart-bar-muted" x="210" y="96" width="430.1" height="9"/>
  <text class="arch-chart-tick" x="646" y="104">608.1 ms</text>
  <rect class="arch-bar-violet" x="210" y="108" width="218.1" height="9"/>
  <text class="arch-chart-val" x="434" y="116">25.8 ms (23.6x)</text>
  <rect class="arch-bar-green" x="210" y="120" width="253.6" height="9"/>
  <text class="arch-chart-tick" x="469" y="128">43.8 ms (Cranelift compile)</text>
  <text class="arch-chart-label" x="14" y="164">validation (10k checks)</text>
  <rect class="arch-chart-bar-muted" x="210" y="144" width="400.2" height="9"/>
  <text class="arch-chart-tick" x="616" y="152">389.5 ms</text>
  <rect class="arch-bar-violet" x="210" y="156" width="166.7" height="9"/>
  <text class="arch-chart-val" x="383" y="164">12.0 ms (32.4x)</text>
  <rect class="arch-bar-green" x="210" y="168" width="230.2" height="9"/>
  <text class="arch-chart-tick" x="446" y="176">30.9 ms (10,009 regions)</text>
  <text class="arch-chart-label" x="14" y="212">mtl (1k monad plans)</text>
  <rect class="arch-chart-bar-muted" x="210" y="192" width="449.7" height="9"/>
  <text class="arch-chart-tick" x="666" y="200">814.5 ms</text>
  <rect class="arch-bar-violet" x="210" y="204" width="341.2" height="9"/>
  <text class="arch-chart-val" x="557" y="212">161.7 ms (5.0x)</text>
  <rect class="arch-bar-green" x="210" y="216" width="365.6" height="9"/>
  <text class="arch-chart-tick" x="582" y="224">232.6 ms (74x fewer allocs)</text>
  <text class="arch-chart-tick" x="200" y="256">1 ms</text>
  <text class="arch-chart-tick" x="352" y="256">10 ms</text>
  <text class="arch-chart-tick" x="503" y="256">100 ms</text>
  <text class="arch-chart-tick" x="655" y="256">1000 ms</text>
  <text class="arch-chart-sublabel" x="210" y="274">Log10 scale · median process wall time (AMD Ryzen 9 9950X3D, flick-vm 1e16defed, 2026-12-16)</text>
</svg>
</div>
<figcaption><b>Reference versus Engine interpreter versus Engine native code on tracked VM workloads (<code>vm/bench/perf/</code>).</b> On <code>numeric</code>, an eligible <code>IntLoopPlan</code> executes 1,000,000 iterations in 8.7 ms (189 bytecode dispatches, 150× faster than Reference). On short runs (12–162 ms), one-time eager Cranelift compilation and per-call region marshaling still exceed interpreter time even when native regions cut allocations 74× (<code>mtl</code>: 13,626 vs 1,003,260 heap allocations).</figcaption>
</figure>

## Comparison with other runtimes

Each production and research runtime makes a different bet across tiering,
memory reclamation, live code replacement, formalization, and browser
deployment.

| Runtime | Execution and tiers | Memory management | Hot code loading and images | Formal guarantees | Browser support |
| - | - | - | - | - | - |
| **Flick VM** | Reference AST/CFG oracle + Engine register bytecode (`FlatVal`/`FlatHeap`) + core Wasm native loops/regions (Cranelift natively, host Wasm in browsers) with zero-leak bailout | Deterministic Perceus `dup`/`drop` RC, FBIP `Reuse`, C0–C6 LIFO scopes and arenas, zero-leak `finish` check (no tracing GC) | `.fvm` (`FLKM`) cold/warm heap images; live `VmSession` hot swap with `SchemeSubsumes`, two-version frames, and atomic pure `Old -> New` `Ref` migrations | Lean 4 mechanizes abstract core, regions, `MemoryMachine`, base bytecode + 11 passes, `FlatHeap`, and `HotSwap` (models only; Rust VM checked differentially) | First-class `flick-vm-wasm` (`wasm32`, zero OS/Cranelift deps), cooperative fuel-sliced `step()`, host `WebAssembly` native regions |
| **BEAM** (Erlang/Elixir) | Register bytecode interpreter + BEAMAsm direct-threaded native JIT (x86_64/arm64, no speculative deopt) with preemptive reduction scheduling | Per-process generational copying GC + ref-counted off-heap binaries; no global stop-the-world pause | Two-version per-module hot code loading (`current` / `old`), process-level `code_change`, ETS/Mnesia (no whole-heap binary images) | No mechanized proof of BEAM; concurrency/distribution tested via Concuerror, QuickCheck, and TLA+ models | No official browser BEAM; separate community subsets (AtomVM on Wasm, Lumen/Firefly) |
| **JVM** (HotSpot / GraalVM) | Stack bytecode interpreter + tiered JIT (C1 template / C2 or Graal optimizing) with speculative guards and OSR/deoptimization | Generational, concurrent, low-pause tracing GCs (G1, ZGC, Shenandoah); Valhalla adds value classes | ClassLoaders, JVMTI `RedefineClasses` (method bodies only), CRaC / Leyden CDS caches (no typed state migration) | Formal JVMS specification and academic subsets (Jinja, CakeML/JVM studies); production HotSpot C++ is unproved | No official browser JVM; external AOT/Wasm ports (TeaVM, CheerpJ, GraalVM WasmGC experiments) |
| **CLR** (.NET) | Stack IL + tiered RyuJIT (QuickJIT -> optimizing JIT with PGO and OSR) plus NativeAOT | Generational concurrent tracing GC (Gen 0/1/2 + LOH/POH) with unboxed `struct` value types and `Span<T>` | `AssemblyLoadContext` unloadable assemblies, Edit-and-Continue / Hot Reload (dev), ReadyToRun images (no typed live-heap migration) | ECMA-335 standard; production CoreCLR runtime and JIT are tested rather than mechanized | Official Blazor WebAssembly (Mono Wasm interpreter + optional Wasm AOT) |
| **GHC** (Haskell) | STG abstract machine compiled AOT to native code (NCG / LLVM), plus bytecode interpreter (`GHCi`) for interactive/TH evaluation | Generational parallel copying/non-moving tracing GC tuned for high thunk/closure allocation rates | `GHCi` `:reload` and dynamic plugins; no production two-version live-state hot swap or warm heap images | Core (`System FC`) has extensive mechanized theory; production GHC RTS and STG codegen are unproved | Official GHC `wasm32-wasi` backend (native Wasm compilation, not a live hot-swapping VM) |
| **OCaml 5** | Stack bytecode VM (`ocamlrun`, portable) + AOT native compiler (`ocamlopt`, no runtime JIT) | Multicore domain-local minor heap + concurrent mark-and-sweep major GC | `Dynlink` dynamic module loading (no two-version replacement or typed state migration); `Marshal` value serialization | Mechanized subsets (CakeML, MetaOCaml/OxCaml studies); production OCaml 5 compiler and GC are tested/audited | Mature `js_of_ocaml` and `wasm_of_ocaml` (WasmGC) compilation from bytecode |
| **Lean 4** | Compiles Lean to C (`lean` -> native binary) plus a bytecode interpreter for tactics and `#eval` | Reference counting with Perceus-style FBIP reuse and borrowed-parameter inference (no tracing GC) | Dynamic shared libraries for Lake/tactics; `.olean` compiled environment snapshots (no live two-version process hot swap) | Trusted proof-checking kernel verifies user theorems; Lean 4's compiler, C runtime, and RC optimizer are not self-verified | Community Emscripten/Wasm builds for web editors (`lean4web`) |
| **Koka** | Compiles AOT via Perceus RC + evidence-passing algebraic effects to C (and JS) — no standalone tiered VM | Pioneered Perceus exact reference counting and FBIP in-place constructor reuse with zero tracing GC | Ahead-of-time native/JS builds; no `.fvm`-style warm heap images or live hot swap | Published formal papers and mechanized Perceus/effect calculi; C codegen and runtime are tested | Official JavaScript backend and C-to-Wasm toolchain builds |

### Key design trade-offs

1. **Execution and tiers:** HotSpot and RyuJIT achieve peak throughput close to
   C/Rust through mature speculative JIT compilers, and GHC/OCaml/Lean/Koka
   compile AOT straight to machine code. Flick's Engine occupies a narrower,
   embedded-friendly middle ground: verified register bytecode with a small
   pure-Rust WebAssembly emitter that runs on Cranelift natively and on the
   browser's own WebAssembly engine with zero C++ JIT dependencies. Its
   interpreter (`16.5 ns/instr` corpus slope, `5.2 ns/instr` pure dispatch)
   still trails Lua and V8 on stateful benchmarks, and expanding native
   coverage past pure regions is active work under `#1805`.
2. **Memory management:** Like Lean 4 and Koka, Flick uses Perceus reference
   counting and FBIP in-place reuse rather than a tracing collector, adding
   scoped C0–C6 arenas for deterministic cleanup without stop-the-world pauses.
   Reference-counting overhead on shared graphs is higher than a generational
   bump allocator (as seen in `render-keyed-diff`), whereas peak RSS stays low
   and teardown deterministically verifies zero live objects.
3. **Hot code loading and images:** BEAM's two-version module loading is the
   industry benchmark for zero-downtime live upgrades, relying on dynamic
   typing and per-process message boundaries. Flick adapts two-version frame
   execution to a statically typed, effect-tracked language by gating swaps on
   polymorphic `SchemeSubsumes`, running pure `Old -> New` `Ref` migrations
   atomically with rollback, and persisting cold or warm live heaps as `.fvm`
   images (see [Hot-reloading an HTTP server on the VM](../hot-reload-http/)).
4. **Formal guarantees:** Unlike runtimes whose semantics live only in prose
   specifications or C/C++ implementations, Flick maintains a mechanized Lean 4
   model spanning types, regions, memory-IR execution, base bytecode
   translation, eleven preparation passes, `FlatHeap` refinement, and hot swap,
   coupled to the Rust VM via `just model-certs` and differential suites. The
   boundary stays explicit: the proofs establish model soundness, not verified
   extraction of the Rust binary.
5. **Browser support:** Because `flick-vm-core`, `flick-vm-stdlib`,
   `flick-vm-kernel`, `flick-vm-reference`, and `flick-vm-engine` forbid
   `unsafe` and exclude OS crates on `wasm32`, `flick-vm-wasm` runs the same
   Reference and Engine tiers — including browser `WebAssembly` native regions
   and cooperative fuel-sliced `step()` execution — directly in web workers.

## Choosing a tier and flags

Use the Engine with native code by default; switch flags only when profiling
bytecode, isolating native-region behavior, or running the formal oracle.

| Situation | Flags / manifest | Why |
| - | - | - |
| Production CLI runs, HTTP servers, `.fvm` images, Quickbins (`--exe`), CI test suites | `--vm-tier engine` (default, `--native on` where built) | Runs verified flat register bytecode (`FlatVal`/`FlatHeap`) plus Cranelift/WebAssembly native loops and pure regions with automatic zero-leak bailout and adaptive backoff. |
| Measuring per-instruction bytecode cost, profiling interpreter hotspots, isolating native-region differences, or hosts built without `native-regions` | `--vm-tier engine --native off` | Runs the exact same verified Engine bytecode and `FlatHeap` without eager Cranelift compilation or native region dispatch; pairs cleanly with `--stats-json` and `just profile-vm`. |
| Interactive REPL, differential debugging, checking exact `reference::Heap` slot/handle counts, or inspecting Lean rule traces | `--vm-tier reference` | Executes `flick_ir::memory::Program` directly on `reference::Heap` with 1:1 Lean `MemoryMachine` rules. Default (and only supported tier) for `flick repl`. |

### Exact CLI commands and manifest configuration

```sh
# Default: Engine with native code enabled
flick run --target vm
flick test --target vm
flick build --target vm --exe

# Engine bytecode interpreter only (no Cranelift/Wasm native regions)
flick run --target vm --vm-tier engine --native off
flick test --target vm --vm-tier engine --native off
flick build --target vm --tier engine --native off

# Reference tier (AST/CFG executable specification; default for flick repl)
flick run --target vm --vm-tier reference
flick test --target vm --vm-tier reference
flick repl --vm-tier reference

# Standalone flick-vm runtime with deterministic counters
flick-vm run --vm-tier engine --native off --stats-json - dist/main.fvm
flick-vm run --vm-tier engine --native on --stats-json - dist/main.fvm
flick-vm run --vm-tier reference --stats-json - dist/main.fvm

# Sampling CPU profile on Linux (profiling profile with frame pointers)
just profile-vm dist/main.fvm engine off
```

Persist the default in `flick.toml` under `[target.vm]` (CLI flags always
override manifest values):

```toml
[build]
target = "vm"
environment = "vm/native"

[target.vm]
tier = "engine"   # "engine" (default) or "reference"
native = true     # true (default with native-regions) or false; ignored by Reference
```

Legacy numeric tier names (`0`, `tier0`, `1`, `tier1`, `2`, `tier2`) are
rejected with `FLICK-P058`, which prints the exact replacement (`reference`,
`engine --native off`, or `engine`).

## Related pages

- [Virtual machine reference](../../reference/vm/#execution-tiers) — full CLI
  matrix, Cargo features, workspace crate boundaries, `.fvm` binary format,
  sandbox limits, embedding APIs, and guarantee table.
- [Hot-reloading an HTTP server on the VM](../hot-reload-http/) — end-to-end
  walkthrough of `--attach`, `:redef`, `:migrate`, and warm `.fvm` images.
- [Implementation decisions](../../contributing/implementation-decisions/#ownership-ir-virtual-machine-and-verification) — compiler-wide layering, Perceus lowering, and verification boundaries.
- [REPL reference](../../reference/repl/) — interactive `:bc` bytecode
  inspection, `:alloc`, `:time`, `:redef`, and debugger commands.
- [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md)
  and
  [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md) — formal contracts for VM tiers, hot swap, `.fvm` images, and Phase M ownership.
