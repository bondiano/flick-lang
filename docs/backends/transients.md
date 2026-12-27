# Bounded Transient Collection Sessions on VM and LLVM (`#2563`)

Flick reuses bounded edit-token transient collection sessions across both the
VM (`Reference` and `Engine` tiers) and the `flick/native` LLVM backend
(`x86_64` and freestanding core `wasm32`) while keeping the public persistent
collection APIs (`HashMap`, `HashSet`, `Trie`, `HashRing`) and immutable value
semantics completely unchanged.

## Shared Architecture

Transient eligibility and IR materialization share one core contract in
`flick-backend-support`, with zero new VM bytecode opcodes and zero portable
wire-format changes:

1. **Shared eligibility and IR materialization (`flick-backend-support/src/opt/transient/`):**
   - Reuses the dead-version linearity and non-escape contract specified in
     [docs/formal/transients.md](../formal/transients.md) and proven in
     `formal/Formal/Equiv/Transient.lean` (`MultiUse`, `CapturedByClosure`,
     `StoredInData`, `CrossesFiber`, `UnknownCall`, `EscapesHandle`,
     `MixedCollection`, `TooShort`, `DisabledByTarget`).
   - Materializes approved chains (`List.fold_left`, `List.fold_right`,
     self-tail-recursive accumulator loops, uncaptured `let mut` loops/chains,
     single-use `let` chains, and nested update pipelines) into explicit
     `$transient` session markers (`BeginSession`, `InsertMut`, `RemoveMut`,
     `ModifyMut`, `AddMut`, `FreezeSession`, `AbortSession`) via
     `materialize_expr` / `materialize_module` (source IR, consumed by VM
     Perceus lowering) and `materialize_specialized_transients`
     (`flick-backend-support/src/specialize/transient/`, post-specialization
     `SpecExpr` IR, consumed by `flick/native` before closure
     defunctionalization).
   - Target capability flags (`TransientCaps::ALL_VM`, `TransientCaps::ALL_NATIVE`,
     `TransientCaps::ALL_GO`, `TransientCaps::NONE`) gate all four collection
     families explicitly.

2. **VM Reference and Engine execution (`flick-ir/`, `vm/core/`, `vm/stdlib/`, `vm/engine/`, `flick-core/src/opt/perceus/`):**
   - `flick-core/src/opt/perceus/source/transient_sessions.rs` invokes
     `materialize_expr` with `TransientCaps::ALL_VM` immediately after list
     fusion and synthesizes `$transient.*` globals onto `HamtIntrinsic` session
     ops (`SessionBegin`..`HashRingSessionAbort`), keeping `opt_unit_memo`
     pure-only (`HamtIntrinsic::is_pure_persistent`).
   - Every `HamtLeaf` and `HamtBranch` in both `Heap` and `FlatHeap` carries an
     `edit_token: u64` (`0` = persistent/frozen, `> 0` = active private
     session). Inside a session, in-place mutation occurs **only** when
     `rc == 1 && node.edit_token == session.token`. Any shared node (`rc > 1`
     or mismatched token) is copied with `session.token` before editing.
   - `Trie` sessions (`transient_trie*.rs`, `flat_transient_trie*.rs`) clone
     original `Trie.Node.Node` nodes lazily on first write into session-private
     `TrieSessNode` buffers, mutating privately owned nodes in place and
     materializing immutable `Trie.Trie.Trie` records on `Freeze`.
   - `HashRing` sessions (`transient_ring.rs`, `flat_transient_ring.rs`) batch
     weighted `add` and `remove` updates in place and compute/sort virtual ring
     points once on `Freeze`, matching persistent `HashRing.fl` bit-for-bit.
   - `Stats` and `RunStats` record `transient_sessions_entered`,
     `transient_in_place_edits`, and `transient_copied_nodes`.

3. **Freestanding C99 runtime and LLVM native lowering (`backends/native/`):**
   - Freestanding C99 (`-std=c99 -Wall -Wextra -Werror -Wpedantic`, zero
     libc/malloc/OS calls, `0` Wasm imports) implementations in
     `backends/native/runtime/include/flick_native_collections.h` and
     `backends/native/runtime/src/collections{,_common,_trie,_hashring}.c`:
     - `flick_hamt_t` / `flick_hamt_transient_t`: 32-way HAMT (`HashMap` and
       `HashSet`) with per-node `uint64_t edit_token`. Transient branches
       pre-size to 32 slots and transient leaves to 2 slots so in-session
       growth and bit-0 hash collisions edit in place without path-copying.
     - `flick_trie_t` / `flick_trie_transient_t`: UTF-16 ternary search tree
       with blank-key handling, pruning on remove, and per-node `edit_token`.
     - `flick_hashring_t` / `flick_hashring_transient_t`: deferred point
       generation with freestanding in-place heapsort on `flick_hashring_freeze`.
     - `flick_coll_stats()` / `flick_coll_stats_reset()` exposing
       `sessions_entered`, `in_place_edits`, `copied_nodes`, `live_nodes`, and
       `bytes_allocated`.
   - Portable scalar-ABI `*_raw` wrappers (`ptr`, `i32`, `i64`, `double`) avoid
     struct-by-value ABI mismatches across `x86_64` and freestanding `wasm32`.
   - `RuntimeUsage::mark_collections()` pulls in the `collections*.c` slice only
     for modules that lower collection operations (pure scalar/unboxed programs
     still emit zero runtime slices). `no_alloc.rs` lists all allocating
     collection entry points so `@no_alloc` verification stays sound.

## Safety and Unwind Guarantees

| Hazard | Enforcement (VM + LLVM) |
| --- | --- |
| Retained midpoint snapshot | Snapshot nodes have `rc > 1` and/or prior `edit_token != active_token`; first write copies the path with the new token while subsequent writes edit the private copy in place. |
| Nested record / tuple alias | Static `StoredInData` declines session spanning the alias; runtime `rc > 1` + `edit_token` double-checks node ownership even across dynamic sharing. |
| Escaping closure capture | Static `CapturedByClosure` declines session spanning capture; captured snapshots remain immutable. |
| Use after `freeze` / `abort` | `freeze` and `abort` zero `handle.token` and set `frozen = 1` / `active = false` in O(1); subsequent transient calls safely refuse (`false` / `NULL` in C99; typed fault in VM). |
| Mid-session failure / CPS abort | Perceus block exit, exception unwinding (`Fail.fail`), CPS frame drop (`flick_cps_frame_drop`), and VM `OutOfFuel` / `HeapMemory` teardown invoke the session drop callback (`flick_*_abort` / `TransientSession` drop), releasing all private nodes with zero leaks and zero double-releases while leaving the starting collection intact. |

## Measured Impact

All measurements below were collected in `--release` (`-O2` for LLVM `opt`,
`llc`, and `clang`) on `x86_64-unknown-linux-gnu`.

### LLVM Native (`-O2`)

Harness: `cargo test -p flick-backend-native --release measure_native_transients_before_after -- --ignored --nocapture`
(5 iterations of `bench_map(10_000)` with a retained midpoint snapshot plus
200 overwrites and 200 removes, and `bench_all_colls(2_000)` covering
`HashSet`, `Trie`, and `HashRing`; ~62,000 collection updates total):

| Metric | Persistent (`with_transients(false)`) | Transient (`with_transients(true)`) | Delta |
| --- | ---: | ---: | ---: |
| Execution time (5 reps) | `18.932 ms` | `3.571 ms` | **5.30x faster** |
| Collection bytes allocated | `44,149,360 B` (`~712 B/upd`) | `5,477,440 B` (`~88 B/upd`) | **8.06x less** |
| Sessions entered | `0` | `25` | `5/rep` |
| In-place edits | `0` | `62,010` | `96.6%` of writes |
| COW copied nodes | `0` (all fresh path copies) | `2,165` (first-write off snapshot) | `3.4%` of writes |
| Peak live RC allocations | `6,398` | `6,393` | `-0.1%` |
| Post-run live allocations / nodes | `0 / 0` | `0 / 0` | Zero leaks |
| Codegen + pass time (`emit_with_options`) | `632 us` | `2,026 us` | `+1.39 ms` |

Freestanding `wasm32-unknown-unknown` collections runtime probe
(`node backends/native/runtime/tests/run.mjs`): **`9,819 B` `.wasm`, `0` Wasm imports**.

### VM Engine (`--release`)

Harness: `cargo test -p flick-vm --release --test transients measure_vm_transients_before_after -- --ignored --nocapture`:

| Workload | Mode | Time (ms) | Allocations | Sessions | In-place | Copied | Dispatches | Peak live obj | Post-run live |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `map_loop_overwrite_remove(4000)` | Off | `13.51` | `41,901` | `0` | `0` | `0` | `168,074` | `5,069` | `0` |
| `map_loop_overwrite_remove(4000)` | On | **`5.02`** (`2.69x`) | **`7,073`** (`5.92x`) | `1` | `7,998` | `0` | `138,080` | `5,064` | `0` |
| `trie_fold_ops(800)` | Off | `34.37` | `103,702` | `0` | `0` | `0` | `966,104` | `6,172` | `0` |
| `trie_fold_ops(800)` | On | **`5.07`** (`6.78x`) | **`16,285`** (`6.37x`) | `2` | `1,200` | `952` | **`44,440`** (`21.7x`) | `6,131` | `0` |
| `ring_fold_ops(40)` | Off | `66.86` | `95,100` | `0` | `0` | `0` | `2,099,955` | `950` | `0` |
| `ring_fold_ops(40)` | On | **`1.63`** (`41.0x`) | **`3,844`** (`24.7x`) | `2` | `60` | `0` | **`15,402`** (`136x`) | `2,945` | `0` |
| `map_fold_build(10000)` | Off | `4.96` | `11,070` | `0` | `0` | `0` | `90,062` | `11,064` | `0` |
| `map_fold_build(10000)` | On | `5.50` | `11,073` | `1` | `9,998` | `0` | `120,073` | `11,066` | `0` |
| `set_fold_build(8000)` | Off | `3.92` | `5,066` | `0` | `0` | `0` | `72,121` | `5,063` | `0` |
| `set_fold_build(8000)` | On | `3.93` | `5,092` | `2` | `4,007` | `21` | `96,174` | `5,068` | `0` |

Notes on VM results:
- On `map_fold_build` and `set_fold_build`, persistent `HashMap.insert` /
  `HashSet.insert` already achieve the 1-node-per-distinct-key allocation floor
  via Perceus `rc == 1` reuse inside `List.fold_left`; transient sessions match
  that floor while enforcing explicit edit-token boundaries.
- On `let mut` loops (`map_loop_overwrite_remove`) where the mutable variable
  slot keeps the previous collection at `rc == 2` across the RHS, and on
  pure-Flick `Trie` and `HashRing` pipelines, transient sessions cut allocations
  by **5.9x–24.7x** and execution time by **2.7x–41.0x**.
- Warm Perceus + transient materialization time adds `~6–11 ms` (`~5–9%`) over
  full stdlib lowering (`~125 ms -> ~136 ms`).

## Verification

- `node backends/native/runtime/tests/run.mjs` (C99 `-O0`/`-O2` + freestanding `wasm32` 0-import probe)
- `cargo test -p flick-backend-support transient`
- `cargo test -p flick-backend-native`
- `cargo test -p flick-vm-stdlib`
- `cargo test -p flick-vm --test transients --test hamt_collections --test lean_rules_coverage --test c_ffi_safety`
- `just update-component native && just check-component native`
- `just conformance-native`
