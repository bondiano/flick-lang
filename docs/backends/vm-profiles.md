# Versioned VM-Guided AOT Profiles (`#2565`)

This document specifies Flick's versioned, privacy-safe VM execution profile
format (`flick.vm-profile` v1), its opt-in collection, inspection, usage, and
removal workflow, its relationship to native LLVM instrumentation PGO, and
reproducible four-condition verification measurements.

## Design contract and guarantees

VM profiles transfer workload observations from an explicit VM run into a later
AOT compilation so fixed optimization budgets are spent on hot definitions and
hot branches first:

- **Explicit opt-in only:** Normal `flick build` invocations never consult a
  prior REPL session, test run, or stray `.vmprof` file on disk. Profile data
  enters a build only when `--vm-profile <path>` (for VM feedback) or
  `--pgo-profile <path>` (for native LLVM instrumentation PGO) is passed.
- **Content-addressed cache keys:** Both `--vm-profile` and `--pgo-profile` are
  declared as `ValueKind::Path` backend options. The host attaches the file as
  an `InputKind::Resource` (`resource/vm-profile/<rel>` or
  `resource/pgo-profile/<rel>`) carrying its SHA-256 digest, so identical
  declared inputs produce reproducible builds and cache hits while any profile
  edit invalidates affected build steps deterministically.
- **Advisory-only soundness:** A profile observation never supplies proof of
  purity, numeric bounds, representation, ownership, or absence of effect
  suspension. Every branch, pattern test, guard, and boxed fallback path
  remains sound under stale, reversed, or adversarial profiles.
- **Distinct from native LLVM PGO:** `--vm-profile` consumes portable
  `flick.vm-profile` v1 CBOR (valid across `native/linux-x86_64` and
  `native/wasm32`), prioritizes specialization and IR inlining before LLVM
  lowering, and emits LLVM `!prof` metadata plus `hot`/`cold` attributes.
  `--pgo-profile` consumes LLVM `.profdata` produced by `llvm-profdata merge`
  and forwards `-fprofile-instr-use` to Clang/LLVM for native ELF builds.

## Schema and privacy invariants (`flick-ir/src/vm_profile.rs`)

Profiles are encoded in deterministic canonical CBOR (with a structured JSON
inspection view) under schema `"flick.vm-profile"`, `schema_version = 1`.

### Header

- `schema`: `"flick.vm-profile"`, `schema_version`: `1`.
- `ir_version` and `compiler_version`: compatibility stamps checked at load time.
- `target_assumptions`: `{ pointer_bits, vm_tier, release_ir }`.
- `training_provenance`: `{ label, entry_module, entry_name }`. The label is
  sanitized (`sanitize_provenance_label`) to reject path separators, drive
  prefixes, `~`, `..`, control characters, and values over 128 ASCII bytes;
  private filesystem paths never enter a profile.
- `coverage_gaps`:
  - `bypassed_functions`: sorted list of `(module, name, native_entries, reason)`
    where VM native-region or native-loop acceleration bypassed interpreter
    counters.
  - `total_native_region_entries` and `total_interpreted_dispatches`.
  - `sampling_overhead_bps`: deterministic basis-point share of interpreted
    dispatches touching profile counters.

### Per-function entries

Entries are sorted canonically by `ProfileIdentity { module, name, ordinal, body_hash }`,
where `body_hash` is a 64-hex SHA-256 digest of the canonical typed IR body
computed **before** VM-specific rewrites (including built-in stdlib modules).
Each `FunctionProfile` stores aggregate counts only — zero raw application
values, payloads, strings, or file paths:

- `call_count`: total calls to the definition.
- `branch_counts`: `site -> { taken, not_taken }`.
- `closure_targets`: `site -> { "Module.callee" -> count }` for indirect calls.
- `adt_case_counts`: `site -> { arm_or_tag -> count }` for ADT matches.
- `alloc_count` and `suspend_count`: heap allocations and effect suspensions.
- `collection_size_buckets`: 5-bucket length histogram
  `["0", "1..=8", "9..=64", "65..=512", "513+"]`.

### Validation and safe fallback

`VmProfile::validate_cbor_against_program` (wrapped by `CodegenProfile`)
computes the canonical SHA-256 digest and classifies every header and entry
with a `ProfileDiagnosticKind`:

- `Matched`: schema, IR version, and `body_hash` agree; hints apply.
- `StaleBodyHash`: source or body changed since training; entry is rejected and
  that function falls back to the ordinary heuristic (`HotnessTier::Normal`).
- `IncompatibleSchema`, `AmbiguousIdentity`, `CorruptPayload`,
  `UnmatchedFunction`: rejected entries never abort compilation; `flick/native`
  emits `Severity::Note` diagnostics, records counts in `exports.json`
  (`vm_profile`), and falls back cleanly.

## Workflow: collect, inspect, use, and remove

### 1. Collect a VM profile

Profile recording is disabled by default with zero runtime overhead when off.
Use `--native off` for full interpreter counter coverage (or `--native on` to
let VM native regions run while recording explicit `coverage_gaps`):

```sh
flick run --target vm --native off \
  --record-profile profiles/train.vmprof \
  --profile-label train-fast-96pct
```

During recording only, VM preparation disables `defunc_closures`, `short_apply`,
and `shared_tail_resume` so indirect closure targets and effect suspensions
remain observable without altering execution semantics.

### 2. Inspect a profile

Decode the CBOR artifact as JSON together with its canonical SHA-256 digest:

```sh
flick inspect profiles/train.vmprof --emit vm-profile
```

### 3. Build with a VM profile

Pass `--vm-profile <path>` explicitly to `flick build --target native`:

```sh
flick build --target native --profile release \
  --vm-profile profiles/train.vmprof \
  --out-dir dist-vmprof
```

Inspect `dist-vmprof/exports.json` under `"vm_profile"` to verify
`digest_sha256`, `matched_functions`, and `stale_entries`.

### 4. Compare with native LLVM instrumentation PGO (`--pgo-profile`)

Native ELF instrumentation PGO remains a separate workflow using `clang
-fprofile-instr-generate` and `llvm-profdata merge` (registered in
`[tools] "flick/native"`):

```sh
llvm-profdata merge -output profiles/native.profdata default.profraw
flick build --target native --profile release \
  --pgo-profile profiles/native.profdata \
  --out-dir dist-pgo
```

`--vm-profile` works across both `native/linux-x86_64` and `native/wasm32`
without an instrumented native training build; `--pgo-profile` applies Clang
`-fprofile-instr-use` to native ELF runtime compilation and linking.

### 5. Remove a profile

Omit `--vm-profile` from `flick build` (and delete `profiles/train.vmprof` if
no longer needed). Because builds never consult stray files on disk, omitting
the flag immediately restores the deterministic no-profile baseline.

## Prioritized specialization, inlining, and LLVM lowering

1. **Prioritized specialization (`flick-backend-support/src/specialize/`):**
   When a validated profile is supplied, `Specializer` replaces FIFO `VecDeque`
   scheduling with a deterministic `BinaryHeap` keyed by
   `(hotness_score, Reverse(fifo_seq))`. When `max_instances` is reached under
   a fixed budget, hot polymorphic calls specialize into unboxed definitions
   first while cold calls gracefully lower to `DefMode::Fallback(FallbackReason::ProfileBudgetFallback)`
   (uniform boxed `ptr` ABI marked `cold`) instead of starving hot calls.
   Without a profile, exact FIFO order is preserved.
2. **Profile-weighted IR inlining (`flick-backend-support/src/opt/cost/profile.rs`):**
   `ProfileInlineCost` prioritizes high-call-count callers and callees via
   `item_visitation_order` and bounded call-count savings bonuses inside a fixed
   `InlineBudget` (`max_module_growth`), leaving zero-call functions uninlined.
3. **LLVM `!prof` metadata and placement (`backends/native/src/codegen/pgo.rs`):**
   Matched functions emit `!"function_entry_count"`, conditional `br i1` and
   ADT pattern tests emit scaled `!"branch_weights"`, mutual tail-call SCC
   trampoline `switch`es emit member entry weights, and functions receive `hot`
   or `cold` LLVM attributes. DWARF debug metadata node IDs offset cleanly past
   `!prof` nodes so `--profile debug --vm-profile` verifies cleanly under
   `opt -passes=verify`.

## Empirical verification and measurements

Recorded on `2026-12-27` (`x86_64-unknown-linux-gnu`, Linux, pinned LLVM/Clang
`23.1.3` from `devShells.llvm`, `target/debug/flick` invoking the pinned
`flick/native@0.5.0` Wasm component).

### Workload design (independent training vs evaluation)

- **Training input (VM):** `run_workload 5000 0` (5,000 iterations, 96% `Fast`
  ADT path, 4% `Slow`, 0% `Rare`/`cold_recovery`). Reversed training uses
  `run_workload 5000 1` (96% `Slow`).
- **Evaluation input (native):** `run_workload 8000000 0` (8,000,000 iterations,
  independent iteration count; expected output `243833318`).
- **Edited stale evaluation input:** edits `eval_op`'s `Fast` arm (`n * 3 + 2`)
  and adds a new ADT case `Extra Int` (expected output `251513318`).
- **Timing & memory:** 2 warmups + 11 timed runs per native binary; true binary
  Peak RSS measured with GNU `time -f "%M"` (independent of runner process).

### Four-condition matrix and native PGO comparison

| Condition | Build median | `module.ll` | ELF size | Eval median (min–max) | Exec Peak RSS | Matched / Stale | Output | Reproducible |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| **C1: No profile** (with stray `.vmprof` on disk) | 687.2 ms | 14,950 B | 38,960 B | 19.24 ms (18.82–19.76) | 1,280 KiB | — | `243833318` | Byte-identical IR & ELF; 0 `!prof` leaked |
| **C2: Matching VM profile** (`6,720 B` CBOR, 28 entries) | 859.4 ms | 15,272 B | 38,960 B | 19.20 ms (18.86–22.94) | 1,280 KiB | 15 / 0 | `243833318` | Byte-identical IR & ELF; `!prof` emitted |
| **C3: Stale VM profile** (edited `eval_op` + `Extra` case) | 1,271.1 ms (base 1,044.9 ms) | — | 38,960 B | 19.03 ms (base 18.98 ms) | 1,280 KiB | 14 / 1 | `251513318` | Rejected edited `eval_op`, matched edited baseline |
| **C4: Reversed VM profile** (trained 96% `Slow`, eval 96% `Fast`) | 804.5 ms | — | 38,960 B | 19.13 ms (18.91–19.48) | 1,280 KiB | 15 / 0 | `243833318` | Identical result & effect semantics |
| **C5: Native LLVM PGO** (`8,760 B` `.profdata`, `-fprofile-instr-use`) | 672.6 ms (+346.2 ms train/merge) | — | 33,088 B | 19.92 ms (19.75–20.52) | 1,280 KiB | — | `243833318` | Identical result |

Cold startup (1-iteration binary, 15 runs): **1.33 ms** baseline vs **1.17 ms**
VM-profiled (within noise / small hot-section win). Build Peak RSS (`target/debug/flick`
+ Wasmtime component + LLVM): `274,124 KiB` (release baseline) vs `274,864 KiB`
(release + `--vm-profile`, `+0.3%`) vs `281,444 KiB` (debug).

### VM recording overhead and coverage gaps (5 runs, 5,000-iter train)

| VM invocation | Median wall time | Peak RSS | Interpreted dispatches | Native entries (bypassed functions) | `sampling_overhead_bps` |
| --- | ---: | ---: | ---: | --- | ---: |
| `--native off` (no recording) | 431.0 ms | 195,064 KiB | — | — | 0 (disabled) |
| `--native off --record-profile` | 1,002.7 ms | 196,464 KiB | 125,986 | 0 (`[]`) | 2,801 (28.01%) |
| `--native on --record-profile` | 986.6 ms | 211,904 KiB | 169 | 2 (`Int.to_string`, `Main.run_workload`) | 5,147 (51.47%) |

Recording is strictly opt-in: disabling `--record-profile` pays zero
instrumentation cost. Enabling `--native on` during recording exposes exact
bypass gaps (`Main.run_workload` and `Int.to_string` entered VM native regions),
confirming why `--native off` is the recommended collection mode for full
branch/ADT coverage.

### Fixed optimization budget and build-time vs runtime target

1. **Fixed optimization work / code growth (`tests_vm_profile.rs` & `opt/cost/profile.rs`):**
   - **Specialization cap (`max_instances = 3`):** Listing `cold_poly_caller`
     before `hot_poly_caller`, a matching profile promotes the hot `Int`
     instantiation of `poly_id` into an unboxed `i32` function while demoting
     the cold `String` call to a `cold` boxed `ptr` fallback
     (`@flick_fn_Matrix_2e_poly_id_24_boxed`), verified natively (`123,4`).
   - **Inlining growth cap (`max_module_growth = 18`):** Listing `cold_caller`
     before `hot_caller`, `ProfileInlineCost` spends the fixed 18-node growth
     budget exclusively on inlining `hot_work` into `hot_caller` while leaving
     `cold_work` uninlined (0 speculative inlines under `NoInlineCost`).
2. **Build time at a fixed runtime target (~18–19 ms on 8M iterations):**
   - Debug (`-O0`) builds in `661.1 ms` (`50,160 B` ELF) but runs in `42.38 ms`
     (misses the `< 20 ms` target by `2.3×`).
   - Release (`-O2`) baseline meets the runtime target (`18.28–19.24 ms`) in
     `660.5–687.2 ms` with zero training step.
   - Release + `--vm-profile` meets the target (`18.19–19.20 ms`) with
     `791.9–859.4 ms` build time (`+131–172 ms` for profile validation,
     resource hashing, and `!prof` emission) plus a `~1,003 ms` one-time VM
     recording step that is reusable across edits to unrelated functions and
     portable to `wasm32`.
   - Release + native `--pgo-profile` meets the target (`19.92 ms`) with
     `672.6 ms` build time plus `346.2 ms` for native instrumented compile, run,
     and `llvm-profdata merge`, shrinking the linked ELF to `33,088 B`
     (`-15.1%`) by optimizing the C99 runtime alongside the Flick module.

### Honest wins, losses, and trade-offs

- **Wins:**
  - Deterministic budget allocation: under tight specialization and inlining
    caps, hot polymorphic calls stay unboxed and hot callers get inlined first
    regardless of module source order.
  - Portable, privacy-safe feedback: `6.7 KiB` deterministic CBOR works for
    both `linux-x86_64` and `wasm32` without native instrumentation binaries,
    and rejects stale edited functions (`StaleBodyHash`) per-function without
    invalidating unchanged functions.
  - Zero regression when unused: baseline builds ignore stray profiles on disk
    and produce byte-identical IR/ELF.
- **Losses / limitations:**
  - On small, already-inlined arithmetic loops (`eval_op` / `step_val`), LLVM
    `-O2` already collapses the hot loop without profile guidance, so `--vm-profile`
    adds `+131–172 ms` build latency and `+322 B` IR (`+0 B` ELF) for negligible
    wall-time gain (`19.20 ms` vs `19.24 ms`).
  - VM recording (`--native off`) runs `~2.3×` slower than unprofiled VM
    execution (`1,002.7 ms` vs `431.0 ms` on 5,000 iterations) and is slower to
    train than an instrumented native binary (`346.2 ms` for 500,000
    iterations).
  - Native `--pgo-profile` reaches into C99 runtime code (`-15.1%` smaller
    stripped/linked ELF here), whereas `--vm-profile` guides Flick IR
    specialization, inlining, and Flick-emitted LLVM functions only.
- **Semantic safety verified (`tests_vm_profile.rs`, `vm/flick-vm/tests/vm_profile.rs`):**
  All four conditions preserve exact results, effect ordering, effect abort /
  cancellation, and new ADT cases after an edit; corrupt or incompatible CBOR
  falls back identically to the no-profile baseline.
