# Native Runtime C ABI and Boundary Contract

This document specifies the versioned runtime ABI (`FLICK_NATIVE_ABI_VERSION = 1`,
`FLICK_BOUNDARY_ABI_VERSION = 1`, `#491`, `#2531`, `#2532`) implemented under
`backends/native/runtime/` and mirrored in `vm/core/src/flat/abi_bridge.rs`.

## Calling-convention tiers

Flick distinguishes three call surfaces so hot internal paths never pay boundary
marshaling cost while cross-component boundaries stay fail-closed:

| Tier | Surface | Representation & Ownership |
| - | - | - |
| 1. Internal AOT | LLVM native / `wasm32` functions within a compiled artifact | Unboxed scalars (`i32`, `i64`, `f64`, `i1`) in registers; selective CPS uses compact `flick_cps_frame_t` + portable out-param `ptr %out` (`%flick_cps_res*`) returning `i32` (`0=DONE`, `1=SUSPEND`, `2=ERROR`). Zero boxing on sync fast path. |
| 2. VM Engine Adapter | `vm/core/src/flat/abi_bridge.rs` (`FlatHeap` ↔ `BoundaryGraph`) | Validates `RuntimeBoundaryDescriptor` (ABI version, 32/64-bit layout, capabilities) before dereference; maps NaN-boxed `FlatVal` / `FlatHeap` DAGs with alias preservation, scope-generation checking, and LIFO rollback on partial transfer failure. |
| 3. Public C / WIT | `flick_native.h`, `flick_native_boundary.h`, `flick_native_cps.h`, WIT components | Versioned `flick_boundary_table_t` negotiated via `flick_boundary_check`; owned `flick_val_t` transfers, generation-guarded `flick_borrowed_view_t`, four-outcome `flick_call_outcome_t`, and canonical-ABI copies for WIT components. |

## Versioned boundary table and pre-call checks

Every non-scalar boundary call validates a `flick_boundary_table_t` via
`flick_boundary_check(table, expected_layout, required_caps)` **before** dereferencing
any object or calling a function pointer:

- `abi_version` must equal `FLICK_BOUNDARY_ABI_VERSION` (`1`); otherwise fails with
  `FLICK_ERR_ABI_MISMATCH`.
- `layout` (`flick_boundary_layout_t`) must match the active profile (`32`-bit ILP32 or
  `64`-bit LP64); otherwise fails with `FLICK_ERR_LAYOUT_MISMATCH`.
- `capabilities` bitmask (`FLICK_CAP_SCALAR`, `FLICK_CAP_RC`, `FLICK_CAP_UTF16`,
  `FLICK_CAP_CPS`, `FLICK_CAP_SCOPES`, `FLICK_CAP_EFFECTS`, `FLICK_CAP_POSIX_HOST`) must
  contain `required_caps`; otherwise fails with `FLICK_ERR_UNSUPPORTED_CAP`.

## Per-profile 32-bit and 64-bit object layouts

Every heap-managed C99 object starts with `flick_header_t` (`rc`, `tag`, `flags`,
`size`, `arena_gen`, `drop`). Verified by both `backends/native/runtime/tests/run.mjs`
(native LP64 + `wasm32-unknown-unknown` ILP32 probe) and `vm/core/src/flat/abi_bridge_tests.rs`:

| Metric | `wasm32` ILP32 (`FLICK_PROFILE_WASM32_ILP32`) | Native 64-bit LP64 (`FLICK_PROFILE_NATIVE64_LP64`) |
| - | -: | -: |
| Pointer width (`pointer_bits`) | 32 bits | 64 bits |
| `sizeof(flick_header_t)` / align | 20 B / 4 B | 24 B / 8 B |
| `sizeof(flick_val_t)` / align | 16 B / 8 B | 16 B / 8 B |
| `offsetof(flick_adt_t, fields)` | 32 B | 32 B |
| `offsetof(flick_closure_t, env)` | 32 B | 40 B |
| `offsetof(flick_utf16_t, units)` | 28 B | 32 B |
| `sizeof(flick_cps_frame_t)` / align | 88 B / 8 B | 104 B / 8 B |

## Ownership, outcomes, borrows, callbacks, and cleanup

1. **Four-outcome contract (`flick_call_outcome_t`):**
   - `FLICK_OUTCOME_RETURN`: transfers one owned `flick_val_t` to the caller.
   - `FLICK_OUTCOME_SUSPEND`: transfers one owned `flick_cps_frame_t` chain; either resumed
     once via `flick_cps_frame_drive` or torn down via `flick_call_outcome_release` (LIFO
     slot drop).
   - `FLICK_OUTCOME_ERROR`: carries `flick_error_t`; callee has already released any
     temporary allocations.
   - `FLICK_OUTCOME_INTERRUPTED`: carries interrupting `fiber_id`; cleanup and finalizers
     run deterministically and `flick_call_outcome_release` is idempotent (exactly one
     release on every exit path, including cancellation during cleanup).
2. **Constructors & borrows:**
   - Constructors (`flick_adt_new`, `flick_closure_new`, `flick_utf16_*`, `flick_ref_new`,
     `flick_foreign_new`) return a retained pointer (`rc == 1`) and take ownership of
     passed `flick_val_t` elements.
   - Borrowed accessors (`flick_adt_field_borrow`, `flick_foreign_payload`) do not bump
     `rc`. Cross-boundary borrows use `flick_borrowed_view_t`, which checks scope
     generation and expected `flick_tag_t` before dereference (`FLICK_ERR_EXPIRED_HANDLE`
     or `FLICK_ERR_LAYOUT_MISMATCH`) and supports explicit promotion to owned values via
     `flick_borrowed_view_retain`.
   - Partial multi-field aggregate transfers use `flick_transfer_guard_t` (C99) and
     transactional rollback (`abi_bridge.rs`) so mid-transfer failures drop already-built
     fields in LIFO order with zero leaks.
3. **Reuse & M3 cycles:**
   - `flick_rc_drop_reuse` returns a reusable token only when `rc == 1` and neither
     `FLICK_FLAG_STATIC` nor `FLICK_FLAG_ARENA` is set.
   - No implicit tracing GC: `flick_ref_set_acyclic` rejects cycle-closing writes with
     `FLICK_ERR_CYCLE_POLICY`; unchecked `flick_ref_set` stays live until explicit
     `flick_ref_clear`.
4. **Scopes, callbacks, and continuations (R1–R8, C0–C6, T4′/SafeUse):**
   - `flick_scope_close` executes C0–C6 strictly in order: FIFO hooks (C1), child
     interruption/join (C2–C3), callback invalidation (C4), generation bump + LIFO
     exactly-once finalizers (C5), and arena reclamation (C6).
   - Expired arena handles, borrowed views, and late/duplicate foreign callbacks fail
     with `FLICK_ERR_EXPIRED_HANDLE` or `FLICK_ERR_DOUBLE_RESUME` without executing user
     code.

## Linkable runtime subsets and dependency isolation

Dead code elimination and file-level feature selection keep standalone artifacts free of
unused runtime services, LLVM, the VM interpreter, and Wasmtime:

| Subset | Linkable C99 units | External deps / Wasm imports |
| - | - | - |
| Arithmetic-only leaf | none (or `numeric.c` freestanding) | 0 runtime symbols, 0 libc, 0 Wasm imports |
| Managed values + boundary | `rc.c`, `string_utf16.c`, `boundary.c` | 0 effects/arena/POSIX symbols; 0 Wasm imports on freestanding `wasm32` |
| Selective CPS effects | `rc.c`, `cps_frame.c`, `boundary.c` | 0 arena/POSIX symbols; 0 Wasm imports on freestanding `wasm32` |
| Full host-backed runtime | adds `effects.c`, `arena.c`, optional `host_posix.c` | Host I/O/clocks/RSS isolated in `host_posix.c`; 0 LLVM/VM/Wasmtime payloads |

## Shared contracts vs target-specific adapters (`#2047` & `#1633`)

Conformance fixtures from `#2047` (`tools/memory-contract/`, `docs/formal/memory.md`,
`flick-model`) and `#1633` (`tests/kernel/`, `tests/conformance/cross_engine/`,
`vm/flick-vm/tests/kernel_primitives.rs`) validate one semantic specification across
backends. Each invariant is classified below:

| Invariant / Contract | Implemented once (shared) | Target-specific adapter |
| - | - | - |
| Perceus RC zero-leak, aliasing vs unique `DropReuse`/`Reuse`, M3 cycle policy (`#2047`) | Memory IR (`flick-ir/src/memory/`), formal spec (`docs/formal/memory.md`), `tools/memory-contract/` | `FlatHeap` NaN-boxed 2-word headers (VM) vs `flick_header_t` + `rc.c` (Native/Wasm32) |
| UTF-16 code-unit indexing, surrogates, ordering, deterministic hash (`#1633`) | `tests/kernel/` & `tests/conformance/cross_engine/` oracles | `FlatHeap` ASCII/UTF-16 lazy cache vs `flick_utf16_t` (`string_utf16.c`) |
| Numeric wrapping, div/rem-by-zero, `INT_MIN / -1`, SameValueZero, total float order | `docs/backends/numeric-policy.md`, `tests/kernel/` | `flick-scalar` (Aeneas-verified) vs `numeric.c` & LLVM inline intrinsics |
| Scopes C0–C6, causes R8, SafeUse/T4′ generation expiry, one-shot continuations | `flick-vm-kernel` state machine & `#2047` tests | `arena.c`, `effects.c`, `cps_frame.c` + `boundary.c` generation hooks |
| Versioned ABI negotiation & 32/64-bit layout verification (`#2531`) | `BOUNDARY_ABI_VERSION = 1` & 32/64-bit layout constants | `flick_native_boundary.h`/`boundary.c` (C99) ↔ `vm/core/src/flat/abi_bridge.rs` (VM) |

## Verification

```sh
nix develop .#llvm --command node backends/native/runtime/tests/run.mjs
cargo test -p flick-vm-core abi_bridge
cargo test -p flick-vm --test wasm_deps --test c_ffi_safety
```
