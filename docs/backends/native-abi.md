# Native Runtime C ABI and Memory Policy

This document specifies the C99 runtime ABI (`FLICK_NATIVE_ABI_VERSION = 1`)
implemented under `backends/native/runtime/` for Flick's LLVM native backend.

## Supported platforms and separation of concerns

- **First supported native platform:** `x86_64-unknown-linux-gnu` (System V AMD64 ABI,
  LP64, little-endian). Cross-codegen alone does not declare another platform supported;
  each platform requires a passing native consumer run.
- **Freestanding / scalar subset:** `backends/native/runtime/src/numeric.c` compiles
  under `-std=c99 -ffreestanding` with zero libc or OS imports. Pure scalar Flick leaves
  link zero runtime objects.
- **POSIX host isolation:** OS I/O, monotonic clocks, RSS queries, and process exit live
  solely in `include/flick_native_posix.h` and `src/host_posix.c`, omitted from
  freestanding and `wasm32` targets.

## Object layout and ownership

Every heap-managed object starts with `flick_header_t`:

| Field | C99 Type | Role |
| - | - | - |
| `rc` | `uint32_t` | Reference count (`>= 1` live; `UINT32_MAX` saturated). |
| `tag` | `uint16_t` | Object kind (`FLICK_TAG_*`). |
| `flags` | `uint16_t` | `FLICK_FLAG_STATIC`, `FLICK_FLAG_ARENA`, `FLICK_FLAG_UNIQUE_REUSED`. |
| `size` | `uint32_t` | Total allocation size in bytes. |
| `arena_gen` | `uint32_t` | Generation tag when owned by a scoped arena. |
| `drop` | `flick_drop_fn` | Child/payload destructor invoked when `rc` reaches `0` or on unique `DropReuse`. |

Ownership rules across the C boundary:

1. Constructors (`flick_adt_new`, `flick_closure_new`, `flick_utf16_*`, `flick_ref_new`,
   `flick_foreign_new`) return a retained pointer (`rc == 1`) owned by the caller and take
   ownership of passed `flick_val_t` elements.
2. Borrowed accessors (`flick_adt_field_borrow`, `flick_foreign_payload`) do not increment
   `rc`; callers retaining a borrowed value past the parent's lifetime must call
   `flick_val_retain` / `flick_rc_retain`.
3. `flick_rc_drop_reuse` returns a reusable token only when `rc == 1` and neither
   `FLICK_FLAG_STATIC` nor `FLICK_FLAG_ARENA` is set; shared values decrement `rc` and
   return `NULL`.
4. All acyclic executions must end with `flick_alloc_stats().live_allocations == 0`.

## Reference-cycle policy (M3)

Flick's native runtime has **no implicit tracing garbage collector or cycle collector**:

- Acyclic data is reclaimed deterministically to zero live allocations via Perceus RC.
- Mutable `Ref` cells (`flick_ref_t`) offer `flick_ref_set_acyclic`, which rejects writes
  that would close a reachability cycle with `FLICK_ERR_CYCLE_POLICY` and increments
  `ref_cycles_detected`.
- Unchecked `flick_ref_set` preserves deterministic M3 semantics: a cycle remains live
  until broken explicitly via `flick_ref_clear`.

## Scopes, callbacks, and one-shot continuations (R1–R8, C0–C6, T4′/SafeUse)

- `flick_scope_close` executes phases C0–C6 in strict order: FIFO closing hooks (including
  hooks registered during C1), child interruption and join (C2–C3), foreign callback
  invalidation (C4), generation bump and LIFO exactly-once finalizers (C5), and arena
  reclamation (C6).
- Arena handles (`flick_handle_t`) and foreign callbacks (`flick_callback_handle_t`) carry
  the owner's monotonic `generation`. Dereferencing an arena handle or invoking a callback
  after C5 begins returns `FLICK_ERR_EXPIRED_HANDLE` without executing user code.
- Continuations (`flick_cont_t`) are strictly one-shot; a second `flick_cont_resume`
  returns `FLICK_ERR_DOUBLE_RESUME`.

## Verification

Run the independent C99 consumer under LLVM 23:

```sh
nix develop .#llvm --command node backends/native/runtime/tests/run.mjs
```
