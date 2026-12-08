# flick-vm-c

Thin C99 ABI wrapper (`cdylib`, `staticlib`, `rlib`) around `flick_vm::embed`
for embedding `flick-vm` in C and C++ applications.

## Layout

- `include/flick_vm.h` — hand-written C99 header declaring opaque handles,
  `flick_status_t`, capability bitmasks, `flick_val_kind_t`,
  `flick_step_result_t`, `flick_host_fn_t`, and every exported `flick_*` symbol.
- `src/lib.rs` — `#[repr(C)]` ABI types and panic-catching entry wrappers
  (`ffi_status`, `ffi_ptr`, `ffi_or`).
- `src/handles.rs` — heap-allocated opaque handles with atomic per-VM and
  process-wide live-handle counters (`flick_vm_live_handles`,
  `flick_vm_global_live_handles`).
- `src/config.rs`, `src/vm.rs`, `src/call.rs`, `src/values.rs` — `extern "C"`
  wrappers for sandbox configuration, VM lifecycle, host callbacks, execution
  and cooperative stepping, and value constructors/inspectors.
- `tests/header_and_abi.rs` — 1-to-1 header/symbol drift check, `// SAFETY:`
  audit, and strict C99 (`-std=c99 -Wall -Wextra -Werror`) end-to-end test.

## Rules

- Keep all `unsafe` pointer conversions inside this crate with an adjacent
  `// SAFETY:` comment on every `unsafe` block; never weaken
  `#[forbid(unsafe_code)]` in `flick-vm/src/embed/`.
- Wrap every `#[unsafe(no_mangle)] pub extern "C" fn` body in `catch_unwind`
  (`ffi_status`, `ffi_ptr`, `ffi_or`) so Rust unwinding never crosses the C ABI.
- Keep `include/flick_vm.h` strictly C99-clean and 1-to-1 with exported symbols.
- Do not add `flick-vm-c` to `wasm32` builds; it is a native embedding library.

## Checks

- `cargo test -p flick-vm-c`
- `cargo clippy -p flick-vm-c --all-targets -- -D warnings`
- `just vm-embed`
