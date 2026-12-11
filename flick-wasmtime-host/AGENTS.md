# flick-wasmtime-host

Shared leaf crate for Wasmtime host setup across the workspace: engine
configuration (`EngineSpec` / `build_engine`), combined linear-memory and
table-slot accounting (`MemoryLimits`), store fuel/epoch preparation,
cooperative epoch cancellation (`Cancellation`), trap classification
(`describe_trap`), and SHA-256 / SemVer component pin checks.

## Rules

- Keep this a leaf crate: zero dependencies on `flick-core`, `flick-ir`,
  `flick-backend`, `flick-vm`, or `flick`.
- Keep `wasmtime` strictly under `[target.'cfg(not(target_arch = "wasm32"))'.dependencies]`
  so `wasm32` builds never pull in native Wasmtime or OS crates.
- Keep `component-model` and `cache` optional Cargo features and off by default,
  so `flick-vm`'s default `native-regions` build stays within the `vm.runtime.binary`
  size budget.
- Keep every `.rs` file at or below 20,000 bytes and preserve workspace
  `unsafe_code = "forbid"`.

## Checks

- `cargo test -p flick-wasmtime-host --no-default-features`
- `cargo test -p flick-wasmtime-host --all-features`
- `cargo clippy -p flick-wasmtime-host --target wasm32-unknown-unknown -- -D warnings`
