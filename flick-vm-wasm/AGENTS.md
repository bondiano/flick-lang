# flick-vm-wasm

The `wasm-bindgen` runtime wrapper around `flick-vm` (`default-features = false`,
`features = ["record-shapes", "wasm-region-emit"]`) for browsers and Node.js.
Exposes single-threaded cooperative `VmSession` and `ReplVmSession` hosts that
verify and load/save `.fvm` images from `Uint8Array` buffers, instantiate
emitted Tier-2 integer loops and pure regions synchronously via the host
browser/Node `WebAssembly.Module` + `WebAssembly.Instance` engine (`src/regions.rs`),
enforce `#992` capabilities and resource limits (with wall-time deadlines backed
by JS `performance.now()` on `wasm32`), bridge console/clock/random/env/fetch
host callbacks to JS, and step evaluations in bounded fuel slices (`start_eval`,
`step`, `abandon`).

## Rules

- Depend on `flick-vm` with `default-features = false` (enabling only
  `wasm32`-safe features such as `record-shapes` and `wasm-region-emit`) so
  zero OS-only or native-codegen crates (`tokio`, `hyper`, `wasmtime`,
  `wasmparser`, `libffi`, `rustix`, `mio`) enter the `wasm32-unknown-unknown`
  dependency graph (`flick-vm/tests/wasm_deps.rs` enforces this).
- Keep VM execution and sandboxing semantics in `flick-vm`; this crate only
  bridges JS configuration, host callbacks, `performance.now()`, and JSON
  serialization across the `wasm-bindgen` boundary.
- Stay within the raw and gzipped byte budgets enforced by `just wasm`
  (alongside `flick_wasm.wasm`'s raw and gzipped budgets); `just ratchet`
  requires a `# reason:` for any budget increase.

## Checks

- `cargo clippy -p flick-vm-wasm --target wasm32-unknown-unknown -- -D warnings`
- `cargo test -p flick-vm-wasm`
- `cargo test -p flick-vm --test wasm_deps`
- `just wasm`
- `node tools/vm-wasm/index.mjs`
