# JavaScript backend implementation

This crate owns the Rust JavaScript/TypeScript emitter. It consumes portable
`flick_ir` modules and plain `codegen::Options`, including frontend-prepared
TypeScript projections. It does not depend on `flick-core`, `Compilation`,
`Settings`, a checker, or project/filesystem lookups.

`flick-backend-support` supplies the helpers actually shared with Go and
the frontend; its `sourcemap` encodes version 3 maps from supplied source
paths and UTF-16 positions. `codegen::RuntimeLayout` places physical lexical
files. Enable `source-maps` for the mappings of the emitted code.

The native development adapter is `flick-core::codegen`; frontend type rules,
`.iface`, `.d.ts` and Promise facades remain shared. The public backend ABI is
the separate [`flick:backend` world](../../flick-backend/wit/backend.wit), not
this crate's Rust interface. The `component` feature implements all three operations over those records;
`guest` exports them. Ordinary CLI builds, runs and tests select the distributed
component through the registry. The browser loader remains separate work in
the [backend contract](../../docs/backends/contract.md).

`src/component/units.rs` implements the optional emission in units for debug
builds of applications: `summary.rs` keeps what a plan reads of a module, and
`plan.rs` tells each module what its code may know of the others. An emission
sees nothing else of the program, so what it newly reads of another module has
to become a fact there; the tests compare the result with the whole program's.

Standalone checks:

```sh
cargo test -p flick-backend-js --features source-maps
cargo check -p flick-backend-js --target wasm32-wasip2
```

Build the actual component with `just js-component` (`target/backends/js.wasm`).
It uses `wasm32-unknown-unknown` and the workspace's pinned component encoder;
no WASI adapter is attached. The WASI standard library's HashMap seed would
otherwise request ambient randomness, which this world deliberately lacks.

The component requires `flick.javascript@0.2.0` for export visibility,
entry classification and physical output paths, and the shared
`javascript/source-paths` input for the paths that source maps name. TS additionally
requires `flick.typescript@0.2.0`; foreign bindings use
`flick.javascript-ffi@0.1.0`. Release optimization and worker/direct-method
exports are computed from reference IR and these facts, with explicit
`Program.lang`; the frontend retains its typing and diagnostic rules.

`package/component.wasm` and `package/backend.json` hold the compiler's exact
distributed image and pin. `just update-component js` updates them deliberately;
`just check-component js` rebuilds and checks byte-for-byte reproducibility.
Guest builds normalize workspace and Cargo source paths, with fixed guest Rust
flags, so panic locations do not embed a build machine's directory names.
They invoke the pinned Rust toolchain directly, without compiler-cache wrappers,
in `target/backend-guest`; ordinary compiler builds keep their existing cache.
`just wasm-backends` exercises artifact parity, explicit and default selection,
and the real release binary's build/run/test path. It also runs the language
corpus through the component in Effect/RT and both profiles. Browser loading,
generic tool steps, atomic publication and real project measurements remain
separate gates; this does not close all of R3/R4.
