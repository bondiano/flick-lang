# Cross-Engine Equivalence and Proof Boundaries (`#2528`)

This document defines the independent semantic oracle matrix spanning the VM
Reference interpreter, VM Engine (acceleration off and on), `flick/native`
(Linux x86_64 ELF in debug and release), and `flick/native` freestanding
`wasm32-unknown-unknown` (debug and release), and separates formally proved
contracts from the trusted native toolchain.

## Independent oracle corpus and status classification

Fixtures live in [`tests/conformance/cross_engine/`](../../tests/conformance/cross_engine/manifest.json)
and are executed by [`tools/backend-conformance/cross_engine.mjs`](../../tools/backend-conformance/cross_engine.mjs):

- **VM Reference (`--target vm --vm-tier reference`)**: unoptimized baseline
  that bypasses shared suspension/tail-resume and Engine native acceleration.
- **VM Engine (`--native off` / `--native on`)**: register bytecode and
  accelerated VM execution paths.
- **LLVM Native (`--target native`, `debug` / `release`)**: compiled ELF
  executable linked with the modular C99 runtime only when managed features
  are used (`executionMode = native-compiled`).
- **LLVM Wasm32 (`--target native --triple wasm32-unknown-unknown`, `debug` / `release`)**:
  standalone core WebAssembly module checked for zero WASI/host imports on
  freestanding leaves (`executionMode = wasm32-core`).

Every matrix cell reports one of five explicit outcomes: `passed`, `refused`
(expected diagnostic rejection, e.g. `FLICK-P012` for unsupported triples),
`unavailable` (LLVM toolchain not on `PATH` outside `nix develop .#llvm`),
`untested` (host-I/O fixture excluded from freestanding core Wasm), or
`failed`.

Four fault-injection mutations are checked on every run (`cross_engine.test.mjs`):
a broken signed remainder (`-7 % 2`), a duplicate `resume`, a missing
finalizer/corrupted trace, and an unexpected interpreter fallback.

## Lean 4 and reference model vs trusted native boundary

| Layer | Proof / Verification Status | Authority |
| --- | --- | --- |
| Core calculus, unified effects, local state, ownership & loans | Mechanized in Lean 4 (`formal/`, zero `sorry`) and mirrored in executable reference model (`flick-model/`) | `formal/README.md`, `just model`, `just lean` |
| VM Engine bytecode scalar-handler translation (`#1825`) | Mechanized simulation proof in `formal/Formal/Bytecode/Opt/ScalarHandlers.lean` | `just lean` |
| Scalar overflow/div/rem helpers (`flick-scalar/`) | Verified with Aeneas / Lean (`flick-scalar/proof/`) | `just aeneas`, `cargo test -p flick-scalar` |
| Suspension analysis & closed pure scalar tail-resume pass (`#2529`, `#2530`) | Checked by `validate_typed_memory_program` (exact Perceus token balance) + differential & independent oracle tests against Reference VM; Lean simulation certificate is future work | `flick-backend-support/src/suspension/`, `suspension_e2e_tests.rs` |
| `backends/native` LLVM IR emission (`#490`, `#2533`) | Verified by `opt -passes=verify`, cross-engine independent oracles (`#2528`), and C99 consumer tests (`#491`); not formally proved in Lean | Trusted emitter + oracle suite |
| LLVM 23 (`opt`, `llc`, `clang`, `wasm-ld`, `llvm-ar`), host libc/CRT, and modular C99 runtime | Trusted computing base (pinned via `devShells.<system>.llvm` in `flake.nix` and SHA-256 host tool pins in `flick/src/backends/tools_llvm.rs`) | Trusted native toolchain |

A Lean or reference-model proof establishes the specification of the calculus
and Engine bytecode optimization; it is **not** a proof of the Rust compiler,
the LLVM IR emitter, LLVM optimization passes, the linker, or the C99 runtime.

## Runnable commands

```sh
# Cross-engine oracle unit + mutation checks (no LLVM required)
node --test tools/backend-conformance/cross_engine.test.mjs

# Full cross-engine matrix including LLVM 23 native ELF & freestanding wasm32
nix develop .#llvm --command just conformance-cross-engine

# Go vs LLVM vs VM benchmark lane (#2527)
nix develop .#llvm --command just bench-llvm 5
```
