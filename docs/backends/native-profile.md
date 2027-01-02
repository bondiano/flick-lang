# Native LLVM execution profile

This document records the N0 (`#489`) execution profile decision for the
`flick/native` backend component (`#490`, `#2533`). It selects one verified
native host profile (`x86_64-unknown-linux-gnu`) and one freestanding WebAssembly
profile (`wasm32-unknown-unknown`) on pinned LLVM 23, establishes the calling
convention and LLVM undefined-behavior contract, and records reproducible
prototype measurements.

## Selected profiles and pinned toolchain

The repository pins `llvmPackages_23` (LLVM/Clang/LLD `23.1.3`, matching the
LLVM 23 major series of `rust-toolchain.toml`'s `rustc 1.100.1`) in the opt-in
`devShells.<system>.llvm` shell of [`flake.nix`](../../flake.nix). Ordinary
editing, compiler builds, JS/Go/Wasm targets, and VM execution do not depend on
LLVM.

| Property | First native profile | Freestanding Wasm32 profile (`#2533`) |
| --- | --- | --- |
| Target triple | `x86_64-unknown-linux-gnu` | `wasm32-unknown-unknown` |
| Data layout (LLVM 23.1.3) | `e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128` | `e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20` |
| Object / link format | ELF64 PIE/PIC via `llc -relocation-model=pic`, linked with `clang -fuse-ld=lld` | Core WebAssembly module via `llc -filetype=obj`, linked with `wasm-ld --no-entry` |
| Shared layout table | `PrimitiveTable::target_64()` (LP64) | `PrimitiveTable::target_32()` (ILP32) |
| Internal calling convention | `tailcc` with `musttail` for direct and mutual tail recursion | Standard `ccc`; direct tail calls lowered to loops and mutual tail calls to an explicit state-machine trampoline (MVP Wasm compatible) |
| Export / foreign ABI | `ccc` (System V AMD64 C ABI) | Core Wasm exports (`--export=<name>`), zero imports for pure scalar leaves |
| Host pipeline | `opt -passes=verify,default<O0\|O2>` → `llc` → `clang` (runtime + link) | `opt -passes=verify,default<O0\|O2>` → `llc` → `wasm-ld` |

Other host platforms (`aarch64-apple-darwin`, Windows MSVC/GNU) remain separate
profile extensions under `#494`; the component must never infer a target triple
silently from the compiler host.

## Tested capability matrix per triple (`#494` / N5)

> **Implementation language & proof-gap notice:** Until N4 (`#493`) closes,
> `flick/native` (`backends/native/`) is implemented in **Rust**, not Flick.
> `flick-model` and `formal/` remain the formal specification of Flick's
> language and memory contracts; no formal proof covers the Rust compiler,
> LLVM/LLD code generation, or the C99 runtime.

| Triple / Environment | Status | Verified checks (`just conformance-native`) | Known limitations |
| --- | --- | --- | --- |
| `x86_64-unknown-linux-gnu` (`native/linux-x86_64`) | **Supported (execution-verified)** | Cross-engine oracles (`debug` + `release`), multi-module offline + cached determinism, C99 ABI / Perceus RC / M3 / UTF-16 / R1–R8 / C0–C6 / SafeUse / selective CPS / `#2531` boundary consumers (`-O0` & `-O2`), `memory.host-stack` (`Buffer.Stack` physical aligned `alloca` + `@no_alloc` + loop reuse + `-O0`/`-O2` spill check), T2 profile & toolchain failure diagnostics | Requires pinned LLVM 23 (`opt`, `llc`, `clang`) in `[tools]` or `--allow-tool`; Rust generator until `#493` |
| `wasm32-unknown-unknown` (`native/wasm32`, `native/wasm32-node`, `native/wasm32-browser`, `native/wasm32-wasi`, `native/wasm32-component`) | **Supported (core, WIT, WASI & plugin execution-verified)** | Cross-engine oracles (`debug` + `release`), freestanding 0-import scalar/managed/CPS modules under Node V8 and Wasmtime, 32-bit ILP32 layout cross-check (`#2531`), WIT Canonical ABI components, WASI CLI commands, `storage.local` (34/34 probes, 0 leaks), `@no_alloc` verification (`FLICK-T145`), explicit `FLICK-T150` refusal of `memory.host-stack`, live synchronous Flick plugin (`pairs`), and rollback drill (`#2537`, `#2542`) | Tail recursion uses loops/trampolines rather than `return_call`; WASIp3 async WIT worlds, `storage.confined`, `memory.host-stack`, and arenas are explicitly refused; requires pinned LLVM (`opt`, `llc`, `clang`, `wasm-ld`) |
| `aarch64-unknown-linux-gnu` (`native/linux-aarch64`) | **Cross-codegen verified only (not yet execution-verified)** | Verified LLVM IR (`e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32`), `memory.host-stack` (`alloca [N x T], align A`), `opt -passes=verify,default<O2>`, `llc -relocation-model=pic -filetype=obj` producing ELF64 `EM_AARCH64` `module.o` | Native AArch64 execution skipped on `x86_64` hosts; requires an `aarch64-linux` runner executing semantic & C ABI consumers before advertising full support |

Run the full N5 conformance harness inside `nix develop .#llvm`:

```sh
just conformance-native
```

## LLVM undefined behavior and semantic audit

LLVM IR optimizations rely on strict poison and immediate-UB rules. The emitter
enforces the following invariants against [numeric policy](numeric-policy.md),
[memory model](../formal/memory.md), and [runtime contract](../formal/runtime.md):

- **Fixed-width wrapping arithmetic:** Emit plain `add`, `sub`, `mul` on `i8`,
  `i16`, `i32`, `i64` **without** `nsw` or `nuw`. Signed or unsigned wrap flags
  are permitted only when an independent range proof (`#2535`) guarantees no
  wrap on every reachable input.
- **Division and remainder:** LLVM `sdiv`, `srem`, `udiv`, `urem` cause
  immediate UB on divisor `0`, and `sdiv`/`srem` cause immediate UB on
  `INT_MIN / -1` and `INT_MIN % -1`. Ordinary Flick `/` and `%` guard divisor
  `0` (returning `0`) and signed `MIN / -1` (returning `MIN` for `/` and `0`
  for `%`) in control flow **before** executing the LLVM instruction; never
  speculate division across a `select`.
- **Checked and unsafe arithmetic:** Checked operations lower through
  `@llvm.{s,u}{add,sub,mul}.with.overflow.*` and explicit division guards.
  Unsafe division guards divisor `0` and routes to the runtime defect hook
  rather than relying on a hardware trap (`SIGFPE` / Wasm unreachable).
- **Tail calls:** On `x86_64-unknown-linux-gnu`, `musttail call tailcc` is
  verified by `opt -passes=verify` and preserves constant stack usage across
  direct and mutually recursive chains at both `-O0` and `-O2` (verified for
  1,000,000 steps on a 512 KiB pthread stack). On `wasm32-unknown-unknown`,
  `musttail` is not assumed; tail recursion lowers to loops and trampolines so
  modules run without the optional Wasm tail-call proposal.
- **Poison and `undef`:** Uninitialized aggregate fields in `insertvalue`
  chains must be fully overwritten before leaving a function or crossing a C
  boundary; `freeze` is required before branching on any value that could carry
  poison.
- **Ownership, arenas, and callbacks:** Perceus `Dup`/`Drop`/`DropReuse`
  balance is checked on Memory IR before lowering. Scoped arenas fire
  finalizers in LIFO order exactly once; one-shot continuation frames reject
  duplicate `resume`; C-ABI callbacks check a revocation flag before invocation
  and drop captured environments exactly once.
- **Strings:** Immutable UTF-16 code-unit buffers (`len` counts UTF-16 code
  units, so `U+1F600` has length `2`).
- **Trusted computing base:** `flick-model` and `formal/` remain the semantic
  reference for Flick's language and memory contracts. LLVM (`opt`, `llc`),
  LLD (`ld.lld`, `wasm-ld`), host CRT/libc, and the modular C99 runtime stay in
  the trusted native toolchain boundary.

## Verification and baseline measurements

Recorded on `2026-12-26` (host `x86_64-unknown-linux-gnu`, Linux, Node
`v24.21.0`, LLVM/Clang/LLD `23.1.3` from `devShells.llvm`, 5 runs per profile):

```sh
nix develop .#llvm --command node tools/backend-native-n0/run.mjs --runs 5
```

| Profile | Artifact size | Compile median (min–max) | Exec wall median (min–max) | Peak RSS (`VmHWM`) |
| --- | ---: | ---: | ---: | ---: |
| `x86_64-unknown-linux-gnu` (`-O0`) | 24,904 B | 198.1 ms (193.1–210.6) | 5.69 ms (5.55–6.12) | 1,536 KiB |
| `x86_64-unknown-linux-gnu` (`-O2`) | 21,408 B | 275.1 ms (266.3–281.5) | 5.10 ms (5.02–5.23) | 1,536 KiB |
| `wasm32-unknown-unknown` (`-O0`) | 524 B | 23.5 ms (22.4–28.1) | 4.20 ms (4.16–6.96) | — (in-process V8) |
| `wasm32-unknown-unknown` (`-O2`) | 534 B | 31.7 ms (30.8–35.1) | 3.86 ms (3.83–4.58) | — (in-process V8) |

All verified N0 checks pass on every run:

- Negative verifier check rejects type-mismatched IR via `opt -passes=verify`
  with no artifact written.
- Numeric edge checks (`Int.max + 1`, `7 / 0`, `INT_MIN / -1`, `INT_MIN % -1`,
  `-7 / 2`, `Int8`, `UInt8`, `Int64`, checked overflow, unsafe zero-div defect).
- 1,000,000 direct and 1,000,000 mutually recursive tail calls inside a 512 KiB
  pthread stack (`-O0` and `-O2`) and in freestanding `wasm32` (zero imports).
- Perceus `DropReuse` (1,000/1,000 reuses), LIFO finalizers, closures,
  niche-packed `Option`, unboxed tagged ADT `switch`, UTF-16 surrogate pairs,
  `#2530` probe `score(1048576, 12345) = 15158`, one-shot duplicate-resume
  rejection, C-ABI callback revocation, and `0` live allocations after teardown.

Prototype sources live in [`tools/backend-native-n0/`](../../tools/backend-native-n0/).
