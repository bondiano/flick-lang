# WebAssembly execution profile

The seed targets wasm32 linear memory. It emits synchronous components for the
compiler's WIT worlds and core modules with an explicit loader for Node. Both
environments support tail calls. Programs targeting WASIp3 on the external
host can suspend through the canonical callback ABI.

## Values and ownership

Use `PrimitiveTable::target_32()` and `LayoutEngine` for alignment, variant
discriminants and field offsets. `Int` occupies four bytes, `Float` eight,
`Bool` one and `Unit` zero. Heap references are four-byte non-null pointers.
A closure carries a function-table index and an environment pointer. Closed
records and variants use their computed layout. Specialize known type
arguments before choosing storage. Across WIT, lower each value according to
its declared interface type. The internal representation and its RC header
stay private to the module. [32-bit layout](../../flick-backend-support/src/layout/primitives.rs) ·
[Numeric policy](numeric-policy.md)

The direct backend emits a counted heap in linear memory. Each owning local,
captured environment and heap edge holds a reference. Releasing the last
reference also releases the object's children and returns its storage to the
allocator. Record updates and compatible variant reconstructions can reuse
their input in place when the compiler identifies a last use and the runtime
confirms unique ownership and the expected layout. Released blocks can also serve later allocations. Linear memory keeps
the pages it has grown. [Ownership and cycle policy](../formal/memory.md) ·
[Direct Wasm ownership benchmark](../../tools/wasm-perceus/README.md)

The shared memory model permits cycles through root-arena-owned `Ref` cells.
Its close protocol settles children and hooks, runs finalizers in LIFO order,
then detaches all cell payloads before dropping them and retiring storage.
The direct backend rejects root-arena `Ref` operations. [Memory model](../formal/memory.md#5-cycles-through-ref)

The `storage.local` capability covers lexical `mut` blocks, region
parameters, plain and mutable fields of local records, and `Local.Array`.
Each mutable slot holds one value and, for managed children, a pointer to
an edge in the owner's list. Replacing a managed value retains the new child
before releasing the old one. A write can create a cycle through a captured
local handle. The first write to each managed slot registers its backing
for cleanup. Nested blocks may write through outer handles, so the outermost
active region detaches these slots on return or unwind. List conversions
copy element values into independent backing storage and preserve the
identity of local handles.

The checked array API validates indices before accessing a slot. A failing
call moves its error to the nearest synchronous `try` handler and releases
temporaries on the way out. Handlers run with the enclosing region still
live. Local storage adds no support for suspension, atomic access or
ownership transfer.

Raw core exports borrow arguments for the call. A complex result carries one
ownership token for its managed storage, even if it aliases a managed argument
or field. A core host calls `flick_release` once for that result and uses
`flick_retain` to acquire another token. For a closure, the counted address
is its environment pointer. Static values require no storage retirement. When
a host supplies an unmanaged pointer, the host keeps its backing storage alive
for the lifetime of every alias, including returned aliases. A host that needs
counted input storage can construct the guest representation with
`flick_rc_alloc` and record owning references with `flick_rc_link`.

WIT callers pass interface values. The adapter copies strings, buffers and
nested values into independently owned guest storage when lifting. A pointer
field owns its child. A copied inline aggregate passes ownership of its child
references to the enclosing object. On export, lowering copies the result to
canonical buffers before releasing the guest result. Canonical buffers returned
to the host live through post-return. On import, the adapter lifts the host
result before resetting that call's canonical scratch space. A WIT `result`
uses this path for either case. [Component adapters](../../backends/wasm/src/component/abi/call.rs)

Strings hold UTF-16 code units in little-endian memory. Length and slice
indices count those units, including individual surrogate halves. Lift and
lower WIT `string` with `string-encoding=utf16`, a pointer and a code-unit
count. An isolated surrogate cannot cross that boundary as a WIT string.
Use a list of code units for an interface that expressly needs to transport
such data. An SDK source span counts UTF-8 bytes. For example, in `a😀b`
the `b` starts at byte 5 and UTF-16 index 3. Use a boundary conversion when
slicing the author's text. During a call, the guest allocator must support
a resize as well as an initial allocation. Wasmtime can reserve twice the
input UTF-8 byte length, transcode and shrink the buffer.
[Flick strings](../../packages/std/src/String.fl) ·
[Plugin spans](../../flick-plugin/wit/plugin.wit)

## Calls and host capabilities

| Environment | Calling convention and verified behavior |
| --- | --- |
| Embedded Wasmtime 48.0.8, workspace features | Synchronous WIT imports and exports. A real WIT `result` carries a typed abort through ordinary returns and cleanup. The probe verifies one-shot completion, stale tickets and exactly one release on success and abort. Loading the async component reports that the component-model async feature is required. |
| Node 24.18.0, V8 13.6.233.17-node.50 | The explicit JS loader instantiates the same core guest, lifts UTF-16 and resumes a suspended guest on a later `setImmediate` turn. Duplicate and stale callbacks preserve the active continuation. |
| External Wasmtime 51.0.0, WASIp3 enabled | A component calls `wasi:clocks/monotonic-clock.wait-for`, joins the returned subtask to a waitable set and returns `WAIT`. Its callback consumes the completion, drops the subtask and set, and returns a value with `task.return`. The loader disables both stackful component async and Wasm stack switching. |

Lower direct tail recursion with `return_call`, including mutual recursion.
Use selective CPS at an operation that can capture or suspend. Its owned
continuation holds the live values and handler until a single resume or
discontinuation. A production scheduler gives each outstanding operation its
own frame. Each probe instance deliberately admits one outstanding operation,
so a competing start exercises the refusal path. Typed abort travels as a
tagged value through frame cleanup. A malformed canonical value is a boundary
error. The host discards the failed instance.

The seed SDK needs algebraic data and matching, records, closures and
recursion, strings, collections and bytes, synchronous WIT imports/exports,
and canonical allocation and post-return. The compiler's synchronous plugin
world already exposes host operations in this form. A component that imports
the WASIp3 timer needs the external host profile above. That import is
unavailable in the compiler's plugin sandbox. [Compiler WIT](../../flick-plugin/wit/compiler.wit) ·
[Canonical ABI](https://component-model.bytecodealliance.org/advanced/canonical-abi.html) ·
[Stackless callback protocol](https://github.com/WebAssembly/component-model/blob/main/design/mvp/Concurrency.md)

## Reproduce

From the repository root, use Rust from `rust-toolchain.toml`, Node from
`.tool-versions` and the Wasmtime 51.0.0 executable for your platform.
`WASMTIME` can name that executable when it is outside `PATH`.
[Wasmtime 51.0.0 release](https://github.com/bytecodealliance/wasmtime/releases/tag/v51.0.0)

```sh
node tools/wasm-profile/run.mjs
```

The [probe sources](../../tools/wasm-profile/) use the repository's locked
`wat` 1.254.2 and Wasmtime 48.0.8. Both hosts check the text `Hello, world!`,
strings through 32,256 UTF-16 code units, a BOM followed by an embedded NUL,
isolated high and low surrogates, and one million observable host calls in
each tail-recursion case. Self-recursion adds one on each call. Mutual
recursion alternates weights one and two, for a total of 1,500,000. The
external timer probe must actually suspend and returns 42 and −11 on distinct
inputs.

### Sample

Apple M4 Max, arm64, macOS 26.6.2 (25G83), rustc 1.100.1
(`20ddd0171`), external Wasmtime 51.0.0 (`32656dc48`). Recorded
2026-12-04 with Cargo's `e2e` profile. The synchronous core module is 874
bytes, the component that embeds it is 1,534 bytes.

| Measurement | Five samples in execution order, µs |
| --- | --- |
| Wasmtime component compilation | 4750, 1354, 1393, 1210, 1389 |
| Wasmtime self-tail, one million imports | 19548, 21452, 20574, 18719, 18715 |
| Wasmtime mutual-tail, one million imports | 18711, 18748, 18728, 18710, 18677 |
| Node core-module construction | 136, 8, 4, 3, 3 |
| Node self-tail, one million imports | 3370, 3328, 3454, 3440, 3473 |
| Node mutual-tail, one million imports | 3706, 3482, 3404, 3444, 3377 |

Each row times one operation per sample in the same process. Compilation
reuses one engine and the same bytes across samples, allowing host caches.
Execution reuses one instance per host. The timings include the host work in
each tick and exclude process startup, WAT translation and instantiation.
The external timer's explicit wait is checked for semantics and has no timing
threshold.

## LLVM `wasm32` packaging, ownership, and migration parity (`#2537`)

Compiling, wrapping, and launching WebAssembly artifacts atop LLVM `wasm32` are
three separate, explicit stages — no stage widens capabilities silently:

1. **Compile a core module (`flick/native`):** lowers Flick IR to LLVM IR, then
   runs the pinned host `ToolchainStep` DAG (`opt` → `llc` → freestanding C99
   `clang --target=wasm32-unknown-unknown` → `wasm-ld`) to produce `module.wasm`.
   Pure scalar modules link zero runtime slices and zero imports. Enabling
   `--wasm-cabi` links the freestanding Canonical ABI scratch arena
   (`backends/native/runtime/src/wasm_cabi.c`), Perceus RC heap (`rc.c`), and
   UTF-16 runtime (`string_utf16.c`), keeping private `flick_header_t` layouts
   strictly disjoint from `cabi_realloc` buffers and `flick_arena_mark`/`reset`.
   Async callback/cancellation tickets (`flick_cabi_cb_*`) are exported **only**
   when `--wasm-async-callbacks` is explicitly declared.
2. **Wrap as a WIT or WASI component (`flick_backend_native::wasm_pack`):**
   reuses `wasm-encoder::Reencode` and `wit-component::ComponentEncoder`
   (`StringEncoding::UTF16`, `cm32p2_realloc`, call-scoped `post-return` arena
   reset) to wrap an LLVM-compiled `module.wasm` into a validated WIT or
   `wasi:cli/command@0.2.0` component. Incompatible or async/WASIp3 worlds are
   rejected before publication in synchronous profiles.
3. **Launch on a supported host:**
   - `native/wasm32-node`: emits the explicit ES loader `program.mjs` and
     `run-<entry>.mjs` plus a `node` launch.
   - `native/wasm32-browser`: build-only (`flick.build-only.wasm32-browser`),
     emitting `module.wasm` and `program.mjs`.
   - Embedded Wasmtime 48.0.8: instantiates synchronous WIT and WASI command
     components; refuses WASIp3 async imports.
   - Unsupported environments (`native/wasm32-async`, mismatched `--triple`,
     `--wasm-cabi` on non-`wasm32`) fail with `FLICK-P012` and emit zero
     partial artifacts.

### Direct `flick/wasm` vs LLVM `flick/native` (`wasm32`) parity matrix

| Surface / Contract | Direct `flick/wasm` | LLVM `flick/native` (`wasm32`) | Migration notes |
| --- | --- | --- | --- |
| Freestanding core module (0 imports) | `wasm/node`, `wasm/browser` | `native/wasm32`, `native/wasm32-node`, `native/wasm32-browser` | Parity; arithmetic-only LLVM output links 0 runtime slices (`336 B`) |
| Explicit JS ES loader (`program.mjs`) & Node launch | Supported (`wasm/node`, `wasm/browser`) | Supported (`native/wasm32-node`, `native/wasm32-browser`) | Identical `instantiate(source, imports)` ES contract |
| Private RC vs Canonical ABI (`cabi_realloc`, `post-return`) | Supported | Supported (`--wasm-cabi`, `wasm_cabi.c`) | Disjoint canonical scratch slabs vs Perceus freelist; in-place shrink/grow |
| UTF-16 `string-encoding=utf16` + unpaired surrogate rejection | Supported | Supported (`flick_cabi_lift_utf16` / `lower_utf16`) | Rejects isolated `\uD800`/`\uDC00` with 0 leaked objects |
| Nested `list<string>` + mid-list failure rollback | Supported | Supported (`flick_cabi_lift_str_list` / `lower_str_list`) | Rolls back elements `0..k-1` on failure (`liveObjects == 0`) |
| Generation-checked resource handles + LIFO finalizers | Supported | Supported (`flick_cabi_handle_*`) | Rejects stale & double-drop handles cleanly |
| Opt-in async callbacks & cancellation tickets | Explicit probe / WASIp3 host | Opt-in (`--wasm-async-callbacks` only) | Never exposed on sync profiles; carries owned scope & frees on cancel |
| WIT `world` imports/exports (`tools/wasm-perceus/wit`) | Direct `ComponentEncoder` | `wasm_pack::package_wit_component` (`wit:*` LLVM imports) | Verified in Wasmtime 48.0.8 (500×4096 exports, 500×3072 imports, 3 pages peak) |
| WASI CLI command (`wasi:cli/command@0.2.0`) | `wasm/wasi` | `wasm_pack::package_wasi_command` | Verified in Wasmtime 48.0.8 (`wasi:cli/run@0.2.0#run` returns `Ok(())`) |
| Synchronous Flick plugins (`pairs`, `typed-dsl`) offline | **Supported (default)** | **Deferred for migration** (core WIT/UTF-16/records ready; full `plugin-sdk` `Bytes` & `Local.Array` stdlib coverage remains tracked separately) | Keep `flick/wasm` as the authoritative plugin compiler until `plugin-sdk` coverage reaches parity |
| WASIp3 async timer (`wasi:clocks@0.3.0`) | External Wasmtime 51.0.0 only | Explicitly refused in sync profiles (`PackOptions { allow_async: false }`) | No silent capability widening |

### Measured ownership benchmark parity (`x86_64-unknown-linux-gnu`)

Measured on `x86_64-unknown-linux-gnu` with Node `24.22.3`, LLVM/Clang/LLD `21.1.8`,
and embedded Wasmtime `48.0.8`:

| Workload (`tools/wasm-perceus`) | Direct `flick/wasm` | LLVM `flick/native` (`wasm32`) |
| --- | ---: | ---: |
| `Bench.fl` (200,000 record updates, Node) | `1.07 ms`, 2 pages, `3,643 B` | `2.28 ms`, 2 pages, `6,126 B` |
| `Bench.fl` checksum & post-call live objects | `600044`, 0 live objects | `600044`, 0 live objects |
| `Boundary.fl` WIT component (`perceus_boundary`, Wasmtime 48.0.8) | 3 pages export / 4 pages import, `4,876 B` | 3 pages export / 3 pages import, `6,032 B` |
| WASI CLI command component (`wasi:cli/command@0.2.0`) | Supported | `4,614 B` |

### Trusted adapter & component digests

- Official direct Wasm backend (`backends/wasm/package/component.wasm`):
  verified via `just check-component wasm` (`ec93b1da7acc...`).
- Official LLVM native/wasm32 backend (`backends/native/package/component.wasm`):
  verified via `just check-component native` (`backends/native/package/backend.json`).
- Host LLVM tools (`opt`, `llc`, `clang`, `wasm-ld`) are never trusted by name
  alone: `flick/src/backends/tools.rs` hashes the canonical executable SHA-256
  before every build step under explicit `[tools]` or `--allow-tool` grants.
- Component packaging crates are locked in `Cargo.lock`:
  `wit-component = 0.262.0`, `wit-parser = 0.262.0`, `wasm-encoder = 0.262.0`,
  `wasmparser = 0.262.0`.

Run the `#2537` verification suite locally with:

```sh
cargo test -p flick-backend-native llvm_wasm
node tools/backend-conformance/llvm_wasm_abi.mjs target/debug/flick
```
