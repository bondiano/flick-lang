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

Each owning local, captured environment and owning heap edge holds one
reference. Duplication retains it, transfer moves it, and release at zero
drops its owning fields. Reuse requires the layout and uniqueness tests in the
memory IR. A recursive function refers to its code directly or shares a
separate lexical environment. Ordinary counted edges form an acyclic graph.
A `Ref` can participate in a source-level cycle because the root arena owns
its payload and the handle is nonowning. An overwrite releases the old
payload. At owner close, settle children and hooks, run finalizers in LIFO
order, then detach *all* cell payloads before dropping them and retiring
storage. Apply the same close order on typed abort and cancellation.
[Ownership and cycle policy](../formal/memory.md)

Strings hold UTF-16 code units in little-endian memory. Length and slice
indices count those units, including individual surrogate halves. Lift and
lower WIT `string` with `string-encoding=utf16`, a pointer and a code-unit
count. An isolated surrogate cannot cross that boundary as a WIT string.
Use a list of code units for an interface that expressly needs to transport
such data. An SDK source span counts UTF-8 bytes. For example, in `a😀b`
the `b` starts at byte 5 and UTF-16 index 3. Use a boundary conversion when
slicing the author's text. During a call, the guest allocator must support
a resize as well as an initial allocation. Wasmtime can reserve twice the
input UTF-8 byte length, transcode and shrink the buffer. A result stays
live through lifting and the guest releases its owned temporary storage in
post-return. [Flick strings](../../packages/core/src/String.fl) ·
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
