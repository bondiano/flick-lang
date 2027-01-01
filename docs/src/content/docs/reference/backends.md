---
title: "Backends"
---

Flick code generation runs through WebAssembly components implementing the `flick:backend@0.1.0` contract rather than hardcoded target code in the CLI. `flick build`, `flick run`, `flick dev`, `flick test`, `flick pack` and `flick inspect` all select, verify and execute the project's backend component before writing or launching any output.

See [Project](../project/) for the full `flick.toml` schema, [Virtual machine](../vm/) for the built-in VM target, `.fvm` images, hot swap, sandboxing, and embedding, [Code generation](../codegen/) for JS and Go output details, and [Contributed commands](../commands/) for backend-provided CLI verbs and templates.

## Selecting a target and environment

Without an explicit component pin, Flick selects an official backend from `[build] target` (or `--target <name>` on the CLI):

| Backend | Short name | Default environment | Notes |
| - | - | - | - |
| `flick/js` | `js` (default) | `js/node` | Official JavaScript and TypeScript backend; also supports `js/browser`, `js/bun` and `js/cloudflare`. |
| `flick/go` | `go` | `go/native` | Official Go backend; emits a Go module per entry/test suite and runs `go build` under `[tools] "flick/go" = ["go"]`. |
| `flick/wasm` | `wasm` | `wasm/wasi` | WASI commands, WIT components, and core modules with a JavaScript loader for Node.js and browsers. |
| `flick/vm` | `vm` | `vm/native` | Built-in in-process Rust [Virtual machine](../vm/) (`flick build --target vm`, `flick run --target vm`, and `flick test --target vm`) emitting and executing `.fvm` images with native Rust host services (`Console`, `Clock`, `Random`, `Environment`, `Arguments`, `File`, `FileSystem`, `Process`, and the [HTTP server](#http-servers-on-the-vm) of `std` under the `http` feature), in-process [native C FFI](../ffi/#the-vm-target) (`flick.c-ffi@0.1.0` under the `ffi` feature on Linux, macOS and Windows), [native windows and input](../vm/#native-windows) in `client` and `dev`, plus a `wasm32-unknown-unknown` runtime (`flick-vm-wasm`) for browsers and Node.js; requires no Node or Go on native. |
| `flick/lua` | `lua` | — | Dedicated repository [`bondiano/flick-lua`](https://github.com/bondiano/flick-lua); select with `[build.backend]` (or `FLICK_BACKENDS_PATH`) and an explicit environment (`lua/love`, `lua/wow-retail`, `lua/wow-forever`, or a custom `[host]` package). |

`[build] environment` selects a `<backend>/<host>` pair such as `"js/node"`, `"js/browser"`, `"js/bun"`, `"js/cloudflare"`, `"go/native"`, or a host contributed by a `[host]` library package:

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[build]
target = "js"
environment = "js/node"

[target.js]
runtime = "rt"
```

When `[build] target` is omitted and `[build] environment` is set, the backend prefix of `environment` selects the target. Backend-specific options live under `[target.<name>]` and on the CLI as declared by the backend's `describe` descriptor (cached by component SHA-256 so `--help` never reaches the network). Unknown target names report `FLICK-P059`, unknown or invalid `[target.<name>]` keys report `FLICK-P058`, and unsupported environments or hosts report `FLICK-P065`.

### Explicit component pinning (`[build.backend]`)

To use a custom, third-party, or preview backend component, pin its exact identity, version, SHA-256 digest and path in `[build.backend]`:

```toml
[build]
environment = "js/node"

[build.backend]
id = "example/backend"
version = "1.0.0"
sha256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
component = "backends/example.wasm"
```

- `id` and `version`: exact backend identity and semantic version (version ranges are rejected). They must match the descriptor returned by the component.
- `sha256`: 64 lowercase hexadecimal digits matching the exact bytes of the `.wasm` component.
- `component`: path to the WebAssembly component file, relative to the project root (an absolute path is also accepted for local development). The host reads and verifies the file; the guest component never receives filesystem access.

Missing fields, unknown fields, malformed digests or mismatched component identities fail before generation (`FLICK-P013`).

## Registry, lockfile and offline operation

Official backends (`flick/js`, `flick/go` and `flick/wasm`) run as separately pinned components. A source checkout supplies component packages under `backends/<name>/package/`.

1. On `flick new`, `flick install`, or the first unpinned build, the compiler reads the backends index and picks the newest release of the selected backend whose `backend_api` and `ir` ranges accept the running compiler.
2. It downloads `component.wasm`, verifies its SHA-256 digest, stores it at `<store>/backends/<sha256>.wasm` (where `<store>` is `FLICK_STORE`, or `flick/pkg` inside the user's cache directory), and pins it in `flick.lock`:

```toml
[[backend]]
id = "flick/js"
version = "0.5.0"
sha256 = "<64 lowercase hex digits>"
url = "https://github.com/bondiano/flick-lang/releases/download/backend-js-v0.5.0/component.wasm"
```

3. Subsequent `build`, `run`, `dev`, `test` and `inspect` invocations read the pinned digest from `flick.lock` and load `<store>/backends/<sha256>.wasm` without touching the network.

| Flag or environment variable | Behavior |
| - | - |
| `--offline` | Resolves official backends only from `flick.lock` and `<store>/backends/<sha256>.wasm`. Missing lock entries or missing/corrupted store files fail with `FLICK-P056`. |
| `flick install --locked` | Verifies that every required `[[backend]]` entry is already pinned in `flick.lock` and present in the store; fails (`FLICK-P034`) rather than updating the lockfile. |
| `flick update` | Updates `[[backend]]` pins in `flick.lock` to the newest compatible release in the index and fetches them into the store. |
| `FLICK_BACKENDS_PATH` | Directory containing local `<name>/package/{component.wasm,backend.json}` directories (used instead of the release index for local development). |
| `FLICK_BACKENDS_INDEX` | Overrides the backends index with another URL or local JSON file path (takes precedence over checkout/`FLICK_BACKENDS_PATH` lookup). |

Any missing backend, incompatible API/IR range, or SHA-256 mismatch stops with `FLICK-P056` before code generation. The compiler never substitutes a different backend.

## WebAssembly build outputs

| Environment | Build output | How to use it |
| - | - | - |
| `wasm/wasi` | A component named `<entry>.wasm` exporting `wasi:cli/run@0.2.0` | Run the command with Wasmtime. |
| `wasm/component` | `component.wasm` with a typed WIT interface | Supply the component to a host that implements the selected world's imports. |
| `wasm/node` | `program.wasm`, `program.mjs`, and a launcher for each entry | Run the launcher with Node.js. |
| `wasm/browser` | `program.wasm` and `program.mjs` | Call the loader's `instantiate` export in the browser with a URL or module bytes and an imports object. |

For a library called by another application, select a WIT world in the manifest. The WIT file or package directory is relative to the project root.

```toml
[build]
environment = "wasm/component"

[target.wasm]
wit = "counter.wit"
world = "counter"
```

For a world declaring `export increment: func(value: s32) -> s32`, give a Flick function of type `Int -> Int` the attribute `@export "increment"`. Run `flick check` to validate the types of exports and reachable imports. Run `flick build` to write `dist/component.wasm`. The built-in worlds `plugin` and `backend` need only the `world` setting. Declare WIT interface imports with `foreign` and a module name of the form `wit:<interface>`.

At component boundaries the Canonical ABI converts records, variants, options, results, lists and strings in both directions. Strings cross as UTF-16. An unpaired surrogate fails validation. Empty strings and lists are valid. The host lifts a synchronous result before invoking `post-return`, which releases the call's temporary storage. Recursive structures can use tables and IDs, as in the compiler's IR snapshot.

The generator supports signed and unsigned 8-, 16-, 32- and 64-bit integers, `Float32` and `Float64`, and checked and wrapping integer conversions. It compiles concrete records, tuples, algebraic data types and pattern matching, strings, lists, bytes, closures with captures, partial application and tail calls.

The Wasm backend supports `storage.local` for `mut` regions, local records with plain and mutable fields, and `Local.Array`. An out-of-bounds `get` or `set` raises `Local.Array.IndexError`, which you can handle synchronously with `try`. A failed write leaves the array unchanged. The backend rejects atomic operations and ownership transfer before writing an artifact. Built-in code that the program does not run requires no storage capability. A function of a built-in module counts only when code the program runs uses it. The module's other top-level values and its instances count once the program uses the module.

Checking covers the code reachable from entries and exports. `FLICK-P012` identifies operations outside the current profile. These include `BigInt` arithmetic, floating-point power and remainder, `Show` for floats and strings, open records, runtime type-class dictionaries whose concrete types have been erased, streaming generators, suspension and effect handlers, and arbitrary FFI. Plugins can use synchronous WIT imports. [Writing a plugin in Flick](../plugins/#writing-one-in-flick)

### Bytes at the boundary of a module

A module and its host share only the memory of the module. A component copies `Bytes` on both sides of each crossing. The host of a core module that `flick/native` builds reads them where they are:

| | From the module to its host | From the host to the module |
| - | - | - |
| Core module (`native/wasm32-node`, `native/wasm32-browser`) | No copy | One copy, by the host |
| Component, as `list<u8>` | Two copies: the adapter makes a buffer, the host reads it | Two copies: the host fills a buffer, the adapter makes a value |

A core module is `module.wasm` and its loader `program.mjs`. The loader exports `bytesOf`, which checks each access:

```js
import { bytesOf, instantiate } from "./dist/program.mjs";

// foreign write from "wit:host" "write"
const write = (at) => bytes.borrow(at, (view) => file.writeSync(view.bytes));
const guest = await instantiate(wasm, { "wit:host": { write } });
const bytes = bytesOf(guest);

const input = bytes.copy(data);
const result = bytes.own(guest["App.encode"](bytes.give(input)));
console.log(result.bytes.length);
result.release();
```

Each call moves its values. An argument of an import and a result of an export belong to the host, which has to release them. An argument of an export and a result of an import belong to the module.

| Function | Use it for | Who owns the bytes then |
| - | - | - |
| `own(address)` | A result of an export, or an argument of an import that the host keeps | The host, until `release` |
| `borrow(address, use)` | An argument of an import that the host only reads | Nobody: the view is released when `use` returns or throws, and a promise that `use` returns does not extend it |
| `copy(source)` | A `Uint8Array` of the host, or a view of any module | The host, until `release` |
| `give(view)` | An argument of an export, or a result of an import | The module, and the view ends |
| `lend(view)` | The same, when the host needs the bytes again | Both: the view stays valid |

- A view has `memory`, `offset`, `length` and `bytes`, a `Uint8Array` of exactly this range. Each use of a view that has ended is a `TypeError`. An address where no live `Bytes` are, or a length that reaches past the end of the memory, is a `RangeError`.
- Keep the view and not the array. Memory that grows leaves its arrays empty, and the next read of `view.bytes` gives another. An array that you use after `release` shows what the module put there since, which nothing can check.
- Only read the array. Other values of the module may have the same bytes.
- Use `own` or `borrow` once for each address that a call gives: each ends one ownership, and a second one would end that of another holder.
- `lend` and `give` refuse a view of another module, and `give` and `release` refuse one inside `borrow`. The refused view stays valid.
- When a function of the host throws, its loans end. What the interrupted call held stays allocated, so go on with a new instance. The same holds after a trap, which also ends a call for which the host gives no more memory.
- A module without imports exports what `bytesOf` needs only when it is built with `--wasm-cabi`.

This is only for `Bytes` that are an argument or a result themselves. Any other value with a heap object, such as a record, a list or an `Option` with `Bytes` inside, or a mutable buffer, crosses as an address with no described layout. The host can pass it back or end its ownership with `flick_release`, and cannot read it.

A module cannot lend a part of mutable storage to its host: an import that takes a `Range` or a `Writer` is `FLICK-P012`, and nothing is written. `wasm/node` and `wasm/browser` refuse an `owned` argument as well, and their loader has no `bytesOf`.

## Storage capability negotiation matrix

Every backend component advertises its verified mutable-storage capabilities in `describe` and re-checks the reached program in both `check-target` and `generate`. Unsupported operations are refused with `FLICK-P012` before output publication; a component never accepts an explicit atomic or zero-copy requirement by substituting a blocking or copying implementation.

| Backend / profile | Verified native capabilities | Pure parallel combinators | Declined (`FLICK-P012`) |
| - | - | - | - |
| `flick/native` (`linux-x86_64`, `linux-aarch64`) | `storage.local`, `storage.confined`, `storage.exclusive`, `storage.borrow`, `storage.atomic`, `storage.publication`, `storage.publication.rc`, `memory.no-alloc` | Work-stealing native thread pool (and `Sequential` / `Workers 1` fallback) | Undeclared capabilities or unsupported private storage |
| `flick/native` (`wasm32*`) | `storage.local`, `storage.confined`, `storage.exclusive`, `storage.borrow`, `memory.no-alloc`, `memory.linear` | Permitted sequential fallback matching oracle | `storage.atomic`, `storage.publication`, `storage.publication.rc` |
| `flick/wasm` | `storage.local`, `memory.no-alloc` | Permitted sequential fallback matching oracle | `storage.atomic`, `storage.transfer`, `storage.publication` |
| `flick/js`, `flick/go` | Target runtime representations (`storage.local` where supported by runtime); `flick/js` also `storage.reuse` | Permitted sequential fallback matching oracle | Undeclared/unsupported low-level storage capabilities |
| External Lua (`bondiano/flick-lua`) & third-party components | Negotiated strictly from each component's pinned `describe` / `check-target` capabilities (prospective external profiles) | Permitted sequential fallback when pure | Any reached storage capability missing from `describe` / `check-target` |

Capability changes alter the backend descriptor and component pin SHA-256, invalidating cached build artifacts. Unreached built-in code demands no storage capability, and older programs that use no storage operations remain valid against components with empty capability sets.

## JavaScript runtime modes

On `flick/js`, the JavaScript runtime mode is independent of component identity:

- `[target.js] runtime = "rt"` (default): compiles against Flick's own `@flick-lang/runtime` kernel with no Effect dependency required.
- `[target.js] runtime = "effect"`: compiles through the `@flick-lang/effect-ts` adapter when a project uses Effect-adapter-backed APIs.

Override the configured runtime for a single command with `--runtime`:

```sh
flick build --runtime rt
flick test --runtime effect
flick run --runtime rt
```

Libraries a project depends on are compiled with the consuming project's effective `runtime`. Reachable uses of Effect-adapter-only bindings when `runtime = "rt"` and `@flick-lang/effect-ts` is not installed fail during preflight (`FLICK-P064`) at the use site rather than at runtime.

## Cache invalidation, watch/dev/test and failure isolation

Every backend generation is keyed by the complete `BuildRequest` and host environment:

- Backend identity, version, and component bytes SHA-256 (`[build.backend]` or `[[backend]]`).
- Selected target, `[build] environment`, active tags, `[build] profile` (`debug` or `release`), and all resolved `[target.<name>]` / CLI options (including `runtime`).
- Lowered IR, source files, foreign inputs, projections, and declared dependencies.
- Pinned host runtime executables (such as Node or Go version and SHA-256) and resolved runtime dependency graphs.

Changing any of these inputs invalidates the build, `flick dev` / `--watch` generation, and `.flick/test/` test generation cleanly:

- **Determinism gate:** cache eligibility requires validated, reproducible generation (two identical independent runs of the guest component); non-deterministic results are rejected.
- **No silent fallback:** a failed component load, handshake mismatch, preflight refusal (`FLICK-P012`), transport error (`FLICK-P013`), or ungranted/failing host tool (`FLICK-P051`/`FLICK-P050`) never silently falls back to native emission and never reuses a stale cached result from another backend or configuration.
- **Atomic publication:** generated artifacts, host tool outputs, stale-file removals and the output manifest are staged beside the output directory and committed in one transaction, so a failed generation leaves earlier published output intact.

## Authoring a third-party backend package

Any language that targets the WebAssembly Component Model can implement a Flick backend by targeting the `flick:backend@0.1.0` world (`flick-backend/wit/backend.wit`):

```wit
package flick:backend@0.1.0;

world backend {
    import inputs;
    export describe: func() -> descriptor;
    export check-target: func(request: build-request) -> result<target-support, list<diagnostic>>;
    export generate: func(request: build-request) -> result<build-result, list<diagnostic>>;
    export package-files: func() -> list<string>;
    export packages: func(
        files: list<project-file>,
        dependencies: list<dependency>,
        options: list<option-value>,
    ) -> packages;
    export flick:command/command@0.1.0;
}
```

### Key contract guarantees

- **Sandboxed pure guest:** `inputs.read` is the only import that gives data. With `spans` a guest can say what it works on, for `--timings`; it gets no time back. WASI filesystem, clock, randomness, network and process APIs are denied and trap if called. Every byte the guest reads must come from the content-addressed request manifest.
- **Explicit handshake & preflight:** `describe` declares exact `[minimum, maximum_exclusive)` ranges for `backend-api`, `ir`, `language` and `runtime-abis`, supported environments/profiles/modes, options, `launch-runtimes`, `host-tools`, foreign metadata and optional `value-abi`. Unsupported IR constructs are refused with source spans in `check-target` (`FLICK-P012`). The preflight gates generation: the host may run `generate` beside it, and a refusal discards whatever `generate` returned.
- **Host tool grants (`[tools]`):** a backend never spawns processes directly. Instead, `BuildResult.steps` declares a DAG of `toolchain-step` records referencing pinned host tools (`node`, `go`, `pnpm`). The project must explicitly grant every tool in `[tools]`:

```toml
[tools]
"example/backend" = ["go"]
```

  An ungranted tool fails with `FLICK-P051` before any step executes. The host hashes the tool executable on `PATH`, rechecks its digest before every step, runs each step in a fresh isolated directory beside the output with a cleared environment, and reads back only declared regular-file outputs (`FLICK-P050`).
- **Launch pins:** `BuildResult.launches` names runnable and test artifacts by artifact ID, optionally paired with a pinned `launch.runtime` (such as `node`) or `none` for a directly executable native binary. Launch runtimes declared in `descriptor.launch-runtimes` do not need a `[tools]` entry, but their executable version, SHA-256 digest and runtime dependency pins are rechecked before every launch.
- **Optional REPL sessions (`flick:backend/session@0.1.0`):** a component may additionally export `world repl-session` (`capability`, `open`, `emit-phrase`) while keeping package version `0.1.0`. The host probes this export dynamically, verifies `emit-phrase` determinism, and drives the returned launcher over a versioned length-prefixed CBOR stdio protocol (`hello`/`ready`, `load`/`loaded`, `eval`/`result`, `interrupt`/`interrupted`, `ping`/`pong`, `shutdown`). The official `flick/js` component implements `session-capability.live` in a persistent Node.js (`--enable-source-maps`) process on Flick's `rt` runtime (`@flick-lang/runtime/rt/repl_session`), the `flick/lua` component implements `session-capability.live` in a persistent Lua 5.1 (`lua51`) or LuaJIT 2.1 (`luajit`) process with incremental chunks, persistent session tables, `<repl:N>` source maps, and host-environment refusals for WoW/LÖVE bindings, and the official `flick/go` component implements `session-capability.replay`, rebuilding the session Go program incrementally with `GOCACHE` and per-phrase generation caching, embedding serializable `let!` values as Go literals so earlier effects do not re-run silently, noticing or refusing non-data `let!` replays under `:set replay-effects <warn|refuse>`, reporting separate build and run timings, and wrapping Go toolchain failures in a single `FLICK-P012` diagnostic. In `flick repl`, `:compare [--backends vm,js,go,lua] [--pure] <expr>` evaluates an expression across `vm` and every selected or available `live`/`replay` backend (literalizing plain-data `let!` bindings, refusing non-data `let!` dependencies, highlighting numeric-policy differences, and exiting non-zero in `--eval` mode on disagreement). Components without this export report `session-capability.none` and are rejected cleanly by `:backend <name>` in `flick repl` while `flick build` continues unchanged.

## Support and version matrix

The portable backend delivery contract versions its surfaces independently (`0.x` contracts do not silently become `1.0`):

| Surface | Current version | Compatibility rule |
| - | - | - |
| Backend WIT ABI (`flick:backend`) | `0.1.0` | Checked against `descriptor.backend-api` range during handshake. |
| Portable IR (`flick-ir`) | `0.28.0` | Checked against `descriptor.ir` range; memory and UI metadata evolve independently of the WIT package version. |
| Contributed commands (`flick:command`) | `0.1.0` | Shared between backends and plugins; plan validation runs before any step executes. |
| Primitive kernel (`flick.kernel`) | `0.1.0` | Checked via `TargetRequest.runtime-abis`; verified by `just kernel` across targets. |

| Consumer or adapter | Role | Delivery path | Supported modes | Environments |
| - | - | - | - | - |
| `flick/js@0.5.0` | Official JS/TS component | CLI Wasmtime host (default) & isolated browser worker (`backend.worker.ts`) | `whole-program` (`per-module` for `inspect`) | `js/node`, `js/browser`, `js/bun`, `js/cloudflare` |
| `flick/go@0.5.0` | Official Go component | CLI Wasmtime host (default for `--target go`) | `whole-program` | `go/native` (`[tools] "flick/go" = ["go"]`) |
| `flick/wasm@0.5.0` | WebAssembly generator | Component in the CLI Wasmtime host | `whole-program` | `wasm/wasi`, `wasm/component`, `wasm/node`, `wasm/browser` |
| `flick/lua@0.1.0` | External Lua component ([`bondiano/flick-lua`](https://github.com/bondiano/flick-lua)) | Explicit `[build.backend]` pin or `FLICK_BACKENDS_PATH` | `whole-program` | `lua/love`, `lua/wow-retail`, `lua/wow-forever`, custom `[host]` |
| Third-party component (`[build.backend]`) | External backend | CLI Wasmtime host (`inputs.read` and `spans`, pinned SHA-256) | `per-module` and/or `whole-program` as declared | Any `<backend>/<host>` declared by `describe` |
| Native Rust `flick_backend::Backend` | Development & parity adapter | In-process Rust tests only (never a silent production fallback) | Matches component contract | Development/parity suites |
| `flick-vm-wasm` | Browser & Node.js VM runtime | `wasm-bindgen` (`wasm32-unknown-unknown`) over `flick-vm` (`--no-default-features --features record-shapes,wasm-region-emit`) | Executes verified `.fvm` images on the Engine, with native code as browser WebAssembly regions | Browser & Node.js hosts with JS callbacks |

## Lua backend repository (`bondiano/flick-lua`)

Because Lua targets are tightly coupled to specific host runtimes, sandboxes, C/FFI APIs, and packaging conventions — such as **World of Warcraft**, **LÖVE 2D**, **OpenResty / Nginx (`ngx_lua`)**, **Roblox / Luau**, and embedded game engines — the `flick/lua` WebAssembly backend component and its reviewed host packages are developed in the open repository [`bondiano/flick-lua`](https://github.com/bondiano/flick-lua):

- **Value ABI (`flick.lua-ffi@0.1.0`):** `Unit` is `true` (never `nil`), `Option`/`Result` are nil-safe tagged values, multi-return tuples and `returns <multi|nil_err|ok_err>` preserve arity and trailing `nil`/`false` via `select("#", ...)`, `this` and `variadic` model Lua colon methods and varargs, nominal handles preserve foreign table/userdata identity and metatables without copying, callbacks use weak-cached adapters (`K.wrap_cb`), `@export "name"` registers host-callable uncurried wrappers on `ns.exports.<name>`, and structural records/ADTs are refused at foreign boundaries (`FLICK-F013`/`FLICK-P012`) unless converted through explicit codecs.
- **Runtime and proved-synchronous optimization:** Cold tasks (`task`/`await`), services and `Layer` memoization, LIFO lexical `scope` finalizers, `Ref`, `Cause`/`Exit`/`Effect` primitives, R9 shared `lazy` cells, `foreign` sync calls with `catch`, and `tail`/`abort`/`control` effect handlers run on portable Lua 5.1. Transitive `SyncAnalysis` lowers proved-synchronous handlers to `K.rt_handle_sync` with pooled context frames and zero coroutine allocations, while `control` handlers use one-shot coroutines with discontinue unwinding and `K.sched.step(dt, budget)` drives cooperative fibers from host frame/timer callbacks without yielding across forbidden C/host boundaries. Unsupported suspending bindings and `ForeignMode::Async` are diagnosed explicitly with `FLICK-P012`.
- **Standard library coverage (`String`, `List`, `Seq`, `HashMap`, `HashSet`):** Every non-locale `String` function (including `to_upper`, `to_lower`, `normalize`, `lines_with_separators`, `strip_margin`, and all identifier case conversions over `String.CaseData` and `String.NormalizeData`), all `List.{Core,Slice,Search,Transform}` functions, `Instances`, and lazy `HashMap`/`HashSet` `from_seq`/`to_seq`/`to_seq_held` functions execute portable Flick bodies on Lua while preserving `@native` fast paths on JS and Go (and VM where adapted), backed by the 12-chunk portable Lua 5.1 primitive kernel (`_flick/lua-kernel/*.lua`) across `debug` and `release` on Lua 5.1.5 and LuaJIT 2.1 (JIT on and `-joff`). `String.to_locale_upper`, `to_locale_lower`, and `locale_compare` remain `host` bindings refused with `FLICK-P012` because embedded Lua hosts carry no ICU or OS locale data.
- **Release optimization, escape scalarization, and Lua VM cost model:** In `--profile release`, `flick/lua` wires Flick's shared portable optimizer with Lua-audited `ReviewedPrimitives`, direct uncurried workers (`__w`), static direct instance methods (`__dm_*`), `@lang` `List.map`/`List.filter` strict loop projections with metamethod-barrier-preserving fusion, flat self-tail loops, 12-reason span-carrying escape scalarization (`__mr`), and Lua VM register/local budget protection (`ProfileBudget`, `CostEngine`) with expression flattening, lexical-liveness slot reuse, guarded outlining, and multi-chunk partitioning.
- **World of Warcraft host package (`packages/wow`):** On `lua/wow-retail` (interface `120105`) and `lua/wow-forever` (interface `16001`), `flick/lua` emits `<AddonName>.toc`, `SavedVariables`, `.xml` assets, addon namespace chunks (`local addonName, ns = ...`), synchronous `@export` wrappers, and `_flick/sourcemap.lua`. `packages/wow` provides flavor-gated bindings (`Wow.Events`, `Wow.Timer`, `Wow.Batch`, `Wow.Pool`, `Wow.Perf`, `Wow.Slash`, `Wow.Security`, `Wow.SavedVars`) and compile-time Blizzard Midnight `@lua "secret"` taint checks.
- **LÖVE 11.5 host package (`packages/love`) & `.love` export:** Binds graphics, image, input, audio, filesystem, timer, window, event, and Box2D physics (`Contact (s : Region)` non-escaping borrows), `Owned`/`Shared` LIFO `Pool`s, `Love.Cache` (`ResourceCache` with alias-safe invalidation + opt-in `FrameGuard` hot-callback diagnostics), `Love.Buffer` (`DenseBuffer` AoS and zero-per-entity-allocation `Soa2D` SoA), opt-in `@when "lua && love && ffi"` `Love.FfiBuffer` (`PackedSoa2D` over `love.data.newByteData` + `:getFFIPointer()`), `Love.Batch` (`QuadAtlas`, persistent `SpriteBatchBuffer`/`MeshBuffer` dirty invalidation, default order-preserving passes, and opt-in layer/atlas coalescing), and deterministic `.love` archive generation (`format = "love"`).

### Installing and pinning `flick/lua`

Download `component.wasm` and `backend.json` from [`bondiano/flick-lua` releases](https://github.com/bondiano/flick-lua/releases) and pin `[build.backend]` in `flick.toml`:

```sh
mkdir -p backends
curl -fsSL https://github.com/bondiano/flick-lua/releases/download/v0.1.0/component.wasm \
  -o backends/lua-component.wasm
curl -fsSL https://github.com/bondiano/flick-lua/releases/download/v0.1.0/backend.json
```

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[tools]
"flick/lua" = ["luajit", "lua"]

[build]
environment = "lua/love"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
dialect = "luajit"
```

When developing against a local clone of `bondiano/flick-lua`, set `FLICK_BACKENDS_PATH=/path/to/flick-lua/backends` to let `--target lua` and `flick repl --target lua` resolve `backends/lua/package/component.wasm` directly.

### Example: LÖVE 2D game (`packages/love`)

Pull `love` from `bondiano/flick-lua` via `git` + `subdir` and enable deterministic `.love` packaging:

```toml
schema-version = 1

[project]
kind = "app"
entry = "Game.Main"

[dependencies]
love = { git = "https://github.com/bondiano/flick-lua", tag = "v0.1.0", subdir = "packages/love" }

[tools]
"flick/lua" = ["luajit"]

[build]
environment = "lua/love"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
dialect = "luajit"
format = "love"
archive = "space-swarm.love"
identity = "space_swarm"
title = "Space Swarm"
width = "800"
height = "600"
assets = ["assets"]
```

```flick
module Game.Sim exposing (ArenaBounds, arena, init_swarm, tick_swarm)

import Love.Buffer as Buffer exposing (BufferError, Soa2D)

type alias ArenaBounds = { min_x : Float; max_x : Float; min_y : Float; max_y : Float }

arena : ArenaBounds
let arena = { min_x = 0.0; max_x = 800.0; min_y = 0.0; max_y = 600.0 }

init_swarm : Unit ->{} Result BufferError Soa2D
let init_swarm () =
  match Buffer.new_soa2d 512 with
  | Err e -> Err e
  | Ok soa ->
    let _ = Buffer.soa_push soa { id = 1; x = 120.0; y = 200.0; vx = 90.0; vy = 60.0; flags = 1 }
    Ok soa

tick_swarm : Soa2D -> Float ->{} Result BufferError (Int, Float)
let tick_swarm soa dt = Buffer.soa_step_bounded soa dt arena
```

Build the `.love` archive with `flick build --profile release` (`dist/space-swarm.love`) and run unit tests on LuaJIT with `flick test`.

### Example: World of Warcraft addon (`packages/wow`)

Pull `wow` via `git` + `subdir` and configure `.toc` metadata under `[target.lua]`:

```toml
schema-version = 1

[project]
kind = "app"
entry = "RaidPulse.Main"

[dependencies]
wow = { git = "https://github.com/bondiano/flick-lua", tag = "v0.1.0", subdir = "packages/wow" }

[build]
environment = "lua/wow-retail"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
addon-name = "RaidPulse"
addon-title = "RaidPulse"
addon-version = "0.1.0"
saved-variables = ["RaidPulseDB"]
```

```flick
module RaidPulse.Main exposing (install_player_watch)

import Ref
import Wow.Events as Events exposing (Bus)

install_player_watch : s -> Bus -> Ref Int ->{} Unit
let install_player_watch addon_scope bus aura_updates =
  Events.subscribe_unit_scoped addon_scope bus "UNIT_AURA" "player" (fun _unit ->
    Ref.update aura_updates (+ 1)
  )
```

`flick build --profile release` writes `dist/RaidPulse.toc` and ordered Lua chunks ready to copy into `World of Warcraft/_retail_/Interface/AddOns/RaidPulse/`.

### Example: Custom embedded hosts (OpenResty / Nginx, Roblox / Luau)

For hosts outside LÖVE and WoW — such as **OpenResty / Nginx (`ngx_lua`)** on LuaJIT 2.1 or **Roblox / Luau** and embedded C/C++ game servers — define a small `[host]` package (or bind host globals directly) with `flick.lua-ffi` and `@export`:

```toml
# packages/openresty/flick.toml
schema-version = 1

[package]
name = "openresty"
version = "0.1.0"
flick = ">=0.5, <0.6"
when = "lua && luajit"

[package.abi]
"flick.lua-ffi" = "^0.1.0"

[project]
kind = "lib"

[host]
name = "openresty"
backend = "flick/lua"
tags = ["nginx"]
```

In OpenResty (`nginx.conf`), load the chunks listed in `dist/chunks.txt` into one shared module table `ns` during `init_by_lua_block` and call `@export` handlers per request:

```lua
-- nginx.conf: init_by_lua_block / content_by_lua_block
local ns = {}
for chunk in io.lines("/srv/app/dist/chunks.txt") do
  assert(loadfile("/srv/app/dist/" .. chunk))(nil, ns)
end

-- Inside content_by_lua_block:
ns.exports.handle_request()
```

For sandboxes without `io`/`loadfile` (such as Roblox `ModuleScript` hierarchies or embedded game sandboxes), bundle or `require` each module chunk in the deterministic topological order recorded in `dist/chunks.txt`, passing the shared `ns` table (`chunk(nil, ns)`). See [`docs/custom-hosts.md`](https://github.com/bondiano/flick-lua/blob/main/docs/custom-hosts.md) and [`docs/backends/lua-profiles.md`](https://github.com/bondiano/flick-lua/blob/main/docs/backends/lua-profiles.md) in `bondiano/flick-lua` for `nullable`, `returns multi`, `returns nil_err`, and custom global API snapshot setup.

### Interactive Lua REPL (`flick repl`)

Inside a project pinning `flick/lua` in `[build.backend]` (or with `FLICK_BACKENDS_PATH` set):

```sh
flick repl --target lua
```

- `flick inspect --emit output App.Main` — inspect emitted Lua chunks (`--profile release` for optimized output).
- `:backend lua` — switch an active REPL session to Lua 5.1 / LuaJIT while replaying session bindings.
- `:compare --backends vm,lua <expr>` — evaluate `<expr>` across `vm` and `lua` side-by-side.

## HTTP servers on the VM

On `--target vm`, `Http.Server.serve` starts a listener the VM owns. It
needs a `flick` built with the `http` Cargo feature, which the default
build has; a `flick` built without it rejects a program that calls `serve`
with `FLICK-P012` at the target check of `flick run`, `flick build` and
`flick test`, and of `flick check` in a project that targets `vm`, before
the program starts. The server
speaks HTTP/1.0 and HTTP/1.1 over TCP; HTTP/2, TLS, streamed bodies and
the HTTP client are not on the VM yet.

The listener is not driven by an asynchronous runtime: an acceptor thread
and up to four worker threads, as many as the machine has cores, wait on
nonblocking sockets of the Rust standard library. The acceptor hands each
connection once to the worker with the fewest. A worker reads and frames
the requests of its connections and runs each one in one of two places:

- **On a worker VM**, when the VM certifies the handler as the server
  starts. Every function the handler, its captures and the globals it
  reads can reach must run only operations a worker can do on its own:
  no `Ref` or lazy value among the captures and no `Ref`, lazy value,
  arena, host service, console, clock, random or environment access,
  timer, fiber, deferred, or effect of the caller's context in the code.
  Each worker then loads the same immutable snapshot of the handler,
  aliases intact, into a private heap, initializes the globals the
  handler reads once, and runs requests one by one in batches of
  instructions, so its other connections keep moving.
- **On the VM that called `serve`**, otherwise. Workers hand requests to it
  through a bounded inbox; it runs each on a fiber, so a handler that
  shares state through a `Ref` sees every request.

A run that bounds its fuel, stack, wall time or heap keeps every request
on the VM that called `serve`, within those bounds. Both places run the
same callback on the same request, so a response does not depend on where
it was made. Each request starts in the effect context
`serve` was called in, and the router gives the handler its path
parameters as a request-local `Http.Router.RouteContext`. A hot swap of the
handler over `repl --attach` moves the server's requests to the owner VM,
which runs the new code.

A connection persists across HTTP/1.1 requests, pipelined ones answered in
order, and across HTTP/1.0 requests that send `Connection: keep-alive`; an
idle persistent connection stays open until the server closes. The limits
of a listener:

| Limit | Value | When it is reached |
| - | - | - |
| Live connections | 128 | The next connection is answered `503 Service Unavailable` and closed. |
| Request head | 2 s from its first byte; for the first request, from the connection | A partial head is answered `408 Request Timeout` and the connection closed; a new connection that sent nothing is closed. |
| Request body | 10 s after its head | `408 Request Timeout`, then the connection closes. |
| Body inactivity | 2 s between bytes | `408 Request Timeout`, then the connection closes. |
| Requests waiting for the owner VM | 128 | The next request is answered `503 Service Unavailable`. |
| Head and body size | 64 KiB and 16 MiB | `400 Bad Request`, then the connection closes. |

When the scope of the server closes, by returning, by a typed failure or
by an interruption, the listener stops accepting and reading new requests
at once. Running requests finish within `gracefulShutdownTimeout`, 20
seconds by default, and their responses say `connection: close`; idle
connections close and partial requests are cancelled. When the period ends,
what still runs is cancelled: a fiber of the owner VM is interrupted, and a
worker interrupts its callback between instruction batches, so its frames
unwind and its finalizers run. The scope then waits for every thread of
the listener, and no task, thread or socket of the server is left.

`flick run --target vm` interrupts the main fiber on `SIGINT` and `SIGTERM`,
so its scopes close and their servers stop as above; the process exits with
130 or 143, and a second signal ends it at once. A program with nothing
left to run waits for that signal there, as `Effect.never` does on JS and
Go.

## WebAssembly VM runtime (`flick-vm-wasm`)

`flick-vm` builds cleanly for `wasm32-unknown-unknown` (both with default features and `--no-default-features`) without pulling OS-only or native-codegen runtime dependencies (`tokio`, `hyper`, `wasmtime`, `wasmparser`, `libffi`, `rustix`, or `mio`). The `flick-vm-wasm` crate exposes a `wasm-bindgen` `VmSession` and `ReplVmSession` for browsers and Node.js:

- **Byte-buffer images:** `load_image(bytes)` verifies and links `.fvm` images from `Uint8Array` buffers, and `save_image()` snapshots live session state back to `Uint8Array`.
- **The Engine's native code as browser WebAssembly regions (`wasm-region-emit`):** `flick-vm-wasm` emits the same core WebAssembly integer-loop and pure-region modules via pure-Rust `wasm-encoder` (`default-features = false`) and instantiates them synchronously through the host browser or Node.js `WebAssembly.Module` + `WebAssembly.Instance` engine once a lazy compile-cost threshold is met (the module shares the memory of the VM, works on its heap in place, and imports the VM's own exports as `"flick_vm"`). Enabled by default (`native: true` in session config, toggleable via `set_native_enabled(bool)`), with `region_stats()`, `active_region_handles()`, live `swap_definitions_from_image(...)` invalidation, deterministic `Drop` cleanup of JS module handles on hot swap, unload, reset, and shutdown, and transparent fallback to the interpreted Engine bytecode on guard failure, trap, or deep recursion.
- **Sandboxing and limits:** `VmSession` enforces the same capability sets (`CapabilitySet`) and resource limits (`fuel`, `heapBytes`, `wallTimeMs`, `maxStackDepth`) as native `flick-vm`, with `wallTimeMs` backed by JS `performance.now()`. Default sessions start with the untrusted preset (pure computation and console only).
- **JS host callbacks:** embedders plug optional JS callbacks via `set_host_callbacks` for `writeStdout`, `writeStderr`, `currentTimeMillis`, `currentTimeNanos`, `monotonicTimeNanos`, `randomNext`, `envVar`, `envVars`, and capability-gated `fetch` (requiring `"net"`).
- **Single-threaded cooperative stepping:** `start_eval(module, name, mainProtocol)` begins an evaluation that advances in bounded fuel slices via `step(fuel)` (returning `yielded`, `completed`, `limitExceeded`, or `faulted`). Calling `abandon()` unwinds open scopes and runs LIFO finalizers without leaking heap slots or corrupting the session for subsequent evaluations.

### Host-only OS cases on `wasm32`

Because `wasm32-unknown-unknown` has no OS filesystem, process table, or native threads, the following host features are gated behind `native-host` and are unavailable on `wasm32`:

- Native filesystem services (`Host.File`, `Host.FileSystem`).
- Child process spawning (`Host.Process`).
- Persistent Node `HostBridge` foreign calls (`ForeignCall` still enforces capability checks before reporting an unsupported operation).
- Background OS job threads (`:bg`, `:jobs`, `:kill` in interactive REPL sessions).
- Direct OS environment, current-working-directory, and system TZif zoneinfo file reads (environment lookups on `wasm32` come exclusively from installed JS `envVar`/`envVars` callbacks; IANA timezone lookup uses UTC when no OS zoneinfo files exist).

Core language semantics (ownership, reference counting, effects, fibers, scopes, finalizers, and sandbox enforcement) are identical between native `flick-vm` and `flick-vm-wasm`; `flick-model` and the Lean formalization in `formal/` are unaffected.

## Migration examples

### 1. Migrating legacy `[build]` and `[js]` settings to `[target.js]`

Legacy keys under `[build]` (`emit`, `emit-dts`, `effect`, `promise-facade`, `schema-aot`, `ui`) and `[js]` / `[js.dependencies]` fail with `FLICK-P057`. Replace them with `[build] target` and `[target.js]`:

Before:

```toml
[build]
emit = "ts"
emit-dts = true
effect = "effect"
promise-facade = true

[js.dependencies]
left-pad = "^1.3.0"
```

After:

```toml
[build]
target = "js"

[target.js]
typescript = true
declarations = true
runtime = "effect"
promise-facade = true

[target.js.dependencies]
left-pad = "^1.3.0"
```

### 2. Switching between `rt` and `effect`

To move an existing Effect project onto Flick's default `rt` runtime (or verify compatibility before changing `flick.toml`), first test a single invocation with `--runtime rt`:

```sh
flick check --runtime rt
flick test --runtime rt
```

Once preflight reports no reachable Effect-adapter-only bindings (`FLICK-P064`), update `flick.toml` and keep `@flick-lang/runtime` in `package.json`:

```toml
[target.js]
runtime = "rt"
```

To opt into the Effect adapter for a project that uses Effect-backed modules such as `Stream`, set `runtime = "effect"` and add `@flick-lang/effect-ts` to `package.json`:

```toml
[target.js]
runtime = "effect"
```

### 3. Pinning an external backend (`[build.backend]`)

To pin an external backend component (such as `flick/lua` from [`bondiano/flick-lua`](https://github.com/bondiano/flick-lua) or a custom backend that runs a host tool):

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[build]
environment = "lua/love"

[build.backend]
id = "flick/lua"
version = "0.1.0"
sha256 = "df5f328a67f0a5198f6f6ae007c0aaeeda218cfc7b5d60e6990f9228d5ec8087"
component = "backends/lua-component.wasm"

[target.lua]
dialect = "luajit"
```

If the custom backend declares build-time `ToolchainStep` records (for instance invoking `go` or `node`), grant the exact tool under `[tools]`:

```toml
[tools]
"example/backend" = ["go"]
```
