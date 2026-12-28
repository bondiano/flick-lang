# Environment inventory before backend extraction

An environment combines backend and platform. This inventory distinguishes
the current native CLI, the browser compiler and the explicit component path;
it does not claim that the official emitters already ship as components.
`go/native` is the current registry spelling for the Go environment.

## Current support

| Boundary | JS on Node (`js/node`) | JS in a browser (`js/browser`) | Go (`go/native`) |
| --- | --- | --- | --- |
| Language types and operations | Shared parser/checker/IR; JS layout and runtime | Same checker and JS emitter; actual host APIs depend on the browser bundle | Shared checker/IR; reachable unsupported constructs report `P012` during emission |
| Numbers | Int/Float/BigInt rules in the [numeric policy](numeric-policy.md) | Same JS numeric representation and kernel helpers | Matching helpers, including division by zero and Float equality |
| Standard library | RT kernel; optional Effect adapter supplies additional integrations | Browser-compatible kernel/adapter bundle; Node-only APIs are unavailable | `flickrt` plus selected Go package sources and binding tables |
| Host services | Explicit `Host.*` services and live layers; legacy ambient APIs also remain | Browser host capabilities only; no filesystem, Node process or database connection in the playground sandbox | Go runtime providers; explicit layers and external integrations require their implementations |
| Foreign module resolution | npm, relative JS files, globals; declared adapters handle callbacks and result/receiver conventions | Browser-resolvable imports/globals and explicitly bundled dependencies; a Node import is not made portable by typechecking | Known binding tables, or a relative binding with its sibling `.go` file; arbitrary npm/global exports have no automatic Go form |
| Foreign adapter forms | Supports the declared JS receiver, catch, optional, variadic and callback forms | Same JS emission, subject to sandbox and available APIs | Relative foreign `catch`, receiver, optional, variadic and adapted callback forms currently report `P012` |
| Build | Native CLI emits JS or TS modules, `.iface`, optional declarations and source maps | `flick-wasm::Session.emit` emits a single analyzed module and its builtin closure in memory; it is not a project/package build API | Native CLI emits a whole-program Go module per entry/test suite and invokes host `go build` |
| Run and test | CLI uses Node; RT and Effect modes are separate settings | Playground runs a disposable worker; browser tests use the existing browser harness, not CLI `run/test` | CLI uses the generated executable, including test reporter/filter/jobs/seed behavior |
| Source locations | JS/TS source maps and UTF-8 source spans; editor positions use UTF-16 conversion | Playground compiler converts diagnostics/editor offsets to UTF-16; worker reports retain browser source mapping behavior | Generated `//line` directives for own modules; builtin source provenance is not currently merged into that table |
| External tools | Node; package manager for install; TypeScript tools for their relevant checks | Browser and wasm-bindgen compiler bundle; no process spawning from the compiler guest | Go toolchain and module dependencies; a cached pure app can build without downloading unrelated modules |
| Cleanup | Runtime handlers, finalizers and cancellation tested on RT and Effect | Same runtime contract while the worker is alive; terminating the worker is process disposal, not proof of user finalizer execution | Fiber/runtime cleanup tested against the shared fixtures; process termination similarly has host limits |

The current browser compiler statically links the JS emitter. It neither loads
an official backend component nor implements the R3d browser loader. Its
default builtin surface also includes APIs that a browser cannot execute;
the reduced build removes whole Node/server modules, not every unsupported
use. A successful common check is therefore not a promise of browser execution.

`Host.fl` supplies explicit console, clock, randomness, environment and argument
services with replaceable layers. It has not removed the ambient entry points:
for example, `Platform.stdout_line`, `Platform.env` and `Platform.args` still
have empty runtime rows, and `Console`/`Random` retain default services. An
empty runtime row therefore does not establish absence of host access. The
environment preflight cannot rely on service rows alone for those existing
bindings. `tests/run/effect/host_services.fl` checks explicit live/fake layers;
it does not prove that every host API has been migrated.

## Independently specified boundaries

| Boundary | Existing accepted/rejected evidence and implementation anchors |
| --- | --- |
| Shared language behavior | `tests/language/` assertions; `tests/run/portable.txt` selects JS/TS/Go debug/release cases with expected output; `flick-model/tests` checks its supported fragment |
| Effect/RT availability | `flick-core/src/build/capability_tests.rs` accepts supported and unreachable unused bindings, rejects reachable adapter-only bindings at their use, including re-exports and initialization |
| Foreign typing and trust | `tests/check/{pass,fail}/ffi/`, `flick/tests/cli/ffi_forms.rs`, `flick/tests/cli/lsp_editor/foreign.rs`; a `foreign pure` declaration remains the binding author's promise |
| Go foreign emission | `codegen/go/foreign.rs` and `codegen/go/tests.rs` cover mapped and missing bindings; `tests/run/codegen/abi.{fl,go,mjs}` pins a portable local binding |
| Go run/test/cache behavior | `flick/tests/go_main.rs` checks real executables, restoration, exits/signals, matching failure reports and output after cleanup |
| Browser compilation and execution | `flick/tests/cli/wasm_demo.rs`, `docs/test/compiler.test.ts`, `docs/test/loader.test.ts` and `docs/e2e/`; shared invalid programs retain diagnostics, worker isolation is tested separately |
| Browser-only APIs | `tests/check/fail/ui/browser.fl` pins browser/server UI boundaries; those checks are not general package-target preflight |
| Source maps and positions | `flick-core/tests/features.rs`, `flick/tests/unicode_path.rs`, `flick/tests/cli/wasm_demo.rs`, `flick/tests/cli/lsp_editor/`; Go uses the `//line` path in `codegen/go/mod.rs` |
| Component selection | `flick/tests/backends.rs` checks literal third-party build/run/test, profile/cache/offline behavior, version/digest/target rejection and guest diagnostics |
| Native LLVM profiles (`#494`, `#2537`, `#2542`) | `just conformance-native`, `just conformance-llvm-wasm`, and `flick/tests/backends/llvm_wasm_migration.rs` verify `native/linux-x86_64`, `native/wasm32`, `native/wasm32-node`, `native/wasm32-browser`, `native/wasm32-wasi`, and `native/wasm32-component` (including WIT/WASI/plugin/`storage.local`/`@no_alloc` parity and offline rollback to `flick/wasm`) in `debug`/`release`/offline/cache modes, T2 diagnostics, and `native/linux-aarch64` ELF64 cross-codegen (native AArch64 execution remains skipped on `x86_64` hosts; see [native-profile.md](native-profile.md) and [wasm-profile.md](wasm-profile.md)) |

This table names evidence; it is not a claim that every suite was rerun for a
documentation change. Check outcomes belong in the PR that changes behavior.

## Environment selection, tags, and preflight

Each backend descriptor publishes its base `tags` (for example `["js"]` or
`["go"]`), selectable `axes` (`runtime` with `rt`/`effect`, `adapter` with
`effect-adapter`, `cgo` with `cgo`), and built-in `environments` (`js/node`,
`js/browser`, `js/bun`, `js/cloudflare`, `go/native`). Library packages may
declare `[host]` (`name`, `backend`, optional `requires`, and `tags`) to
provide additional `<backend>/<host>` environments whose `requires` condition
is validated against the backend's active tags (`FLICK-P065`).

When a project selects a target or `[build] environment = "<backend>/<host>"`
(and always during builds), shared environment preflight runs in `flick check`,
IDE analysis and `flick build`:

- Condition tags in `@when "<cond>"`, `[package] when = "<cond>"`, and
  `[host] requires = "<cond>"` are checked against the combined backend and
  loaded host vocabulary (`FLICK-P066` at the unknown tag span).
- Reachable uses from entries, runners, eager initializers, or active public
  library exports that depend on a module or package whose `when` condition is
  false — or on an Effect-adapter-only JS foreign without `effect` or
  `effect-adapter` — report `FLICK-P064` at the use site with the path from
  entry. Unused imports and unreachable functions do not fail.
- When `[build] environment` is set, reachable gated effects (`Db`, `Database`,
  `Server`) without a root handler for that environment still report
  `FLICK-E020` at the requiring expression; local `provide` handlers discharge
  the requirement.

`TargetRequest` carries the resolved active `tags` and optional `host-package`,
and `BuildRequest` carries `package_targets` and std `root_handlers` for the
selected environment. Host tool availability remains `FLICK-P015` / `FLICK-P029`.

## Build profiles and native LLVM policies

`--profile` (or `[build] profile` in `flick.toml`) selects a predictable
tradeoff between edit latency and runtime optimization while preserving
existing `debug` and `release` defaults, manifests, and cache keys:

| Profile | Default target | Flick IR passes | LLVM IR (`opt`) | Target machine (`llc`) | Debug info | Link / LTO |
| --- | --- | --- | --- | --- | --- | --- |
| `debug` | Project target | Reference (`false`) | `O0` (`verify`) | `O0` | `full` | `none` |
| `dev` | `vm` when `--target` omitted (no LLVM required) | Reference (`false`) | `O0` (if forced native) | `O0` | `full` | `none` |
| `fast` | Project / `--target` | Optimized (`true`) | `O1` | `O1` | `full` | `none` |
| `release` | Project / `--target` | Optimized (`true`) | `O2` | `O2` | `line-tables` | `none` (opt-in `--lto thin`) |
| `max` | Project / `--target` | Optimized (`true`) | `O3` | `O3` | `none` | `thin` on ELF, `none` on `wasm32` |

- **Ordinary Go comparison profile:** `release` (`O2`, no LTO, deterministic
  without training data) is the preselected ordinary profile for combined
  build-and-execution comparisons against `go build` (`#2547` / `#2527`).
- **Orthogonal overrides on `flick/native`:** `--llvm-opt O0|O1|O2|O3`,
  `--llc-opt O0|O1|O2|O3`, `--debug-info full|line-tables|none`,
  `--lto none|thin|full`, and opt-in `--pgo-profile <path>` can be set
  independently on CLI or under `[target.native]`.
- **Cache keys and diagnostics:** the active profile and all resolved backend
  options enter `BuildCommand::key`; changing any profile or option cleanly
  invalidates cached artifacts without reusing another profile's output. Source
  diagnostics and safety/cleanup checks remain identical across all profiles.
- **Unsupported capability refusal:** `wasm32-unknown-unknown` explicitly
  refuses `--lto thin|full` and `--pgo-profile` with `FLICK-P012`.
- **Determinism:** omitting `--pgo-profile` produces deterministic builds
  without any external training data.
