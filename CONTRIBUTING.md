# Contributing to Flick

Bug reports, small examples and documentation improvements are welcome.
Use [issues](https://github.com/bondiano/flick-lang/issues) to report a
problem or discuss a change. The [testing guide](./docs/src/content/docs/contributing/testing.md)
describes the test suites and their fixture formats, and
[implementation decisions](./docs/src/content/docs/contributing/implementation-decisions.md)
the architecture of the compiler.

For agent-assisted work, start with [AGENTS.md](./AGENTS.md), the
[validation matrix](./docs/agents/validation.md) and the
[compiler change workflow](./docs/agents/compiler-workflow.md).

## Setup

Install the [pinned Rust toolchain](./rust-toolchain.toml), Node.js
**24.18.0 or newer** and **pnpm 12.16.1**. Go 1.23 or newer is needed only
for the Go target (`--emit go`, `just go-test`), and Lean 4 (the version in
[`formal/lean-toolchain`](./formal/lean-toolchain)) only for the proofs in
[`formal/`](./formal/README.md). Browser compiler builds (`just wasm`,
`just e2e-js`) also use Binaryen **133** for duplicate-function elimination;
the pinned Nix dev shell supplies it (`nix develop`), or build it with
`nix build .#binaryen`. Development also uses
[`just`](https://just.systems/), `cargo-machete` and, for `just e2e`,
[`cargo-nextest`](https://nexte.st/) (the Nix dev shell has them all):

```sh
cargo install cargo-machete --version 0.9.2 --locked
cargo install cargo-nextest --locked
pnpm install --frozen-lockfile
just lint   # fmt --check + clippy -D warnings + cargo machete + no IIFE closures
just test
just check  # lint + test
just e2e    # runtime tests + compiled programs on Node
just bundle-size  # browser bundles against their gzip budgets
just ratchet  # budgets only go down against origin/main; a looser one needs a `reason`
```

Use the Node version pinned in [`.tool-versions`](.tool-versions) for golden
e2e checks. CI reads the same file. The Go Intl tables and localized DateTime fixtures
were generated with that version's ICU; another ICU can spell valid locale
errors and time-zone names differently.

## Crates

| Crate | Purpose |
| - | - |
| [`flick-core`](./flick-core/) | Shared compiler, proof/contract solver and language-server core (`L0`–`L6` internal layer DAG) |
| [`flick-diagnostics`](./flick-diagnostics/) | Source files, spans and diagnostics: codes, explanations, fixes and their renderings |
| [`flick-syntax`](./flick-syntax/) | The lexer and parser: a lossless concrete tree and its AST view |
| [`flick-ir`](./flick-ir/) | Portable typed IR (`0.28.0`), ownership/memory IR, binary/JSON codecs and structural validator |
| [`flick-spec`](./flick-spec/) | State machines read from the typed IR: terms, rules and graph, for tools that draw or check them |
| [`flick-explore`](./flick-explore/) | Runs a state machine by its description: the scenarios of a `spec` block |
| [`flick-ffi`](./flick-ffi/) | Bindings generated from `.d.ts` declarations and the check of reviewed bindings |
| [`flick-pretty`](./flick-pretty/) | Wadler-style layout pretty printer shared by the formatter and code generators |
| [`flick-plugin`](./flick-plugin/) | Authoring SDK and `flick:plugin@0.7.0` WIT world for compiler and IDE plugins |
| [`flick-backend`](./flick-backend/) | `flick:backend@0.1.0` and `flick:command@0.1.0` component contracts, manifests and CBOR wire payloads |
| [`flick-wasmtime-host`](./flick-wasmtime-host/) | Shared Wasmtime engine config, combined memory/table limits, fuel/epoch cancellation, trap descriptions and component pin checks |
| [`flick-backend-support`](./flick-backend-support/) | Portable release optimizer, constant folder, layout engine, specialization, decision trees and `flick.kernel` tables shared by emitters |
| [`flick-backend-js`](./backends/js/) | Sandboxed `flick/js` component emitter, JS FFI adapter and TypeScript content mapper |
| [`flick-backend-go`](./backends/go/) | Sandboxed `flick/go` component emitter over `flickrt` and embedded `go:ffi` package inspector |
| [`flick-backend-wasm`](./backends/wasm/) | WebAssembly emitter for WIT components, WASI commands and Node/browser modules |
| [`flick-vm`](./vm/flick-vm/) | In-process `.fvm` virtual machine: the Engine (`engine`, register bytecode, optionally with native code), Reference (`reference`, the reference-counted oracle), shared `stdlib` kernel and live hot swap |
| [`flick-vm-c`](./vm/c/) | Thin C99 ABI wrapper (`cdylib`, `staticlib`, `rlib`) around `flick_vm::embed` for C/C++ embedding |
| [`flick-vm-wasm`](./vm/wasm/) | Browser/host-embeddable `wasm32` build of `flick-vm` with fuel-sliced cooperative stepping |
| [`flick`](./flick/) | The `flick` CLI, language server, REPL driver and Wasmtime component host |
| [`flick-wasm`](./flick-wasm/) | The compiler and IDE core built for the in-browser playground |
| [`flick-model`](./flick-model/) | Reference checker and interpreter of the core and runtime calculi in [`docs/formal/`](./docs/formal/) |

Crate extraction decisions and rebuild measurements live in
[docs/architecture/crate-splits.md](./docs/architecture/crate-splits.md).

The integration tests of `flick`, `flick-core` and `flick-model` are one test
binary per crate (`tests/cli/`, `tests/compiler/`, `tests/model/`), so the
compiler is linked once: a new suite is a file there and a `pub mod` line in
its `main.rs`. A file directly under `tests/` is a binary of its own; keep that
for a suite a recipe selects by name or one that must run alone.

## Cargo features

`flick-core` enables all compiler capabilities by default; the native `flick`
crate keeps that complete configuration. Compiler-only consumers can select
capabilities with `--no-default-features --features <names>`.

| Cargo feature | Capability |
| - | - |
| `ide` | Editor queries, projections and retained editor metadata. |
| `native-project` | Project discovery, TOML/FFI-policy parsing, installed packages, disk-cache contracts and pnpm adapters; published `.iface`, `package.json` and publication fingerprints; source maps; documentation comments in the built-in sources. Activates `toml`, `semver` and `sha2`. |
| `contracts` | Verification of function contracts in `PureTotalV2`: `flick prove` and `project::prove`. Type checking of `require`/`ensure` and detection of statically false preconditions (FLICK-T148) remain enabled without this feature. |
| `embedded-std` | The implicit source packages inside the binary, for a host without packages. |

Shared in-memory project/configuration types, `Host`-backed source loading,
type checking, diagnostics with their fixes in both renderings, TypeScript
output, both debug/release profiles, typed content addresses with their
canonical CBOR and the host-provided verified `ContentStore` with its
in-memory `MemoryHost` are available without defaults.
Without `native-project`, build-time lexing removes documentation comments
from the built-in sources, not user-program documentation or string contents.

`flick-wasm` disables the core's default features.
Use `just wasm` or `just docs-wasm` for this smaller browser compiler.
Build the package separately: Cargo unifies dependency features in workspace
builds, where the native CLI enables the complete core.

For a reduced builtin surface, build `flick-wasm` with `--no-default-features`.
This removes `File`, `Runner.Node`, `Ui.Server`, `Runner.Cloudflare`,
`Http.ServerError`, `Http.ServerRequest`, `Http.ServerResponse`, `Http.Multipart`,
`Http.Platform`, `Http.Middleware`, `Http.Router`, `Http.Server`, `Http.StaticServer`,
`HttpApi`, `Rpc`, `Server`, `Config`, `Otlp`, `Prometheus`, `DevTools`, `Cli.Prompt`
and `Cli`. Whole-module removal also removes their mixed client APIs, including
`Rpc.call`, `HttpApi.call` and nonsecret `Config` operations. `Platform`, SQL,
Effect/UI and HTTP-client modules remain; unavailable `cli` and `server fn`
syntax reports a diagnostic rather than reaching lowering.

`just feature-check` checks isolated feature combinations with strict Clippy;
`just feature-test` exercises the compiler's capability boundaries.
Both are included in the existing lint/test recipes.

## Standard-library source packages

The compiler core is in `packages/core`. The implicit source packages are
listed in dependency order in `flick-core/src/implicit_packages.rs`. Each owns
its `src/modules.txt` and any Go binding tables under `src/go`. Keep source
ownership, build inputs and coverage checks together when moving a module.
Public Flick module names remain independent of the source package name.

`FLICK_STD_PATH` still points at `packages/std`; the other implicit packages
are read from sibling directories. Copy the complete set for an override or a
test fixture. A release installs and locks each package from its compiler's
`std-v<version>` tag and `packages/<name>` subdirectory. Source packaging does
not make the optional Effect adapter a requirement of an RT-only program;
conditional foreign-binding metadata decides which runtime families it uses.

## Primitives and runtime contracts

No new primitive, runtime helper, or standard-library binding may observe the
storage identity of a Flick data value (ADT, unboxed/untagged type, structural
record, or tuple) or the written field order of a structural record. Any
operation that constructs, decodes, transforms, or iterates structural records
must produce or traverse labels in canonical order (`Record.labels`, with JS
array-index keys ascending first, then UTF-16 code units). Internal caches
keyed by identity (such as `WeakMap`, pointer equality, or `Object.is`) may
change cost only, never an observable result. Explicit mutable cells (`Ref`,
`RcRef`, `ScopedRef`, `Atom`) and foreign values have identity by design.

## Documentation site

The Astro/Starlight site in `docs/` serves English at `/` and Russian at
`/ru/`. The custom homepages live in `docs/src/pages/`; documentation lives
in `docs/src/content/docs/`, with matching Russian paths under `ru/`.
Keep translated code examples identical and preserve reference URLs.

Every ```` ```flick ```` block of those pages must check on its own
(`cargo test -p flick-core --test corpus docs_examples_check`; imports are
taken on trust, not loaded). Declare the names a fragment uses on hidden
lines: a line that is `#` alone or starts with `# ` is compiled without that
prefix and left off the page, as rustdoc does. `flick ignore` only parses a
block, for syntax that does not compile yet; `flick fail` must report an
error, for an example of one; `flick fail T003` or `flick fail std/Q001`
pins its diagnostic code. Give both locales the same hidden lines and
markers. `flick check --fix <page>.md` writes the safe fixes into the default
blocks of a page, keeping hidden lines hidden, and `just docs-fix` into those
of every page, as a syntax change rewrites the corpus. `flick keep` checks a
block like a default one but leaves it as written, for an example that
shows on purpose the long form a lint would shorten.

English is the original of each page, except under `spec/`, where the
Russian text is. A translation records in its frontmatter `source_hash`, the
hash of the original it was made from; `node docs/scripts/parity.mjs`
(part of `pnpm -C docs test`) reports a page without its pair and a
translation whose original has changed since. After bringing a translation
up to date, record it with
`node docs/scripts/parity.mjs --stamp docs/src/content/docs/ru/<page>.md`
(a translated chapter of the specification is `docs/src/content/docs/spec/<page>.md`).

The main entry points are Start, Handbook and Reference. `/play/` runs a
single Flick module in an isolated browser worker and shows its real debug or
release JavaScript and `.d.ts`, with the WebAssembly build of the compiler
core. Its examples are files in `docs/src/playground/examples/`, run by
`docs/test/examples.test.ts`. The tour's order is `docs/tour/index.json`: a
lesson shows its own `docs/tour/<chapter>/<page>.fl` (with a `.stdout` when it
runs), an example of the gallery, or an exercise of `docs/exercises/`, beside
the text of `tour/<page>.mdx`. `docs/test/tour.test.ts` checks the index
against the files and pages and runs each program; `docs/e2e/tour.spec.ts`
walks the tour in a browser. A lesson's program runs by itself once typing
pauses, except code that came from a link. The courses' order is
`docs/course/index.json`: each lesson lists its exercises, and each exercise
has a page `course/<topic>-<nn>.mdx`; the contents page shows this browser's
progress with the Flick widget `docs/src/widgets/Progress.fl`.

Interactive widgets are Flick programs: `docs/src/widgets/` owns search,
theme controls, the live homepage example and code copying;
`docs/src/playground/` is the playground, with a small entrypoint
(`Playground.fl`), model (`State.fl`), actions (`Actions.fl`), layout
(`View.fl`), and components (`Toolbar.fl`, `Editor.fl`, `Results.fl`).
`Dom.fl` contains browser ports. TypeScript is limited to mounting and
browser/compiler/worker interop. `Ui.Dom` mounts browser roots; widget
event policies remain in Flick. The sandbox supplies the bundled runtime,
not arbitrary npm packages, Node filesystem access or database connections.

The header and editor render their initial Flick views on the server and
hydrate them in place; native text entered before startup is preserved.
The UI mounts before background loading starts. WASM initialization,
checking and builds run in `compiler.worker.ts`; user programs run in a
separate disposable worker. Canceled queued checks are never dispatched;
an already-running pure WASM call finishes without applying stale output.
Syntax highlighting loads independently through Shiki's JavaScript engine
and the existing Flick grammar. Flick renders safe token spans over a
native textarea; selection, caret, scrolling and resize remain native.
The ambient wave runs without a header toggle and honors reduced motion.

The generated package API lives in ignored `docs/.generated/`, outside the
handwritten translation/doctest tree. `pnpm -C docs build` and `dev` first run
`docs/scripts/api.mjs`: it invokes `flick doc --std --check-examples`, checks
public doc-comment examples with real imports, and wraps the resulting Markdown
for both locales. It does not parse signatures or create a doc JSON model.
Rebuild the native compiler after changing `flick doc`; `FLICK_BIN` can select
another build. Source links use the checkout's Git revision.
`just wasm-plugins` also builds the Rust and Flick versions of the typed-DSL
example and checks both against the same consumer. `just plugin-bench` measures
their release components using the [plugin benchmark](tools/plugin-bench/README.md).

`docs/astro.sidebar.mjs` owns section labels and translations;
`docs/src/styles/custom.css` owns the shared visual tokens. Geist is
self-hosted with its license under `docs/public/fonts/`.

After installing workspace dependencies, build and preview the complete
site (including its static Pagefind search index):

```sh
pnpm -C runtime build
pnpm -C packages/effect-ts build
just docs
pnpm -C docs preview
```

For live development, run `just docs-dev`: it builds the playground's
compiler and the native one, then starts `pnpm -C docs dev`. Flick compilation is asynchronous, and Vite's
server/client passes reuse builds for the same source state. Restart the
dev server after rebuilding the native compiler.

Use the production preview to check search; its index is generated during
the build. Search uses Pagefind's supported main-thread mode: its 1.5
blob-worker initializer loses the absolute index URL. Revisit this when
upgrading Pagefind; it does not affect program-worker isolation.
`pnpm -C docs test` exercises linking and executing a real compiled program.

## Releases

A tag `vX.Y.Z` runs `.github/workflows/release.yml`: it checks that every
package carries that version, runs CI, builds the `flick` archives for
macOS, Linux and Windows, publishes `@flick-lang/runtime`, `@flick-lang/effect-ts` and
`@flick-lang/astro` to npm and creates the GitHub release. Record the
changes in [`CHANGELOG.md`](./CHANGELOG.md) first.
