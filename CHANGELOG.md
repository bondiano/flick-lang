# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

- A hot intrinsic of a VM plugin may take records of `Int`s: a native
  region passes each record's fields, in the order of their labels, as
  `i32` parameters of the plugin's core wasm function, without crossing into
  the component.
- A VM plugin function may take a record whose fields are `Unit`, `Bool`,
  integers or floats: the plugin declares it as the compiler shows it and
  gets its fields one by one, sorted by label, on both tiers. The sample
  `vm/tests/plugin-bytes` binds `mix : Mix -> Bytes -> Bytes` directly.
- `flick build --target vm --store <dir>` pins each entry's program and its
  image in a content store and prints its root; `flick run --target vm
  --store <dir> --program <root>` runs that program from the store alone,
  after its sources change or go. A build that a crash or power loss cut
  short leaves a miss, never another program: the next build with `--store`
  writes what is missing and removes the staging files that killed builds
  left more than an hour ago.
- **Breaking** for backends, plugins and published packages. The checked
  `@inline` hint travels with its function: the portable IR carries it as
  the optional `inline` of a value (`prefer`, `always` or `never`), every
  copy specialization makes of a function keeps it, and a published
  `.iface` (schema 53) records it in the summary of each exported value. A
  private function's hint stays out of the interface, and a selected
  `@native` binding has none. An IR or interface without the field reads as
  unannotated; an unknown value is malformed. No optimizer reads the hint
  yet, so generated code does not change. Rebuild backend components and
  packages built for the previous IR and interface versions.
- `@inline`, `@inline always` and `@inline never` before the signature or the
  `let` of a top-level Flick function are checked hints, no longer unknown
  attributes (`FLICK-S014`). A malformed or misplaced hint is `FLICK-S032`, a
  second hint of one function `FLICK-T112`, and a hint before a declaration
  that is no Flick function with a body `FLICK-T113`. A plugin can no longer
  declare an attribute named `inline`. The hint does not change generated code
  yet.
- A GADT constructor context may hold a quantified constraint,
  `| (forall a. Eq a => Eq (f a)) => K (f Int) : T f`: building the value
  stores a dictionary function, and a branch on it assumes the constraint.
  A premise of a quantified constraint may itself be quantified once;
  deeper nesting is `FLICK-T116`. A nested `forall` in a quantified head
  stays `FLICK-T002`, now with a safe fix to the flat form.
- **Breaking**. Evidence a matched value holds is never merged with other
  evidence: when it and an assumption or an instance both serve one
  constraint, the branch reports `FLICK-T115`. A branch on a constructor
  holding a plain constraint whose superclass is quantified, in a function
  that also assumes that quantified constraint, reported nothing before;
  drop the assumption.
- **Breaking**. The portable IR is `0.27.0`: `Constraint` has an optional
  quantified form (`quantified`, its binders and premises). Backend
  components and plugins built for `0.26.0` are rejected by version;
  rebuild them and their pins.
- **Breaking**. VM plugins pass `Bytes` as buffers in the plugin's memory:
  `flick:vm-plugin` 0.1.0's `value` carries a `buffer` in `bytes` and in the
  new `owned-bytes`, and `runtime` exports `adopt`, `take` and `release`.
  The Engine lends a buffer, or moves it when nothing else holds its bytes,
  so a call copies no bytes; Reference copies them into each call. A
  `vm-guest` plugin implements `flick_plugin::vm_guest::Plugin` and exports
  it with `flick_plugin::export_vm_plugin!`; `PluginHost` adds `adopt`,
  `take` and `release`. Rebuild plugin components and their pins.
- `Plugins::copies` of `flick_vm::plugins` counts the copies of `Bytes` and
  `String` payloads that calls into VM plugins make, and the bytes copied,
  beside `Plugins::boundary_calls`. `vm/tests/plugin-bytes` is a VM plugin
  package over byte buffers, the baseline of the plugin call path.
- `flick run --target vm` links the VM plugins that packages ship.
  `[package] vm-plugin = "<dir>"` names a directory with `component.wasm`
  and its pin `vm-plugin.json`. Before `main` starts, each plugin is checked
  against its pin, its exported world, its imports and the program's
  bindings; a failed check is `FLICK-P035` naming the package. `run` also
  applies `capabilities`, `allow-capability` and `deny-capability`, as flags
  or in `[target.vm]`, which only `--exe` builds applied before.
- **Breaking**. A VM plugin component that imports anything but the types
  of `flick:vm-plugin` is refused when it loads, rather than trapping when
  it calls the import. `execute_main_with_plugins` of `flick_vm::reference`,
  `flick_vm::engine` and `flick_vm::engine::native` takes the program's
  arguments and an optional console sink.
- `FLICK-T039` warns above four parameters by default, including on foreign
  bindings, anonymous functions, class methods and service operations.
  Set `[lint] max-params` or name an individual function under
  `[lint.max-params-by-function]` for fixed external signatures.
- **Breaking**. `Cli.flag`, `Http.ClientRequest.make_with`, `Crypto.pbkdf2`
  and `Route.path` group related arguments into records. Rebuild with the
  matching runtime adapters.
- **Breaking**. The Flick plugin SDK groups arguments to `Quote.binding`,
  `Ir.fold_bodies` and the `complete`, `hover` and `derive` class methods.
  Standalone `derive` hooks take a request record. Regenerate the entry
  module after migrating. WIT exports keep their positional arguments.

## 0.3.0 — 2026-12-05

The third public release. Before 1.0 a minor release may break programs:
the **Breaking** section lists what to change, and `flick fmt`,
`flick check --fix` and `flick migrate numbered-placeholders` rewrite most
of it.

### Language

- **Canonical functions:** operator sections `(+)`, `(* 2)`, `(10 /)`,
  expression sections `(_.price * 0.9)` and `(_2 - _1)` with numbered
  placeholders, and a bare `not` stand for the functions they spell, with
  the same types, effects and code.
- **Multi-clause functions:** a `fun` can open with pattern clauses,
  `| Some x, Some y -> …`, the comma separating curried arguments.
- **`use p <- e`** passes the rest of a block to `e` as a callback.
- **Field accessors:** `.address.city` and optional steps `.?address.?city`
  are functions; release builds inline known projections, also across
  modules through versioned summaries in the IR.
- **Record spread:** `{ ...r; x = value }` composes records in source
  order, the rightmost field and its type winning.
- **Type-level computation:** kind signatures and `type let` functions
  over types, rows, records, exact numbers and symbols, reduced by one
  evaluator; a recursive `type let` must decrease one of its arguments.
- **Native types:** `@native when js || go` after the variants makes a type
  the backend's own where the condition holds, its constructors the Flick
  representation elsewhere (`FLICK-F016`, `FLICK-F017`).
- **Inference:** a function applied where it is written takes its
  argument's type, as `(fun h -> h ()) say` does.

### Tooling

- **The VM target.** `--target vm` runs programs in process on register
  bytecode, with integer loops and pure regions compiled through Cranelift,
  effects, fibers, layers, scopes and HTTP servers. `flick build --target vm
  --exe` builds standalone executables, and the release archives ship
  `flick-vm`, which runs `.fvm` images. The VM saves and loads images,
  hot-swaps definitions with typed state migrations, sandboxes sessions,
  runs on wasm32, and takes plugins that add intrinsics, host functions and
  passes.
- **The REPL.** `flick repl` evaluates phrases on the VM, JS or Go with line
  editing, completion, typed holes, `:fix`, code views (`:js`, `:go`, `:ir`,
  `:bc`), `:time`, `:alloc`, `:profile`, `:compare` and images; `--listen`
  serves editors and `--attach` joins a running VM. The site has a browser
  REPL whose sessions are shared by link.
- **`flick/wasm`:** a backend for WASI commands, WIT components and core
  modules with a JavaScript loader for Node.js and browsers; typed Flick
  compiler plugins build as components.
- **Go and JavaScript output:** whole-program specialization, Go structs
  for closed records, unboxed slices, tuples and ADTs on typed paths,
  direct bindings of Go packages, FFI callbacks (`FuncRef`) and `@export`
  host names; release builds evaluate more known code at compile time.
- **Standard library:** `OrderedMap`, `OrderedSet`, `PriorityQueue`, the
  `.fln` format with a Schema-driven codec, and Flick bodies for `String`,
  the list functions, `HashMap`, `HashSet`, `BigDecimal`, `Chunk` and
  `NonEmpty`, so a backend needs fewer native primitives.
- **Editor:** fixes of every safe problem in a document, a selection or the
  project; proof goals and terms at the cursor; completion, hover and
  expansion of sections; conversion of a `match` to clauses.
- **Plugins** declare their block heads, watched files, derives and checked
  `@attributes` on declarations, variants and record fields.
- **`flick upgrade`** updates a compiler and `flick-vm` installed with
  `install.sh` on macOS and Linux.

### Breaking

- **Record updates:** `{ r with x = value }` is `{ ...r; x = value }`.
- **Numbered placeholders:** `_1`, `_2`, … are placeholders, never names
  (`FLICK-S020`…`S022`); `flick migrate numbered-placeholders --write`
  renames old ones.
- **Shortest functions are required:** `[lint] short-functions =
  "require"`, the default, makes a `fun` that a shorter form spells an
  error (`FLICK-T097`) with a safe fix, which `flick fmt` and
  `flick check --fix` apply; `"warn"` or `"off"` keeps the old forms.
- **Lua** is no longer in this repository: its backend is
  [bondiano/flick-lua](https://github.com/bondiano/flick-lua), pinned with
  `[build.backend]`.
- Interfaces (`.iface`), the IR (`0.21.0`), the plugin protocol (`0.6.0`)
  and the backend components have new versions: rebuild dependencies and
  plugin components with 0.3; older plugin components report `FLICK-P035`.

## 0.2.0 — 2026-11-24

The second public release. Before 1.0 a minor release may break programs:
the **Breaking** section lists what to change, and
`flick check --fix --only <codes>` rewrites most of it.

### Language

- **Function contracts:** `where require … ensure …` on a function is
  type-checked by every build and verified by `flick prove` in a decidable
  fragment of pure integer and data code (`FLICK-T087`…`T089`). `flick prove`
  also checks the proof modules of a project's proof root.
- **Refined types** are a block of `std`; `T.prove v` builds one without a
  runtime check where the compiler proves the check from the facts of the
  path, and exported invariants cross modules.
- **Effect handlers:** `effect E =` with `tail`, `abort` and `control`
  operations, handled by `try … with`; `Async` marks what may suspend.
- **GADTs**, **enums** (`untagged type`), default signatures,
  `deriving Generic` and derives written as plugins.
- **Local mutation and loops:** `let mut`, `loop`, `while`, `for`, labeled
  `break`/`continue`.
- **New forms:** `lazy { … }`, `let lazy` and suspended `~` parameters;
  `defer`/`errdefer`; `let … else`; `result { … }`; `orelse`; `<|`, `>>`,
  `<<`; string holes `"\{x}"`; sets of services and errors in rows
  (`...Orders`, `-Log`).
- **Fixed-width numbers:** `Int8`…`Int64`, `UInt8`…`UInt64`, `Float32`.
- **Errors of a row:** `match` takes apart a value of `Errors {…}`, and one
  error fits where several are expected.
- **Type inference:** local functions need no signature and are generic;
  class instances are resolved with inferred variance.
- **Regions** are checked by use, with soundness proved in Lean for the
  reference core; several holes the formal rules close are now errors.

### Tooling

- **Backends are WebAssembly components.** The official `flick/js` and
  `flick/go` backends ship as pinned components; `--target js|go` selects
  one, and a backend declares its own options, templates, package commands
  and runners. Third-party backends use the same interface.
- **Plugins:** `std` ships `sql`, `cli`, `server`, `codec`, `ui`,
  `component`, `refined`, `suite`/`test` and the derives as plugin blocks.
  Plugins can check calls, rewrite the IR, rewrite emitted files and load
  files of other languages (`load = ["proto"]`). Plugins may be workspace
  plugins, with granted file, network and environment access.
- **FFI:** inline foreign code and preambles, `@native` overrides over Flick
  fallback bodies, backend-declared adapter metadata, and foreign modules
  that ship with a library.
- **Testing:** `suite`/`test` blocks with `.skip`/`.only`, hooks, timeouts,
  fixtures, `test.each`, typed matchers (`expect x |> to.equal y`) and test
  companions that see a module's private declarations, alike on Flick's
  runtime, the Effect adapter and Go.
- **Flick's own runtime** is the default for JS: Console, HTTP values and
  servers, RPC clients, serializable atoms, routes and streamed markup run
  without the Effect adapter. The playground runs on it too.
- **Performance:** saved checked modules between runs, a faster Go target
  (direct instance calls, unboxed fields, allocation-free `Option`),
  release-time evaluation of closed pure code and lazy-cell rewrites proved
  equivalent in Lean.
- **Editor:** incremental LSP with background analysis, rename of class
  methods across a workspace, completion ranked by expected type, and fixes
  for captured `let mut` and missing services.

### Breaking

- **Host services:** the standard library names what it uses
  (`Host.Console`, `Host.Clock`, `Host.Random`, `Host.Environment`,
  `Host.Arguments`, `Host.Process`); UI roots need `Host.BrowserLive`.
  `flick check --fix --only E002` adds them to rows.
- **Plugin blocks need no import**, but `import … exposing (plugin …)`
  written for 0.1 is `FLICK-R012`, which `--fix` removes.
- **Tests:** `Test.expect` takes the value it checks; the old form is
  `Test.check`. `suite` and `test` are reserved at the start of a top-level
  declaration.
- **Syntax:** `lazy` is a keyword (`Schema.lazy` is `Schema.suspend`);
  braces after `then`/`else` hold statements (`FLICK-T074`); `ui` children
  stand one by one without a list (`FLICK-T073`); `from_result (Err e)` is
  `Fail.fail e` (`FLICK-T075`).
- **CLI:** backend-specific build flags became backend options with
  `--target`; `[build] effect = "none"` is gone.
- **Server functions** outside a browser take their server from
  `Server.with_origin`, not `FLICK_SERVER_URL`.
- **Layers and regions:** a layer's build and lazy layer refs require
  `Fiber.Provided`; `Scope.current` is no longer exposed; `LogLevel` is an
  enum.
- Interfaces (`.iface`), the IR and the plugin and backend interfaces have
  new versions: rebuild dependencies and plugin components with 0.2.
## 0.1.0 — 2026-11-03

The first public release: [CHANGELOG-0.1.md](CHANGELOG-0.1.md).
