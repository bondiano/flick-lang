# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

### Language and libraries

- **Budgeted arenas.** `Arena.make_in` reserves a byte budget from an
  explicit `Arena.allocator` of a location (`Arena.managed_memory`,
  `Arena.linear_memory`, `Arena.internal_ram` or `Arena.external_ram`).
  `Arena.place` keeps a value in a slot and `Arena.buffer_in` builds a
  mutable buffer of fixed-width scalars with `Arena.read`, `Arena.write` and
  `Arena.copy_out`. Each request costs its padding, its payload and a
  16-byte slot record on every target; a request that does not fit fails
  with `Exhausted` and changes nothing. Requests, reads and writes need
  `State`, as `Ref.set` does. The VM, JavaScript and Go allocate in
  managed memory. A build for JavaScript or Go refuses another location
  with `FLICK-T133` at its witness, the VM refuses it at run time with
  `Unsupported`, and direct Wasm refuses arenas with `FLICK-P012`. The IR
  moves to 0.31.0 for the new arena intrinsics, so backend components built
  for 0.30.0 are refused.
- **Buffer pools.** `BufferPool.make_in` reserves a fixed number of equal
  fixed-width buffers in a budgeted arena in one request. `BufferPool.acquire`
  leases a free slot to the acquiring scope without waiting, or fails at once
  with `Exhausted`; `BufferPool.release` returns it. A `Lease` is linear, and
  the scope that acquired it returns it once when it closes without a
  release. `BufferPool.borrow` lends the slot's elements to a callback, as
  `borrow_owned` does; `FLICK-T134` reports a slot that outlives the
  callback and `FLICK-T135` a use of the lease while it is lent. Slots are
  filled once, and a reacquired slot keeps what its previous holder wrote.
  Leasing allocates nothing. The VM, JavaScript and Go run pools; direct Wasm
  refuses them with `FLICK-P012`. The IR moves to 0.32.0 for the pool
  intrinsics, so backend components built for 0.31.0 are refused.
- **Provider lists.** `[lint] provider-lists` (`FLICK-T141`, an error by
  default) reports a `provide` block whose body is only another `provide`
  block. Its safe fix writes the providers as one list,
  `provide a, b { body }`, which runs the same; `flick fmt` and
  `flick check --fix` make it. Set the key to `"warn"` or `"off"` to keep
  nested blocks.
- **Evaluation order in JS and Go.** Operands run in the order they are
  written, as the language specifies, also where a build reads them in
  another order: in release JS, the `String` functions that act on their
  last argument (`slice`, `join`, `replace_all`, `contains`,
  `starts_with`, `ends_with`, `split`), `Option.with_default` over
  `List.get`, piped `Int.max` and `Int.min`, and unpiped `List.contains`;
  in Go, `xs ++ [x]` and, in release builds, `List.fold_left f init xs`.
  Before, an effect or defect written first could happen second.

### Tooling

- **Damaged caches.** Saved modules, their input records and the files of
  the built-in modules now carry a checksum over their kind, key and bytes,
  as build cache entries do. An entry with a changed byte, one cut short or
  one saved under another key is checked or lowered again instead of used;
  before, such an entry could change what a build emitted. `--timings` lists
  each rejected entry under `Rejected as damaged:`. Existing cache files are
  made again once.
- **Quarantined store objects.** A `run --target vm --store … --program`
  that finds an object damaged moves it to `cas/v1/quarantine`, where it is
  kept for a week, and fails with `FLICK-P012`, which now says to build again
  with `--store`.
- **Pinned code by hash.** `flick build --target vm --store` also pins each
  value an entry's module exports that has closed code and prints its
  `<group>:<member>` reference. `flick run --target vm --store <dir> --code
  <ref> -- <args>` loads that code into a fresh VM from the store alone and
  calls it with Flick literals, after its whole closure resolves and the image
  keeps the contract its program pins; an old reference keeps its old code.
- **Remote content store.** `FLICK_STORE_REMOTE_POLICY` names an operator's
  JSON file with an HTTPS `endpoint`, a `namespace`, the object kinds to
  `upload` (none by default) and an optional `token_env`. Pinned VM programs
  then fetch the objects their store lacks, check each against its address
  before keeping it, and send only the listed kinds. A damaged answer is a
  miss, a server that does not answer within five seconds is not asked again
  in that run, and without the policy, or with `--offline`, nothing is sent.
- **Browser source pane and watches.** **Source** in the browser REPL opens
  a pane holding one module, `Scratch`: a save that checks becomes the next
  accepted revision, phrases use it after `import Scratch`, and a save that
  does not check leaves the accepted revision as it was. A re-save that
  breaks committed phrases is refused with the terminal's hot-reload report
  until **Save anyway** reloads the session, replaying its declarations and
  losing `let!` bindings. `:watch`, `:watches` and `:unwatch` pin
  expressions over it, computed in a fresh VM after every accepted save,
  with the terminal's line format and purity rules.

### Breaking

- **Browser share links and autosave.** A share link and the autosaved
  session now carry the source pane's text and watches; neither has a
  version. Links made before this change no longer open, and a session
  autosaved before it is not restored. A link or reload brings the pane back
  unsaved: nothing in it runs until **Save**, and phrases from the first one
  that uses `Scratch` wait for **Run**.

## 0.4.0 — 2026-12-19

To upgrade a 0.3 project, update existing official package and runtime pins
to `0.4.0`. Run `flick migrate explicit-std` to preview new dependencies and
imports. Apply them with `flick migrate explicit-std --write`, then run
`flick install` and `flick check --fix`. Review the
[breaking changes](#breaking) below before rebuilding.

### Language and libraries

- **Ownership.** The checker tracks moves and borrows on each control-flow
  path. An `affine` value can be used at most once and a `linear` value
  must be consumed. `Dup` and `Discard` express those permissions in generic
  code. Mutable records support checked writes and fresh shallow updates.
- **Local state.** Local code can fail with typed errors and call functions
  that pass through its service row. `Local.Array` checks reads and writes.
  The standard library adds bounded buffers and checked indices.
- **Conversions.** `TryInto` supports fallible conversions. A `From`
  instance supplies the corresponding `Into` conversion, and `?` can
  convert a propagated `Result` error with a single `From` step.
- **Classes.** Superclasses and GADT constructors can carry quantified
  constraints. A premise may itself be quantified once (`FLICK-T116`
  for deeper nesting). `flick check --fix` flattens nested `forall`
  binders in a constraint head. Instances can derive via a named strategy.
- **Type-level programming.** Core adds logic, lists, grids, sets and text
  parsing. The editor shows type-level definitions and reduction steps.
- **Function hints.** `@inline`, `@inline always` and `@inline never` on
  top-level functions survive specialization and publication. The compiler
  checks placement and duplicates but does not yet optimize based on them.
- **Networking and data.** JS and Go servers support WebSockets. The SQL
  plugin checks SQLite queries, and VM builds with SQLite enabled can run
  them through `Vm.Sqlite.fetch` and `Vm.Sqlite.apply`.

### VM and tooling

- **REPL.** Debug VM phrases in the terminal and browser. In a project,
  inspect dependencies with `:deps`, `:dependents` and `:impact`, refresh
  pure expressions on reload with `:watch`, and run tests against the
  accepted revision with `:test`. VS Code, Zed and Emacs can connect to
  the project REPL.
- **Embedding.** Rust and C hosts can embed the VM and supply callbacks.
  The VM can call C libraries on Linux, macOS and Windows. New hosts
  support native graphics, input and mobile apps.
- **Reproducible runs.** `flick build --target vm --store <dir>` pins each
  program and its image and prints its root. Run the saved program after
  its sources change with `flick run --target vm --store <dir> --program <root>`.
- **VM plugins.** In the default `dev` runtime, `flick run --target vm`
  links plugins declared by source dependencies with `[package] vm-plugin`.
  It checks pins, imports, bindings and capabilities before `main`. Plugin
  functions accept records of scalars in label order. Hot intrinsics can
  take records of `Int`s directly. See `vm/tests/plugin-bytes` for an
  example and `Plugins::copies` for payload copy counts.

### Breaking

- **Dependencies.** Projects must declare `std` and the official packages
  they use in `[dependencies]`. Import modules outside the prelude
  explicitly. The migration above updates manifests and imports together.
- **Assertions.** Replace `let assert` (`FLICK-T027`) with `let … else` or
  `match`, or set `no-let-assert = false` under `[lint]` for internal
  invariants. Use `flick inspect <module> --emit defects` to trace potential
  defects.
- **Instances.** Remove same-type `Into` and `From` instances. Use a named
  function or a distinct nominal target to change a value. If matched
  evidence overlaps a quantified assumption (`FLICK-T115`), remove the
  redundant assumption from the signature.
- **Record arguments.** Update calls to `Cli.flag`, `Http.ClientRequest.make_with`,
  `Crypto.pbkdf2` and `Route.path` and rebuild with matching runtime adapters.
  `FLICK-T039` now warns above four parameters by default. Set `[lint] max-params`
  or use `[lint.max-params-by-function]` for fixed external signatures.
- **Plugin SDK.** Pass records to `Quote.binding`, `Ir.fold_bodies` and the
  `complete`, `hover` and `derive` methods. Standalone `derive` hooks take
  a request record. Regenerate the entry module. WIT exports keep their
  positional arguments. Rename any plugin attribute called `inline`.
- **VM tiers.** Replace tiers 0, 1 and 2 with `--vm-tier reference`,
  `--vm-tier engine --native off` and `--vm-tier engine` respectively.
  Use `--tier` for VM builds. Rust embedders should use `reference`,
  `engine` and `engine::native`. Their `execute_main_with_plugins` functions
  now take program arguments and an optional console sink.
- **VM plugin ABI.** Only type imports from `flick:vm-plugin` are allowed.
  `bytes` and `owned-bytes` carry buffers in plugin memory. Implement
  `adopt`, `take` and `release` on `PluginHost`. Guest plugins implement
  `flick_plugin::vm_guest::Plugin` and use `flick_plugin::export_vm_plugin!`.
- **Build artifacts.** Portable IR `0.28.0` carries quantified constraints
  and inline hints. Published interfaces use schema 53. Rebuild packages,
  backend components and plugins with 0.4 and refresh their pins.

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
