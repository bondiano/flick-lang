# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

### Language and libraries

- **Storage only its owner may use.** A function or `task` that captures a
  value whose type is not `Send` (a `Ref`, a `Local`, a mutable record, a
  value of a type variable) holds storage that only its owner may use. Only
  the written qualifier `^{}` rules it out; a bare function type and every
  other written qualifier admit it. So a closure that keeps a cell no longer
  fits `(Unit -> Int)^{}` (`FLICK-G001`), code under `^{}` is `Send` and
  `Share` when what it captures is, and code typed `^{s}` or `^c` is never
  `Send`. No function is `DeepImmutable`. Interfaces move to version 57.
- **`Owned` fields are `Send`.** An `Owned` record refuses a function or
  `task` field without `^{}` and an opaque handle whose module publishes no
  `Send`, such as `ScopedRef` (`FLICK-T117`). Write `(A -> B)^{}` for code
  an owner keeps.
- **`MutableArray`.** A fixed-length array that outlives a `mut` block, with
  the bounds of `Local.Array`. Its bindings share each write, and it cannot
  cross to another fiber.
- **Standard library.** `EqHash.with`, the `Schema` builders `unsafe_case`,
  `suspend`, `recursive`, `unsafe_literals` and `unsafe_refined`, and the
  `Route` builders `path`, `words` and `nested` take their functions under
  `^{}`. `EqHash` is `Share`; `HashMap`, `HashSet`, `TxHashMap`, `TxHashSet`,
  `PureCodec`, `Codec` and `FieldCodec` are `Share` when their parameters
  are (`HashMap` and `HashSet` also `Send`, the codecs only under `^{}`);
  `Schema`, `Url` and `Form` are `Share`; `EqHash.Canonical`,
  `Sql.Pg` and `Sql.Sqlite` are `DeepImmutable`. `Cache` claims nothing yet
  (#2363).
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
- **Static reservations.** `Static.area` reserves writable storage and
  `Static.table` read-only data before the program runs, once per instance
  of the program: a Go process, a JavaScript runtime or a VM session fills
  each one before `main`. Either may only be the whole body of a top-level
  `let`, with a known location, a constant layout and constant elements
  (`FLICK-T138`). `Static.claim` leases an area to the claiming scope
  without waiting, or fails at once with `Claimed`. The lease is a
  `BufferPool.Lease`: `BufferPool.borrow` and `release` work on it, and the
  scope returns it when it closes without a release. `Static.get` and
  `Static.length` read a table without effects. `Arena.read_only_flash`
  names read-only flash, which only a table accepts and every current
  target refuses with `FLICK-T133`. The VM, JavaScript and Go run
  reservations; direct Wasm refuses an area with `FLICK-P012`, and `.fvm`
  save refuses one. The IR moves to 0.33.0 for the static area intrinsic,
  so backend components built for 0.32.0 are refused.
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

- **Storage capabilities of the code a program runs.** A built-in function
  demands a storage capability only when code the program runs uses it;
  before, every function of a built-in module the program reached counted.
  A program that reached `Codec` without calling `Codec.transform_sync` no
  longer needs `storage.local`, so a backend without it builds it again
  instead of failing with `FLICK-P013`. A built-in module's other top-level
  values and its instances still count once the program uses the module.
  The IR moves to 0.33.0, so backend components built for 0.32.0, which
  count the old way, are refused.
- **Plugin protocol `0.7.0`.** `flick:plugin` moves from `0.6.0` to `0.7.0`,
  adding `Decl::{Service, Error, Class}`, effectful `Ty::Function`, open
  `Ty::Row` tails, `Ty::Captured`, `Expr::{Provide, RecordSpread}`, and
  `project-facts` → `BuildRequest.projections` (`InputKind::TargetFacts`).
  Rebuild external WASM plugins against `0.7.0` (`FLICK-P035` rejects older).
- **Damaged caches.** Saved modules, their input records, the files of the
  built-in modules, plugin results, backend descriptors, answers about
  packages and digests of tools now carry a checksum over their kind, key
  and bytes, as build cache entries do. An entry with a changed byte, one cut
  short or one saved under another key is made again instead of used; before,
  such an entry could change what a build emitted. `--timings` lists each
  rejected entry under `Rejected as damaged:`. Existing cache files are made
  again once.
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
- **Watches in a shared browser session.** The host of a shared REPL
  session calculates its watches once and sends guests the whole list after
  every change, as the terminal's `watch/changed` does; a guest that joins
  late or reconnects gets it on joining. A guest's **Source** shows the
  host's watches read-only, its `:watch` and `:unwatch` run on the host, and
  leaving restores the guest's own pane and watches.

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

The second release: [CHANGELOG-0.2.md](CHANGELOG-0.2.md).

## 0.1.0 — 2026-11-03

The first public release: [CHANGELOG-0.1.md](CHANGELOG-0.1.md).
