# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

- **The VM serves HTTP.** `flick run --target vm` serves `Http.Server.serve`
  from listener threads the VM owns: up to four workers per listener run
  handlers the VM certifies on private VMs, others run on the VM that
  called `serve`, with the same responses as on JS and Go. Listeners keep
  connections alive, limit connections (128), request heads (2 s), bodies
  (10 s) and body pauses (2 s), and drain within `gracefulShutdownTimeout`
  when their scope closes. `SIGINT` and `SIGTERM` interrupt the program's
  main fiber. A `flick` built without the `http` feature rejects HTTP
  servers with `FLICK-P012` before the program runs.

- **Plugins of the VM.** A component of the world
  `flick:vm-plugin/vm-plugin@0.1.0` adds intrinsics, host functions and
  bytecode preparation passes to `--target vm`; a program binds them with
  `foreign … from "plugin:<id>"`. The VM checks each binding's type against
  the plugin's signature when it links them, runs a pass twice and verifies
  what it returns, and a native region of tier 2 runs an intrinsic's core
  wasm instead of crossing into the component. Components are pinned as
  backend components are, the sandbox's `plugins` capability denies them,
  and the wasm32 VM runs them through jco. `flick run` does not load them
  yet.

- **`flick upgrade`.** On macOS and Linux, installations made with `install.sh`
  can update the compiler and `flick-vm` together by running `flick upgrade`.

- **Multi-clause functions.** A `fun` can open directly with pattern-matching
  clauses. In `| Some x, Some y -> …` the comma separates two curried
  arguments. Supplying the last argument selects the first matching row
  whose guard succeeds. A pair in parentheses is one argument.

- **Breaking: canonical functions.** `_1`, `_2`, … are numbered placeholders,
  never names (`FLICK-S020`–`FLICK-S022`); `flick migrate
  numbered-placeholders` renames old names spelled that way. Operator
  sections `(+)`, `(* 2)`, `(10 /)` and expression sections `(_.price * 0.9)`
  and `(_2 - _1)` stand for the functions they spell, with the same types,
  effects, captures and order of evaluation, and build to the same code.
  `[lint] short-functions = "require"`, the default, reports a `fun` a
  shorter form spells (`FLICK-T097`, with its rule, safety and costs in the
  JSON fix); `flick fmt` writes the shortest forms before the layout
  (`--layout-only` skips them), as do the editor's formatting and
  `source.fixAll.flick`. Editors highlight placeholders, hover and find a
  placeholder's parameter, expand a section into its `fun`, and complete the
  fields of a section being written. New projects start with the policy and
  `fix`, `lint`, `test` and `ci` scripts.

- **`use p … <- e`: the rest of a block as a callback.** A block statement
  `use c <- ScopedRef.use r` passes the statements after it to `e` as a
  function of its atom patterns: it means `e (fun c -> rest)`, and `use <- e`
  means `e (fun () -> rest)`, with the same types, effects, captures and
  regions as the written-out `fun`. `use` stays a name wherever no `<-`
  follows it. A `use` with nothing after it in its block is `FLICK-S030`; one
  in a `do` block or `for` clauses, where `<-` binds through `Monad`, is
  `FLICK-S031`. `FLICK-G005`, `FLICK-T071` and `FLICK-G004` raised in the rest
  of the block point at its `use`.

- **Breaking: full record spread.** Replace `{ r with x = value }` with
  `{ ...r; x = value }`. Spreads compose structural records in source order;
  the rightmost field wins, including its type. Repeated explicit field names
  remain errors. Local polymorphic merge helpers infer `Record.Overlay`
  constraints. Portable IR is `0.20.0`; precompiled interfaces and backend
  components must be rebuilt.

- **Plugin protocol `0.6.0`: extensible plugin-declared `@attributes` on
  declarations, variants, and record fields.** Plugins can declare checked plain
  (`@rename`) or namespaced (`@pkg.prefix`) custom attributes with allowed
  targets (`Declaration`, `Variant`, `RecordField`) and documentation in
  `PluginMetadata.attributes`. Record type fields accept leading `@attributes`
  (including numeric and negative numeric arguments such as `@default -1`) and
  expose deterministic `attributes: Vec<AttributeMeta>` with exact spans on
  `RecordField` while preserving UTF-16 order and `source_index`. Unknown or
  misplaced attributes report `FLICK-S014`, conflicting attribute declarations
  report `FLICK-P044`, module and derive caches invalidate on attribute changes,
  and LSP hover documents plugin attributes. Components built for `0.5.0` are
  rejected with `FLICK-P035` until rebuilt.

- **Native types.** A `type` with constructors can say where it is the
  backend's own: `@native when js || go` on its own line after the
  variants. Where the condition holds, its values are the backend's and it
  has no constructors; elsewhere the constructors are its Flick
  representation. Only the Flick body of a definition whose `@native`
  clauses cover the condition may build or match them (`FLICK-F017`), a
  native type derives nothing, and one without constructors is
  `FLICK-F016`.

- **Plugin protocol `0.5.0`: deterministic declaration metadata & plugin-declared
  heads/watch.** `DeriveTarget`, `CaseTarget`, and `Written` carry visibility,
  attributes, `///` documentation on types/variants/record fields, exact spans,
  0-based `source_index` field order, GADT constraints/results, decoded enum
  literals, and structured `Forall`/`StringLit`/`None` types. Plugins declare
  their block `heads`, `watch` entries, and `derives` via `metadata()`, driving
  a data-driven parser `HeadCatalog` and watcher registry for both `std` and
  external WASM plugins. Components built for `0.4.0` are rejected with
  `FLICK-P035` until rebuilt.

- **Projection summaries in the IR.** An exported value that reads a path
  of fields of its argument, as `let city = .address.city` does, carries a
  versioned summary of that path and its types in its module's exports.
  Another module of the program inlines the reads from the summary alone,
  and a use whose summary is missing or of another version stays a call.

- **Field accessors.** `.name` is the function `fun r -> r.name`, and
  `.address.city` reads a path of fields: `List.map .address.city users`,
  `user |> .name`, `.name user`, or bound to a name. Its type is that of the
  explicit function, `{ name : a | r } -> a`; a local one is generic, a
  top-level one needs a signature. `f .name` applies `f` to an accessor;
  `user .name` is `FLICK-T003` with a fix that glues it into `user.name`, and
  `.email?` explains that `?` applies to the accessor. In release builds a
  projection of up to eight fields, an accessor or the same
  `fun r -> r.a.b`, known where it is used is inlined as its reads, and the
  built-in `List.map` of one is a loop over the list without a call per
  element; a `map` of your own stays a call. The editor completes the
  fields of a path, also of `.address.` in `List.map .address. users` from
  the list, shows each step's field on hover, marks labels as properties,
  rewrites `fun x -> x.a.b` into `.a.b` and back, and renames a field only
  when every use is proven to read that field, refusing otherwise.

- **A function applied where it is written takes its argument's type.**
  In `(fun h -> h ()) say` and `say |> fun h -> h ()` the parameter `h`
  has the type of `say`, as in `let h = say`: an effectful callback fits,
  a polymorphic field of a record argument is read at an instance, and a
  field the argument lacks is reported where the body reads it. A function
  bound to a name first still takes its parameter's type from its body.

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
