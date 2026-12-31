# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

What changes in the VM, in its native code and for Rust hosts that embed it is
in [CHANGELOG-0.6-vm.md](CHANGELOG-0.6-vm.md); add such entries there.

- `:break machine Shop.Upload` in the REPL
  [stops at each step of a machine](docs/src/content/docs/reference/repl.md#steps-of-a-machine):
  before a rule decides it, with the state and the event, and at the decision.
  With `refused` it stops only at refusals.
- `flick repl --attach` takes the debugger commands:
  [breakpoints and steps](docs/src/content/docs/reference/repl.md#stopping-a-running-program)
  stop the attached program, all of it, and `:pause` stops it where it is. It
  runs on by itself when the REPL leaves or is silent for five minutes. A Rust
  host refuses that with `AttachConfig::with_control(false)`.
- In a REPL focused on a module `:break` takes the name of its function, and a
  breakpoint on a function replaced with `:redef` stops in the new code.
- A debug build for JS emits again only the modules an edit reaches, and writes
  the files a clean build writes. After an edit of one function in a project of
  22,000 lines it takes 0.4 to 0.5 s, not 0.9. A backend of your own can
  [do the same](docs/backends/contract.md#optional-emission-in-units).
- On Go a [local array](docs/src/content/docs/reference/regions.md#local-arrays)
  keeps numbers and `Bool` in their own width: 1024 `UInt8` take 1 KB, not 16,
  and 16,384 reads or writes 0.02 ms, not 2.4 to 5. A release build for JS does
  so for 40 or more numbers of up to 4 bytes: 1 KB, not 8.
- On Go a loop over a lent slot of a
  [`BufferPool`](docs/src/content/docs/reference/regions.md) allocates nothing
  and is 2 to 3 times faster. A lease that was returned is refused when it is
  returned again, also after its slot was lent to another holder.
- On JS, elements of a lent slot and of a `Local.Array` are read and written up to
  15 times faster in a release build. A function over local state that calls
  itself last is a loop, on Go too; before, some 6,000 calls ended in
  `RangeError` on JS. The refusal of a returned lease holds here as well.
- A function with a parameter marked `~` takes a task also where another module
  passes it on: a call through that module no longer ends in `FLICK-E003`.
- An edit in a large project checks less. A module is checked again only when
  something its check read has changed, so a new module or an edit of
  `flick.toml` that no check reads leaves the rest alone, and an undone edit
  takes its earlier result. In a project of 22k lines `flick check` after an
  edit in a function body takes about 70 ms, not 160. A module that imports
  another is checked again for the values its text names, and for types, classes
  and instances: a function added to a module that much of the project imports
  takes 60 ms, not 290. In the editor a new edit ends the analysis it replaces.
  [`--timings`](docs/src/content/docs/reference/cli.md#timings) names the first
  read that differs. The old `modules/` directory of the user cache is no longer
  used and can be deleted.
- `FLICK_MEMORY=run.json` makes a Go program write what its run took: objects,
  heap, arenas and static areas. `flick build --memory-report`
  [shows it](docs/src/content/docs/reference/codegen.md#what-is-known-about-memory-on-go)
  for that very file, with the Go compiler, its settings and every
  `Static.area`. A `Buffer.Stack` gives one error there, not several.
  On JS [a preload](docs/src/content/docs/reference/codegen.md#what-a-run-took)
  writes it: blocks, views, leases, copies and what the engine still holds.
- A project with a warning is cached like any other. Before, one warning made
  every `flick build` and `flick test` compile again and every `flick check`
  check that module again. The cached run says the same warnings.
- Mutable buffers have [the same conversions](docs/src/content/docs/reference/ownership.md#copying-freezing-and-thawing-buffers):
  `snapshot`, `freeze` and `thaw` for elements that cannot change, `clone` for
  another mutable buffer. `OwnedArray.freeze` takes the only owner.
  `Buffer.Local.freeze` took none and is `Buffer.Local.to_list` now.
- `OwnedArray.freeze_unique` and `thaw_unique` [keep the storage](docs/src/content/docs/reference/ownership.md#reusing-the-storage).
  On JavaScript `share` and `freeze_zero_copy` make it a list without a copy;
  other targets refuse them.
- A Go function can [read or write the bytes of a pool's slot in place](docs/src/content/docs/reference/ffi.md#bytes-in-place),
  as a `[]byte` that is exactly the lent range, or take the whole slot and
  return it later.
- **What JavaScript gets changes:** `Bytes` at a foreign call are a
  [`Uint8Array`](docs/src/content/docs/reference/ffi.md#bytes-on-javascript),
  copied both ways. Before, a host got an object of the runtime and could return
  only such an object. `flick ffi import` reads `Uint8Array` as `Bytes`.
- `Js.Buffer` owns one `ArrayBuffer`. A JavaScript function reads and writes it in
  place, and `Js.Buffer.transfer` gives its memory to a worker without a copy.
- `Js.Shared` has [`Int` cells that several JavaScript workers](docs/src/content/docs/reference/ffi.md#cells-that-workers-share)
  read and change at once, each operation in one step for all of them.
- **Refused now:** a foreign function that takes a `Range` or a `Writer` with a
  wider row than `mut u`, such as `{mut u | r}` or `{IO, mut u}`, or without
  `retention call` and `reviewed`, is `FLICK-F001`. Some of these compiled before.
  A JavaScript function that takes a `Lease` of `UInt8` is `FLICK-F013`; a program
  for a VM host needs `[build] target = "vm"`.
- [`flick prove --against <rev>`](docs/src/content/docs/handbook/verified-refactoring.md)
  proves that a function accepts, promises and returns what it did in a Git
  revision, or names an input that differs.
- `flick prove` proves a contract whose function calls a helper that builds or
  takes apart a data type of its own. Before, it knew only the types that the
  function or its clauses name, and refused the rest with `FLICK-T082`.
- [`flick agent context`](docs/src/content/docs/reference/agents.md) prints
  the signatures, types, effects and direct dependencies of a module or of one
  declaration, without the bodies. It answers in a project with errors too and
  marks what they leave unknown. `flick agent --json` prints one JSON value
  with a [published schema](docs/public/schemas/agent-v1.json) for every
  outcome, errors included.
- [`flick agent init`](docs/src/content/docs/reference/agents.md#the-section-in-agentsmd)
  creates or refreshes one Flick section in the `AGENTS.md` of an existing
  project: its scripts, its lint policy and a module of checked examples. The
  rest of the file stays as it is, and `--dry-run` prints the diff.
- [`flick mcp --stdio`](docs/src/content/docs/reference/agents.md#mcp-server)
  is a Model Context Protocol server: a coding agent asks the language server
  for types, definitions, references, diagnostics and fixes, also over the
  unsaved text of a file. It also
  [traces effects](docs/src/content/docs/reference/agents.md#following-an-effect):
  which calls bring a service or an error into a function, which signature
  forbids it, where it is handled and which callers a change affects. It changes
  no files without `--allow-fix`.
- [`flick agent fix`](docs/src/content/docs/reference/agents.md#safe-fixes-after-an-edit)
  makes the safe fixes of one file and checks it again: all of them, or none
  when they bring a new error, and never in a signature. The tool `flick_fix` of
  `flick mcp --stdio --allow-fix` does the same, and `flick agent init --claude`
  adds a hook to a project that runs it after each edit of Claude Code.
- [`@specialize pure` and `@specialize sync`](docs/src/content/docs/reference/syntax.md#effect-specialization)
  need no signature of their own: Flick derives it from the general one. A
  `foreign` binding names its variant for a pure callback on one more line,
  `@specialize pure "symbol"`, and `@native pure "…" when js` replaces only the
  pure implementation of a function. See
  [foreign functions](docs/src/content/docs/reference/ffi.md#specializing-foreign-functions).
- A project's module and an official one may have the same path. They are
  [two modules](docs/src/content/docs/reference/modules.md#imports):
  `import Duration` names the project's and `import std.Duration` the one of
  `std`. Before, the project's `Duration` stood for the one `std` uses, so a
  value of the wrong type passed the check. The name of a package may have
  hyphens: `import my-lib.Duration`.
- `refined type Knot = Knot where …`, and an `unboxed type` over itself, are
  [`FLICK-R007`](docs/src/content/docs/reference/errors/flick-r007.md): such
  a type has no values. `T.value`, `T.parse` and `T.check` of a refined type
  can be used above its declaration and in its own check.
- Flick rejects a direct call in the same module when constant arguments
  violate a [precondition](docs/src/content/docs/reference/proofs.md)
  (`FLICK-T148`). The caller needs no contract. Calls with unknown arguments
  still type-check, and `flick prove` checks them when proving the caller.
- The new official package `machine` declares
  [state machines](docs/src/content/docs/reference/machine.md): a block gives
  types and a pure `step` to the next state and its commands. States may stand
  inside states, with work on entry and exit and with events that the machine
  tells itself. `flick spec`
  [checks one](docs/src/content/docs/reference/machine-spec.md) by scenarios
  and invariants, and `Machine.Inspect` tells why an event was decided so.
  The playground and VS Code draw
  [its chart](docs/src/content/docs/reference/machine.md#the-chart-of-a-machine),
  where a picked rule is picked in the source as well, and
  [run it by hand](docs/src/content/docs/reference/machine.md#leading-a-machine-by-hand)
  without carrying out a command. They open
  [a counterexample or a recorded run](docs/src/content/docs/reference/machine.md#going-through-a-result-or-a-recorded-run)
  too, show where the machine does something else, and
  [follow a program](docs/src/content/docs/reference/machine.md#following-a-running-program)
  that tells its lines with `Machine.Live` while it runs. A check reads code
  that [calls a service](docs/src/content/docs/reference/machine-spec.md#a-client-that-calls-a-service)
  or fails where a `try` in it answers, and the library's functions of lists.
  `.iface` is version 61.
- On JS a codec may be built over `Json.json`, as in `Codec.list Json.json`.
  Before, such a codec stopped the program.
- `Ui` draws `text` in an SVG picture.
- On a page of `Ui` a `select` shows the option that the view marks `selected`,
  also after the reader has picked another.
- A fetched package with plugin blocks is checked once, as any other is.
- `flick diff` reads the revision with the `std` and the other packages that
  its own `flick.toml` and lock name, not with the working tree's, and shows
  its errors as `v1.2.0:src/App.fl`. It runs no checkout hook, adds no git
  worktree and leaves nothing behind when it is stopped. A revision that takes
  a library by a path outside the repository is
  [`FLICK-P025`](docs/src/content/docs/reference/errors/flick-p025.md).
- The user cache no longer grows with every build: it keeps the last 256
  answers of each of the last 8 backends, and all output directories share
  256 lock files. Each run removes up to 1000 files of a cache that is
  already large.
- [`Buffer.Range`](docs/src/content/docs/reference/buffers.md) reads and writes
  a part of a buffer without copying it. `LocalBuffer.lend`, `Arena.lend` and
  `BufferPool.lend` lend elements to read, and `BufferPool.lend_writer` lends
  elements of a leased slot to write. `Buffer.RangeError` has a new case,
  `RangesOverlap`, so a `match` over all its cases needs one more branch.
- `flick test` [does not repeat a run that passed](docs/src/content/docs/reference/testing.md)
  while the tests, their options and what they read stay the same: it shows
  what that run wrote. `[test] inputs` and `env` in `flick.toml` declare the
  files and variables the tests read. Tests that reach time, randomness, the
  network or host code still run each time, and `--no-cache` runs them all.
- A function whose type computes a number or a symbol, as in
  `less : Q s -> Q (s - 1)`, can be called from another module. The build
  refused such a call for JavaScript and Go. The new example
  [`quantities`](examples/quantities/README.md) keeps units and temperatures
  apart this way.
- `deriving Schema`, `Url` or `Form` for a type that names a cyclic alias, as
  `type alias Row = { size : Row }`, is reported as an error. It crashed the
  compiler; 0.5.0 crashes too.
- `flick prove` reports an import of a package that `flick.toml` does not
  declare (`FLICK-R021`). In a module with a contract it crashed.
- Checking a function between type-level lists whose rest is a type variable,
  as in `Tag (Onto 150 rest)`, takes time in proportion to their length. 60
  such functions took 74 seconds and now take half a second.
- The playground loads 180 KB less: the VM in the browser is 1.3 MB smaller, a
  sixth of its size.
- [`Stream.Keyed`](docs/src/content/docs/reference/ui.md) keeps the rows a
  query selects, their count and their totals up to date from changes of
  single rows, without reading the others again. `Atom.keyed` shows such a
  view on a page.
- Release builds compute a list that two of `List.sum`, `List.length`,
  `List.count_by` and `List.fold_left` read in
  [one loop](docs/src/content/docs/reference/codegen.md), without building it.
- Set a release optimization goal per function with
  [`@optimize(speed)`, `@optimize(size)` or `@optimize(none)`](docs/src/content/docs/reference/syntax.md#optimization-goals).
- The first build with a backend is quicker: on a machine with 32 cores,
  preparing the JavaScript backend takes 0.7 seconds instead of 7.4.
- The playground answers its first check about 10 times sooner: its worker
  loads the checked interfaces of the built-in modules beside the compiler
  instead of checking those modules on every visit.
- [`flick store gc`](docs/src/content/docs/reference/vm.md#collecting-a-store)
  removes from a store what none of its pinned programs needs, and
  `--unpin <root>` gives a program up. It removes nothing while a build or a
  run uses the store.
- A release brings the checked built-in modules with it, so the first
  `flick repl`, `check` or `build` after an install starts as fast as a later
  one: `flick repl` in 0.08 seconds instead of 0.8. The archive grows by 4 MB.
- The first command that builds or runs code with a new compiler or a new
  `std` checks the built-in modules once instead of twice.
- The browser REPL takes the first phrase at once and prepares the standard
  library behind it, in about half the time.
- `check`, `build`, `test` and `prove` with `--watch`, and `dev`, start on a
  notification of the file system instead of walking the project every
  200 ms; where none come, they walk it as before. A path dependency added
  to `flick.toml` is [followed without a restart](docs/src/content/docs/reference/cli.md).
- Direct WebAssembly reads a byte without an allocation when a `match` takes
  the result of `Bytes.get` apart at once, so such a scan also satisfies
  [`@no_alloc`](docs/src/content/docs/reference/syntax.md#functions-that-do-not-allocate).
- A type-level call over the index of a GADT reduces in each arm of a
  `match`, so `append : Vec n a -> Vec m a -> Vec (Add n m) a` checks as
  written.
- A function of a `mut` block that writes the block's state and fails now says
  so: its caller has to handle the error, or it is `FLICK-E002`. The same holds
  for an error that a `try`, `catch`, `scope` or `provide` in the function
  leaves. Before, the error was lost, and a pure function could fail while the
  program ran.
- A function with `mut s` in its type may now `provide` a service by a record,
  as in `provide Count impl { … }`, whose operations write that state.
- In a runtime function, a `mut` block inside another may pass the state of
  either block to a callback. Before, a callback that wrote the state of the
  inner block was `FLICK-T008`.
- `FLICK-T097` no longer asks for a section around an assignment, as in
  `fun n -> total = total + n`: no section can hold one.
- Some programs that were accepted wrongly are now rejected. When a record
  spread, an index or `await` stood in an arm of a `match` on a GADT, what
  that arm learned also decided constraints from outside it. This needs
  `Show a =>` now (`FLICK-C001`), as it did without the spread:

  ```flick
  type Ty a =
    | TInt : Ty Int
    | TStr : Ty String

  describe : forall a. Ty a -> a -> (String, { q : Int })
  let describe t x =
    let r = { q = 1 }
    let s = show x
    match t with
    | TInt -> (s, { ...r })
    | TStr -> (s, r)
  ```
- A type-level computation over its budget
  ([`FLICK-T100`](docs/src/content/docs/reference/errors/flick-t100.md)) names
  the limit that ran out, and its notes point at the calls that spent it.
- Two type-level calls that wait for a type are equal when their arguments
  reduce to the same, so a value of type `Vec (Add (Succ k) m) a` is one of
  `Vec (Add k (Succ m)) a` when that is what `Add` computes. The checker refused
  it with [`FLICK-T101`](docs/src/content/docs/reference/errors/flick-t101.md),
  or the build with `FLICK-P013`.
- A program where nothing determines the type of what a loan or a local helper
  returns, as in `lend buffer 0 1 (fun _ -> [])`, builds for JavaScript, Go and
  the Rust runtime. They refused it with
  [`FLICK-P013`](docs/src/content/docs/reference/errors/flick-p013.md).
- `flick check` no longer hangs on a type whose argument doubles on each level,
  as in `type Nest a = Leaf a | More (Nest (a, a))`.
- In the browser REPL, Stop works for a phrase sent right after another one was
  stopped. The button could stay off, and the phrase could end by itself.
- The Wasm target builds programs that compare values by a derived `Eq` of
  their own types, or a record or tuple whose field type has its own `Eq`.
  They were [`FLICK-P012`](docs/src/content/docs/reference/errors/flick-p012.md).
  A derived `Default` builds too, and a derived `Show` without records and
  tuples in the fields.
- A generic function can be passed by name as the callback of a loan:
  `LocalBuffer.lend buffer 0 1 first` and `BufferPool.borrow lease all` were
  [`FLICK-T007`](docs/src/content/docs/reference/errors/flick-t007.md) and
  [`FLICK-T134`](docs/src/content/docs/reference/errors/flick-t134.md), while
  `fun range -> first range` passed.
- `Pool.use` takes a function that computes with a lent copy, as in
  `Pool.use (fun text -> String.length text + 1) pool`. It was `FLICK-G001`.
- **Breaking:** `Buffer.slice`, `Buffer.Local.fill` and `Buffer.Local.copy`
  say why they refuse a range: they return a `Result` with a
  [`Buffer.RangeError`](docs/src/content/docs/reference/buffers.md) instead of
  an `Option` or a `Bool`. Match on `Ok` and `Err`, or drop the reason with
  `Result.to_option` and `Result.is_ok`.
- A Go executable names Flick sources by their path in the project, in the
  stack of a defect and in `flick run --resources`. It had the absolute path,
  and Go's build cache gave a second copy of a project the paths of the first.
- **Breaking:** a function passed by name to `ScopedRef.use`, `Resource.use` or
  `Pool.use` could give back what it was lent, as `keep : Ref Int -> Ref Int`
  did, and the program used it after its release. The parameter must now admit
  [the lease](docs/src/content/docs/reference/regions.md), as in
  `read : (Ref Int)^c ->{IO} Int`; else it is `FLICK-G001`, as it already was
  for `fun cell -> read cell`.
- The compiler no longer fails with `verified indexed stdlib declarations`
  when another version of it runs at the same time and cleans the user cache.
- `flick prove` refuses a `require` or `ensure` that calls a class method with
  arithmetic in it, as it did for a plain function. It read that arithmetic
  over the integers, where the program wraps, and could prove a false promise.
- `flick lsp` keeps what it checked when a file is saved. Before, an editor
  that watches the files, as VS Code does, made it check the whole project
  again after each save.

## 0.5.0 — 2026-12-25

The fifth release: [CHANGELOG-0.5.md](CHANGELOG-0.5.md).

## 0.4.0 — 2026-12-19

The fourth release: [CHANGELOG-0.4.md](CHANGELOG-0.4.md).

## 0.3.0 — 2026-12-05

The third release: [CHANGELOG-0.3.md](CHANGELOG-0.3.md).

## 0.2.0 — 2026-11-24

The second release: [CHANGELOG-0.2.md](CHANGELOG-0.2.md).

## 0.1.0 — 2026-11-03

The first public release: [CHANGELOG-0.1.md](CHANGELOG-0.1.md).
