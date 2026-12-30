# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

- On Go a [local array](docs/src/content/docs/reference/regions.md#local-arrays)
  of numbers or `Bool` keeps them in a slice of their own type: 1024 `UInt8`
  take 1 KB instead of 16 KB. Reads and writes with a known element type
  allocate nothing: 16,384 of them take 0.02 ms instead of 2.4 to 5 ms.
- Release builds for the VM copy a generic function for each instance, so
  native code sorts a list of records or tuples itself: 200,000 pairs take
  0.1 s instead of 6.0 s. Debug builds, the REPL and the browser still pass
  dictionaries.
- On the VM, `==` on constructors without fields, as in `color == Red`, no longer
  makes texts of their names: it is 3 times faster interpreted and 8 times in
  native code. Native code makes the object of a text or `BigInt` literal at most
  twice in a call: a loop that puts records with a literal into a list takes 27 ns
  for each instead of 47.
- Native code of the VM runs the arms of operations declared without `control`
  itself: a million of them take 0.36 s instead of 0.80 s, and 0.15 s instead
  of 1.28 s with the state in a `Ref`. It installs handlers
  and goes on after `resume` as well: a million `control` operations whose arms
  have work to do afterwards take 0.31 s instead of 1.25 s. See
  [what runs as native code](docs/src/content/docs/handbook/vm-tiers.md#what-runs-as-native-code-and-what-stays-interpreted).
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
- The VM leaves no objects behind when a program runs out of fuel or memory in
  a record update, a finalizer, a handler of a failure, a generator, a fold
  over a `HashRing` or `Trie`, or a function such as `List.unzip`. The leak
  report of the Engine counted nothing in such runs; now it does.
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
  [state machines](docs/src/content/docs/reference/machine.md). A `machine`
  block with states, events and one rule for a pair gives types and a pure
  `step`: the next state and the commands of an event, or why it is refused.
  `model` is the machine for code that takes any, and `paths` has its requests
  with the states they lead between: joining two that do not meet is a type
  error. `flick inspect --emit machine` prints
  [the rules](docs/src/content/docs/reference/machine.md#reading-the-rules) as
  the compiler reads them. `.iface` files, now version 60, carry the graph of a
  machine, and its rules when the block says `publish model`.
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
- Native code of the VM calls the right function in a loop whose body picks
  one of several, as in `let apply = if doubles then (* 2) else other`. It
  could call the first of them on every turn. 0.5.0 has this error too.
- `deriving Schema`, `Url` or `Form` for a type that names a cyclic alias, as
  `type alias Row = { size : Row }`, is reported as an error. It crashed the
  compiler; 0.5.0 crashes too.
- `flick prove` reports an import of a package that `flick.toml` does not
  declare (`FLICK-R021`). In a module with a contract it crashed.
- Checking a function between type-level lists whose rest is a type variable,
  as in `Tag (Onto 150 rest)`, takes time in proportion to their length. 60
  such functions took 74 seconds and now take half a second.
- Native code of the VM works on the
  [objects of its heap](docs/src/content/docs/reference/vm.md) in place, also
  in the browser. It no longer copies arguments and results, and the 64 MiB it
  could use before are not a limit any more. `flick_vm::sandbox` therefore has
  no `NATIVE_REGION_ARENA_LIMIT`.
- Functions that raise typed errors, catch them with `try` or compute with
  `BigInt` also run as native code of the VM.
- So do functions that read and write `Ref`, and the loops of functions that
  perform effects, when the turns of a loop perform none. The
  [handbook](docs/src/content/docs/handbook/vm-tiers.md) lists what stays
  interpreted.
- The VM keeps a list of any length in one block of its heap, so native code
  works on long lists too. It left those of more than 65,533 items to the
  interpreter.
- A program in an `.fvm` image runs as fast as from its source. The branches of
  a loop and `List.get` with `Option.with_default` were slower in an image.
- The playground loads 180 KB less: the VM in the browser is 1.3 MB smaller, a
  sixth of its size.
- The VM makes native code only for functions that something still calls. Almost
  half of them had become a part of their callers.
- Where native code of the VM cannot go on, the interpreter continues from the
  same place. It used to run the whole call again.
- A task that computes runs as native code of the VM while others wait for their
  turn. It used to go to the interpreter as soon as there was another task.
- The VM compiles native code on up to four threads, so programs reach it
  sooner. The first build with a backend is quicker too: on a machine with 32
  cores, preparing the JavaScript backend takes 0.7 seconds instead of 7.4.
- Comprehensions and `List.map` run as native code of the VM.
- `flick run --target vm`, `flick test --target vm` and `flick-vm run` start at
  once and compile native code only for a program that runs for long. A function
  also runs as native code up to the first thing that native code does not cover,
  as when one rare branch of it prints.
  So does a function given to `List.fold_left`, `List.sort_by` and the like when
  the code that calls them is interpreted.
- A loop of a VM program that leaves native code every few turns, as to print,
  goes back to native code after each time. It used to stay interpreted unless
  it had run natively for long: with 32 turns in between it is four times faster.
- A task that a session runs in steps, as under the debugger, can be paused in a
  long native loop. It only came back at the end of the loop. After a hot swap
  such a task gets native code again. It used to stay interpreted.
- On the VM, a loop that keeps a hash or flags in a variable with `Int.bit_xor`,
  `Int.shift_left` and the like runs in native code to its end. It used to go on
  in the interpreter.
- On the VM, `List.set` changes a list in place when nothing else has it. It
  used to copy the list each time. `List.map` does so too, with the list and the
  records in it: a pass over 10,000 rows makes no new objects for them and is
  four times faster.
- On the VM, a list of records, of tuples or of values of a type with one
  constructor [keeps their fields side by side](docs/src/content/docs/handbook/vm-tiers.md),
  without an object for each item, if an item has up to 8 fields and none of
  them is a `Ref`. 10,000 rows are 25 objects in all and were 20,025. Native
  code reads and changes the fields in the list: a pass that changes a field of
  each row and sums them up is twice as fast, and a loop that reads a field of an
  item found by `List.at` 1.7 times. Sorting 10,000 rows by a field is 1.5 times
  faster, and they take 0.8 MB instead of 1.2. `List.set` with a new record is 1.25
  times slower, and interpreted code that goes through such a list up to 1.2 times.
- On the VM, native code calls a function that `List.fold_left`, `List.map` and
  the like are given directly when it is known there, with both arguments at
  once in a fold. A fold over numbers is 2.9 times faster. A call with an `if`
  in an argument makes no closures any more.
- [`Stream.Keyed`](docs/src/content/docs/reference/ui.md) keeps the rows a
  query selects, their count and their totals up to date from changes of
  single rows, without reading the others again. `Atom.keyed` shows such a
  view on a page.
- Release builds compute a list that two of `List.sum`, `List.length`,
  `List.count_by` and `List.fold_left` read in
  [one loop](docs/src/content/docs/reference/codegen.md), without building it.
- Set a release optimization goal per function with
  [`@optimize(speed)`, `@optimize(size)` or `@optimize(none)`](docs/src/content/docs/reference/syntax.md#optimization-goals).
- A Rust host that embeds the VM can take the
  [lease of a buffer pool slot](docs/src/content/docs/reference/vm.md#rust-embedding-api-flick_vmembed)
  and work with the slot by itself. The slot stays taken until
  `complete_lease`, also when the program stops waiting or closes the arena.
  `EmbedValue` and `EmbedError` have a new variant each.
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
- The VM no longer stops on a list of exactly 65,534 items, or overwrites the
  object after it.
- The VM compares values nested deeper than its stack, such as a chain of
  50,000 links, instead of crashing. This also holds for the list functions
  of `std` over such values and for a deep value that a program returns.
- In the browser REPL, Stop works for a phrase sent right after another one was
  stopped. The button could stay off, and the phrase could end by itself.
- On the VM, `timeout` stops a task that computes without a pause, also when
  its code already runs natively. Such a task could hang the program.
- The VM frees what a layer gives when the program also answers the same
  operation in a `try`. Before, each `Layer.run` left an object in memory, so
  a long-running program grew.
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
