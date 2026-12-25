# Changelog

All notable changes to Flick are recorded here. The project follows
[Semantic Versioning](https://semver.org/); before 1.0 a minor release may
break programs.

## Unreleased

## 0.5.0 — 2026-12-25

To upgrade a 0.4 project, set the official packages and the runtime
dependencies to `0.5.0`, then run `flick update`,
`flick migrate unified-effects --write`, `flick check --fix` and `flick fmt`.
Read the [breaking changes](#breaking) and the
[upgrade guide](docs/src/content/docs/handbook/upgrading.md#changes-in-05)
first.

### Language and libraries

- **Checked SQL.** `where_some` and `join_some` omit inactive filters and
  their parameters. Inline `exists` can read outer columns in conditions
  and results. `in_list` binds a PostgreSQL array or expands a captured
  list into SQLite parameters, applying the column codec to each element.

- **Storage only its owner may use.** A function or `task` that captures a
  value whose type is not `Send` (a `Ref`, a `Local`, a mutable record, a
  value of a type variable) holds storage that only its owner may use. Only
  the written qualifier `^{}` rules it out; a bare function type and every
  other written qualifier admit it. So a closure that keeps a cell no longer
  fits `(Unit -> Int)^{}` (`FLICK-G001`), code under `^{}` is `Send` and
  `Share` when what it captures is, and code typed `^{s}` or `^c` is never
  `Send`. No function is `DeepImmutable`. Interfaces move to version 57.
- **Devices.** The new source package `device` has services for a serial
  line, a timer, pins, a sensor and the memory of a board. A program names no
  board, and every operation that did not happen says why with one
  `Problem`. A Rust host lists its services and memory regions in a
  `Manifest`; a program that needs another service is refused before it runs.
  `Device.Sensor.fill` lets a sensor write into a block of the board without
  a copy; the block stays taken until the sensor has stopped.
- **Generic values that may be cells.** Code that captures a value of
  `a^{}`, `a^{s}` or `(List a)^{}` holds storage that only its owner may use
  unless the signature asks for `Send a`: such a qualifier is on regions, and
  a `Ref` passed as `a` could reach another fiber (`FLICK-T120`,
  `FLICK-G001`). A value of a bare `a` no longer fits `b^{}`: a wrapper of
  `Resource.own` could close a value another scope still owned. Write `a^{}`
  in its signature.
- **`Owned` fields are `Send`.** An `Owned` record refuses a function or
  `task` field without `^{}` and an opaque handle whose module publishes no
  `Send`, such as `ScopedRef` (`FLICK-T117`). Write `(A -> B)^{}` for code
  an owner keeps.
- **`MutableArray`.** A fixed-length array that outlives a `mut` block, with
  the bounds of `Local.Array`. Its bindings share each write, and it cannot
  cross to another fiber.
- **Reads without an `Option`.** `List.get_proven i xs`, and the same of
  `Bytes`, `Chunk` and `Buffer`, return the element where the conditions
  around the call prove `i >= 0` and `i < List.length xs`.
  `HashMap.get_proven key m` needs `HashMap.has key m`, for a map with the
  canonical witness. A read that is not proven is `FLICK-T142`, which names
  what is missing. `List.map`, `List.reverse` and `List.sort` keep a proven
  length. A release build checks the bounds once where the guard of a `List`
  read is those two conditions alone.
- **Functions that do not allocate.** `@no_alloc` before a top-level
  function demands that it allocates no memory from entry to return, also
  when it fails. The build for a target confirms it or stops with
  `FLICK-T145` at the call that leads to an allocation. Direct Wasm and the
  Engine of the VM confirm it in debug and release builds; JavaScript, Go and
  the Reference tier of the VM refuse.
  `@no_alloc when wasm` limits the demand to the targets the condition holds
  for. `FLICK-S033` and `FLICK-T144` report a misplaced or repeated
  attribute.
- **Steady loops on the VM.** The Engine reuses its working buffers, so a
  call, a read of a byte or a write into a buffer asks the system for no
  memory of its own.
- **Where a program uses memory.** `flick build --memory-report` breaks the
  built file into parts and says for every figure whether it is exact, a
  limit, measured or unknown; `json` prints it for other programs. A project
  may describe the memory of its target in `[target.<name>.memory]` and
  `[target.<name>.limits]`, with a board file, a firmware manifest or a link
  map. A profile that cannot be is `FLICK-P072`, a program that does not fit
  is `FLICK-P073`.
- **Writes without an error value.** `Local.Array.try_set` answers whether
  the index is inside the array. `Buffer.Local.set` uses it and allocates
  nothing on direct Wasm, and `Bytes.get_proven` reads the byte alone there.
- **One sort.** A release build drops `List.sort` of `Int`s that an earlier
  `List.sort` left in order, through `List.filter` and `List.take`.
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
  `Unsupported`, and direct Wasm refuses arenas with `FLICK-P012`.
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
  refuses them with `FLICK-P012`.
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
  save refuses one.
- **Slots without leftovers.** `BufferPool.acquire_zeroed` and
  `Static.claim_zeroed` clear the slot before the lease and again on its
  return, also when the scope closes or is cancelled.
- **Collections from untrusted input.** `HashMap.from_list_bounded` and
  `HashSet.from_list_bounded` refuse more than a given number of distinct
  keys with one hash. Later insertions have no such limit.
- **HTTP contracts.** `deriving HttpApi { headers = Credentials }` sets the
  header type of a whole group, and methods can share a path named by one
  `Symbol` alias.
- **Provider lists.** `[lint] provider-lists` (`FLICK-T141`, an error by
  default) reports a `provide` block whose body is only another `provide`
  block. Its safe fix writes the providers as one list,
  `provide a, b { body }`, which runs the same; `flick fmt` and
  `flick check --fix` make it. Set the key to `"warn"` or `"off"` to keep
  nested blocks.
- **A child reaches its first wait.** A child of `Fiber.spawn` or
  `Fiber.spawn_once` runs up to its first `Async` operation even when it is
  interrupted, or its owner closes, before that; the interruption takes
  effect there. Before, a child interrupted before it ran did nothing, and
  an owner moved into it was dropped without its cleanup. So a child spawned
  just before its scope ends may now do work it did not do before.
- **Foreign calls lend linear values.** An argument that a foreign function
  borrows by `retention call` stays the caller's. A direct call cannot use the
  value again before it returns (`FLICK-T119`), and the caller has to consume
  a `linear` one afterwards; before, the call counted as its consumption, so
  the value was lost, and using it again was `FLICK-T106`. A temporary, a
  partial application and the function as a value cannot lend a `linear`
  argument (`FLICK-T107`), and a `@native` override cannot borrow one
  (`FLICK-F002`). A host that consumes, keeps or returns the value takes it
  with `owned i`. Interfaces move to version 59.
- **Unread lengths in Go.** `let _n = List.length xs` no longer breaks the Go
  build.
- **Evaluation order in JS and Go.** Operands run in the order they are
  written, also where a build reads them in another order: in release JS,
  the `String` functions that act on their last argument (`slice`, `join`,
  `replace_all`, `contains`, `starts_with`, `ends_with`, `split`),
  `Option.with_default` over `List.get`, piped `Int.max` and `Int.min`, and
  unpiped `List.contains`; in Go, `xs ++ [x]` and, in release builds,
  `List.fold_left f init xs`. Before, an effect or defect written first
  could happen second.
- **Record updates in release JS and Go.** `{ ...r; x = v }` no longer
  changes `r` where something still refers to it or reads it. A release build
  writes into a record nothing else refers to instead of copying it, and it
  missed a reference stored in a mutable field, assigned to a `let mut`,
  taken from a branch, kept or given back by a function, or named by another
  operand of the same expression, as in `f r { ...r; x = v }`. Swapping
  fields, `{ ...r; x = r.y; y = r.x }`, also gave both the same value. The VM
  and debug builds were right.
- **`==` on cells in the VM.** `==` and `!=` on a `Ref`, alone or inside
  data, compare the cell itself, as `Ref.same`, JavaScript and Go do. The VM
  compares other mutable cells and arrays the same way. Before, it stopped
  with "cell equality requires Ref.same".
- **Unreachable cells in the VM.** It frees `Ref` cells nothing can
  reach, cycles too, as the program runs, not only at its end.
- **Recursive local functions and `Send`.** A signed local `let rec` that
  captures no storage of its owner may be captured by a child fiber. Before,
  calling itself was enough for `FLICK-T120`. So may a value whose type
  nothing infers, such as the `None` of `let (n, x) = (0, None)`.
- **Closures inside data in callbacks.** A callback may return a closure over
  its parameter inside a list, a tuple, a record or a constructor, as in
  `map (fun x -> [fun () -> x]) fa`. Before, only the closure alone was
  accepted (`FLICK-T007`).
- **Erased equality witnesses compose.** Several `erased (Eq a b)` parameters
  of one function hold together, and `Eq (List a) (List b)` also equates `a`
  and `b`. Before, JS and Go builds failed on such functions with
  `FLICK-P013`.

### Tooling

- **Secrets in log messages.** A value that `Redacted.reveal` let out and
  that reaches the message of a `Log` call is the warning `FLICK-T143`. It
  follows `let`, `++` and string holes inside one function and shows the way
  from the reveal, never the value.
- **Contracts nobody can meet.** `flick prove` warns with `FLICK-T146` when
  no input satisfies the `require` clauses together.
- **Server code stays on the server.** The Vite plugin removes unused server
  implementations from the modules it sends to a browser in development. A
  generated `.d.fl.ts` file no longer restarts the watched server.
- **Safer `flick fmt`.** It refuses to replace a symbolic link. On Unix it
  also refuses a file with several hard links and keeps owner and mode.
- **Storage capabilities of the code a program runs.** A built-in function
  demands a storage capability only when code the program runs uses it;
  before, every function of a built-in module the program reached counted.
  A program that reached `Codec` without calling `Codec.transform_sync` no
  longer needs `storage.local`, so a backend without it builds it again
  instead of failing with `FLICK-P013`. A built-in module's other top-level
  values and its instances still count once the program uses the module.
- **Plugin protocol `0.7.0`.** `flick:plugin` moves from `0.6.0` to `0.7.0`,
  adding `Decl::{Service, Error, Class}`, effectful `Ty::Function`, open
  `Ty::Row` tails, `Ty::Captured`, `Expr::{Provide, RecordSpread}`, and
  `project-facts` → `BuildRequest.projections` (`InputKind::TargetFacts`).
  Rebuild external WASM plugins against `0.7.0` (`FLICK-P035` rejects older).
- **VM plugins of packages.** `flick test --target vm`, `flick build --target
  vm`, `flick repl` and `--attach` link the VM plugin of each dependency that
  ships one, as `flick run` does, and take the capability options. A `.fvm`
  image carries each plugin with its pin and runs without the project.
  `flick.lock` records the component of a path dependency under
  `[[vm-plugin]]`, so `flick install --locked` fails until `flick install`
  writes it, and reports a rebuilt one.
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
- **Faster start of VM images.** `flick-vm run` starts a program on the
  interpreter while its native code compiles on another thread. Runs with
  resource limits or `--stats-json` still compile first.
- **Devices without a board.** `just embedded-test` runs programs of the
  package `device` on a board made of software: a scenario in JSON moves its
  clock and its devices and names the trace the run has to leave.
- **Static areas in a session.** The second evaluation of a REPL session and
  the second call of an embedded VM that used a `Static.area` failed with
  `arena closed`. The area now lives as long as the session.
- **REPL server.** `flick repl --listen` on a socket answers `shutdown`
  before it exits.
- **Recursive opaque aliases.** `show` of an alias that names itself is
  reported as `FLICK-C009`. The check used to overflow its stack.
- **Embedding.** The cleanup of a call that the host gives up
  (`EmbeddedVm::abandon_call`, `shutdown`) reaches the host functions. It
  used to stop at the first one.

### Breaking

- **Effects of cells and the host.** `->{}` means the same as `->`. Making a
  `Ref` needs `Alloc`, using one needs `State` and a `foreign` without
  `pure` needs a named effect, such as `IO` (`FLICK-E002`, `FLICK-F001`).
  `flick migrate unified-effects --write` edits signatures. One function
  takes pure and effectful callbacks; the `*_effect` names are aliases.
- **`ui` syntax comes from its package.** Write
  `import Ui exposing (Ui, plugin ui, plugin component)`. Its diagnostics
  are named `ui/U0…`. The
  [upgrade guide](docs/src/content/docs/handbook/upgrading.md#changes-in-05)
  covers these and the format versions: IR 0.35.0 and `.iface` 59. A
  backend component built for an earlier IR is refused.
- **Browser share links and autosave.** A share link and the autosaved
  session now carry the source pane's text and watches; neither has a
  version. Links made before this change no longer open, and a session
  autosaved before it is not restored. A link or reload brings the pane back
  unsaved: nothing in it runs until **Save**, and phrases from the first one
  that uses `Scratch` wait for **Run**.

## 0.4.0 — 2026-12-19

The fourth release: [CHANGELOG-0.4.md](CHANGELOG-0.4.md).

## 0.3.0 — 2026-12-05

The third release: [CHANGELOG-0.3.md](CHANGELOG-0.3.md).

## 0.2.0 — 2026-11-24

The second release: [CHANGELOG-0.2.md](CHANGELOG-0.2.md).

## 0.1.0 — 2026-11-03

The first public release: [CHANGELOG-0.1.md](CHANGELOG-0.1.md).
