# Changelog of the VM in Flick 0.6

The VM part of the [changelog](CHANGELOG.md).

## Unreleased

- An operation that a child fiber calls runs where its handler is, as on the other
  targets. Its arm reaches the services around the handler, not those around the
  start of the child, so an operation of `provide S impl` that calls `S` goes to the
  handler outside and no longer calls itself without end.
- An error of a `tail` arm of a `try` belongs to that `try` also when a child fiber
  called the operation. Before, a `try` inside the child took it. A defect of such
  an arm [arrives at the call](docs/src/content/docs/reference/effects.md#effects-and-handlers),
  where `Effect.catch_defect` and `Effect.exit` see it. Before, it went past them to
  the handler. `Fiber.await_` and `Fiber.await_all` no longer give such an error as
  an exit, on JavaScript too.
- When the fuel of a sandbox ends where an operation returns to its call, or where
  its error starts to spread, the scopes around the call close. Before, their
  finalizers did not run.
- A release build for the VM refuses a generic `@no_alloc` function that
  allocates at the types it is called with, as a debug build does. Before, it
  checked only the function itself, which nothing called after the build made a
  copy for each type, and ran the program.
- `flick build --target vm` lowers again only the definitions that read what an
  edit changed, in debug and in release, and writes the image a clean build
  writes. After an edit of one function in a project of 22,000 lines it takes
  0.19 s in debug, not 0.36, and 0.23 in release, not 0.51. The code of an image
  names no types or fields any more, and the image no services: the VM finds
  them in the code. This is format 3; rebuild older images and save REPL
  sessions again. A program with `foreign` functions of its own, an HTTP server,
  `@no_alloc` or a module named like one of the library is lowered as a whole.
- `flick build --target vm` and `flick run --target vm` no longer refuse a program
  that uses `Effect.ignore_`, `Effect.ignore_cause`, `HashMap.json`,
  `HashSet.json` or a function of `Scheduler` with an unknown global of the
  library.
- `flick build --target vm --prepared` also writes each program as an `.fvb`
  image with the bytecode of the Engine. `flick-vm run app.fvb` checks it and
  starts without preparing anything: a server of 380 KB loads in 2 ms instead of
  32 ms from a file of 112 KB, and does the same.
- `flick build --target vm` no longer prepares the bytecode of the program to
  write its counts into the image, and loading no longer does it to compare them.
  In a project of 22,000 lines whose code all runs, a build after an edit takes
  0.5 s in debug and 0.7 s in release, not 1.0 and 1.2, and running its image
  0.7 s, not 1.2. Every image now has the SHA-256 of its code, so one with a
  damaged byte is refused; an image without an entry was not checked. Bytecode is
  verified by the run, before its first instruction, and now also by `flick run`
  of sources. Rebuild older images.
- `flick build --target vm` reads the library while the project compiles, decodes
  the modules it keeps and encodes the parts of an image side by side, and checks
  the lowered program once, not twice. In a project of 22,000 lines a build after
  an edit takes about 0.33 s in debug, not 0.43, and 0.57 in release, not 0.64.
- `flick-vm run --lazy-code app.fvb` leaves the code in the file and reads a
  function when it is first called. The same server starts with 0.4 MB of code
  and tables instead of 1.7 MB, in 8 ms instead of 2.
- `FLICK_MEMORY=run.json flick-vm run app.fvm` writes what the run took from
  memory, part by part and as the peak of the allocator, and
  `flick build --memory-report` shows it beside the file that ran. Executables
  made with `--exe` do it too, and `EmbeddedVm::memory_log` gives it to a host.
- `EmbeddedVm::storage` and `storage` in `flick-vm run --stats-json` tell how
  much memory the storage of a run took: objects, tables, reservations of arenas,
  frames, registers, and the buffers of the fibers that wait. `heap_bytes` counts
  what it did.
- `flick build --target vm` writes the same image whatever is in the cache. Two
  builds of one program could number its source files differently. After an edit
  in a project of 22,000 lines a debug build takes 0.3 s, not 0.45, and of a
  library of that size 0.5 s, not 0.9.
- On the VM a fiber that is interrupted while it acquires a resource releases
  it. `Resource.acquire_release` and `Resource.bracket` lost it, and so did
  `Events.attach` with its listener.
- On the VM `Bytes.slice` shares the storage when it takes at least half of it,
  and copies a shorter slice, so one byte does not keep a megabyte. In the
  Engine a slice took 1.7 µs of 256 bytes and up to 9 µs of 256 KiB; now it
  takes 1 µs of any size. A part of a loan is never a copy.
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
- The VM leaves no objects behind when a program runs out of fuel or memory in
  a record update, a finalizer, a handler of a failure, a generator, a fold
  over a `HashRing` or `Trie`, or a function such as `List.unzip`. The leak
  report of the Engine counted nothing in such runs; now it does.
- Native code of the VM calls the right function in a loop whose body picks
  one of several, as in `let apply = if doubles then (* 2) else other`. It
  could call the first of them on every turn. 0.5.0 has this error too.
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
- The VM makes native code only for functions that something still calls. Almost
  half of them had become a part of their callers.
- Where native code of the VM cannot go on, the interpreter continues from the
  same place. It used to run the whole call again.
- A task that computes runs as native code of the VM while others wait for their
  turn. It used to go to the interpreter as soon as there was another task.
- The VM compiles native code on up to four threads, so programs reach it
  sooner.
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
- A Rust host that embeds the VM can take the
  [lease of a buffer pool slot](docs/src/content/docs/reference/vm.md#rust-embedding-api-flick_vmembed)
  and work with the slot by itself. The slot stays taken until
  `complete_lease`, also when the program stops waiting or closes the arena.
  `EmbedValue` and `EmbedError` have a new variant each.
- The VM no longer stops on a list of exactly 65,534 items, or overwrites the
  object after it.
- The VM compares values nested deeper than its stack, such as a chain of
  50,000 links, instead of crashing. This also holds for the list functions
  of `std` over such values and for a deep value that a program returns.
- On the VM, `timeout` stops a task that computes without a pause, also when
  its code already runs natively. Such a task could hang the program.
- The VM frees what a layer gives when the program also answers the same
  operation in a `try`. Before, each `Layer.run` left an object in memory, so
  a long-running program grew.
- On the VM, a record that takes the place of a larger one and goes into a list
  with its fields side by side no longer damages the heap in native code. The
  program could stop with a memory error or hang. These lists are new in 0.6, so
  no release has this error.
- Rust hosts can set a breakpoint on the steps of a `machine` block with
  `BreakpointSpec::Machine`, and get each step as data in `StopReason::Machine`.
  Both are new variants, which an exhaustive `match` has to name.
- In the debugger, `:next` and `:finish` stay in the fiber where they began.
  When it returns, fails or is interrupted, they stop at the next line that runs
  in another. `:step` stops in whichever fiber runs next, as before.
