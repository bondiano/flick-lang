---
title: Why Flick
description: What Flick promises, where the promise stops, and who it does not suit yet.
---

Flick is a language for whole apps: the browser, the server and the command
line. Its main idea fits in one signature:

```flick
# opaque type alias UserId = String
# type alias User = { id : UserId; name : String }
# type alias UserView = { id : UserId; title : String }
# to_view : User -> UserView
# let to_view user = { id = user.id; title = String.trim user.name }
#
type error NotFound = NotFound UserId

service Users =
  get : UserId ->{; NotFound} User

service Log =
  info : String ->{} Unit

load_view : UserId ->{Users, Log; NotFound} UserView
let load_view id =
  let user = Users.get id
  let view = to_view user
  Log.info "Loaded \{view.title}"
  view
```

Read `load_view` from left to right. It takes a `UserId`, needs the services
`Users` and `Log`, can fail with `NotFound`, and returns a `UserView`. The
compiler holds the body to that. If the body also called another service, this
would not compile.

## What the compiler holds you to

- **Pure code is pure.** `a -> b` is a pure function. A runtime call inside one
  is `FLICK-E001`.
- **Services and typed errors are named.** If the signature omits a required
  service or an unhandled typed error, the compiler reports `FLICK-E002`
  and offers to add it.
- **Errors get handled.** `try … with` removes `NotFound` only when its handlers
  cover every value of it. Otherwise the error stays in the caller's signature.
- **Every exported function has a signature.** An exported function or entry
  point without one fails with `FLICK-T004`, and the message suggests the
  inferred type. Private top-level and local functions may leave it out, since
  nothing outside the module sees them (or set `[lint] require-signatures = "all"`
  to require signatures on all of them).
- **Every `match` is complete.** A value it misses is `FLICK-T009`.
- **Resources stay inside their scope.** `scope { … }` releases what it
  acquired when it ends, and nothing usable can outlive it.

The closure below would read a file after its scope has closed it. The compiler
rejects it with `FLICK-G002`.

```flick fail G002
# import File exposing (Path, FileSystem, OpenError, ReadError)
#
read_later : Path ->{Async, FileSystem; OpenError} (Unit ->{Async, FileSystem; ReadError} String)
let read_later path =
  scope {
    let file = File.open_scoped path
    fun () -> File.read_all file
  }
```

[Effects and errors](../../reference/effects/), [services](../../reference/services/) and
[Regions and captures](../../reference/regions/) have the full rules.

## Where the promise stops

- **Defects stay outside the signature.** A pure function can still die with a
  defect or never finish. A runtime function can also be interrupted.
- **`foreign` is taken on trust.** The compiler believes the signature of a
  foreign binding. `flick ffi check` compares it only with the package's
  `.d.ts`.
- **An empty row is not a sandbox.** The standard library names the console,
  the clock, randomness, the environment, the arguments and child processes
  as `Host` services, but a foreign binding and `Host.raw_*` reach the host
  whatever the row says (see
  [what an empty row does not promise](../../reference/services/#what-an-empty-row-does-not-promise)).
- **The proofs cover the core, not the whole compiler.** The core calculus is
  proved in Lean under stated hypotheses, and the known differences from the
  checker are written down. See [`formal/`](https://github.com/bondiano/flick-lang/tree/main/formal).

## Effects read like ordinary code

You do not need to know what a monad is to write Flick. A service call is a
direct call, `let` binds its result, and the lines run from top to bottom.
`load_view` above has no `yield`, `flatMap` or `pipe`.

Values and typed failures work together. Here `?` unwraps a successful
`Result` or raises its error, and `catch` turns that error into a message.
The signature of `sum` names the failure; `sum_text` handles it and needs
no error in its row.

```flick
type error InvalidNumber = InvalidNumber String

parse_number : String -> Result InvalidNumber Float
let parse_number text =
  match String.to_number text with
  | Some number -> Ok number
  | None -> Err (InvalidNumber text)

sum : String -> String ->{; InvalidNumber} Float
let sum left right = (parse_number left)? + (parse_number right)?

sum_text : String -> String ->{} String
let sum_text left right =
  show (sum left right) catch
  | InvalidNumber text -> "Not a number: \{text}"
```

Use `result { … }` when the caller should receive an `Ok` or `Err` value
instead. For an `Option`, `orelse` supplies a fallback only when the value
is `None`.

Concurrency is explicit. `task` builds work without starting it;
`parallel` runs both computations concurrently and returns their results.
The function's signature still lists its required services and typed errors.

```flick
# opaque type alias UserId = String
# type alias UserView = { id : UserId; title : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} UserView
# service Log =
#   info : String ->{} Unit
# load_view : UserId ->{Users, Log; NotFound} UserView
# let load_view id =
#   let view = Users.get id
#   Log.info "Loaded \{view.title}"
#   view
#
load_two : UserId -> UserId ->{Users, Log; NotFound} (UserView, UserView)
let load_two first_id second_id =
  let first = task { load_view first_id }
  let second = task { load_view second_id }
  parallel first second
```

Services also make dependencies replaceable without changing the function.
`greeting` reads a clock in ordinary code; `provide` supplies a fixed
clock for a deterministic check. Its service requirement is satisfied inside
the block, so `check_greeting` has an empty service row.

```flick
service Clock =
  hour : Unit ->{} Int

greeting : Unit ->{Clock} String
let greeting () =
  if Clock.hour () < 12 then "Good morning" else "Good afternoon"

check_greeting : Unit ->{} Bool
let check_greeting () =
  let clock = Layer.succeed Clock { hour = fun () -> 9 }
  provide clock { greeting () == "Good morning" }
```

Local mutation needs no runtime machinery. This function uses `let mut` and
`while` but stays pure: it changes only its own variables.

```flick
digits : Int -> Int
let digits number =
  let mut left = number
  let mut count = 1
  while left >= 10 do {
    left = left / 10
    count = count + 1
  }
  count
```

Loops support `break`, `continue` and labels for nested loops.
Scoped resources use the same block structure: `scope { … }` owns their
lifetime, and `defer { … }` registers cleanup when that scope ends.
See [effects and errors](../../reference/effects/),
[services](../../reference/services/) and [resources](../../reference/resources/).

## One language for the whole app

The same modules build for two targets. JavaScript gives ES modules for the
browser and Node: `ui` views render with React, and effects run on a small
runtime of Flick's own. Streams, the command line and parts of HTTP and RPC
still run on [Effect](https://effect.website/) through an adapter package (see
[the runtime](../../reference/runtime/)). Go gives one executable that needs no
Node. `just language` compares the behaviour of both targets in CI.

Pure code is written once and shared. In the
[Conduit example](https://github.com/bondiano/flick-lang/tree/main/examples/conduit),
a Go server over PostgreSQL and a browser client depend on one package with the
API contract. A route that does not exist is a compile error on both sides, and
`sql` blocks are checked against the migrations, not against a live database.

There are limits. `ui` runs only on JavaScript, and parts of the standard
library do not compile to Go yet. The compiler reports that as `FLICK-P012` when
it builds, never at run time.

## Use the host's libraries

Flick does not need its own copy of every library. A `foreign` declaration binds
a JavaScript function to a Flick signature, and `flick ffi import <package>`
writes most of them from the package's `.d.ts`, with a report on every export.
In the other direction, `flick build --declarations` writes TypeScript declarations
of Flick modules. On Go, bindings are written by hand for now. See
[Foreign functions](../../reference/ffi/).

## Code you did not write

A teammate, a library or a model wrote it, and you are reviewing it. The
signature shows you the dependencies and typed errors before you read the body.
Mistakes are compile errors with codes, `flick explain <code>` explains a code,
and `--diagnostics json` gives tools one event per line.

The source is about as long as the same app in Go and React.
[`tools/tokens`](https://github.com/bondiano/flick-lang/blob/main/tools/tokens/index.mjs)
counts `examples/conduit` against the RealWorld reference of the same app:
`node tools/tokens/index.mjs` repeats the count. With GPT's `o200k_base` the two
are about even: 29,979 tokens against 29,778 on 2026-11-18, a ratio of 1.01.
With Claude's tokenizer the ratio was 0.93 on 2026-11-05; the tool counts that
too when `ANTHROPIC_API_KEY` is set. It is one app, so treat these as a sanity
check.

## Who Flick is not for yet

- **Projects that need a stable language.** Flick is at version 0.1, and a minor
  release may break programs before 1.0.
- **Teams that expect a large ecosystem.** Beyond the standard library there are
  few Flick packages.
- **Pages that must ship little JavaScript.** A UI program carries React and
  Flick's runtime. Measured with `just bundle-size` on 2026-11-18, the UI
  programs this repository tracks were 80–92 KB gzipped, and 116–128 KB with
  the Effect adapter.
- **Other platforms.** The [native VM](../../reference/vm/#native-windows) can open a window, read input and clear a frame. Flick has no desktop widget toolkit or mobile target. A WebAssembly
  target is planned and not on `main` yet.
- **Teams already productive with TypeScript and Effect.** On JavaScript, Flick
  runs on its own runtime by default, or on the same Effect through an adapter
  (`[target.js] runtime = "effect"`), where adopting it is a choice of source language, not
  of runtime. [Effect coverage](../../reference/runtime/#effect-coverage) lists what of
  Effect Flick reaches.

## Next

[Getting started](../getting-started/) installs the compiler and runs a first
program. The [reference](../../reference/types/) describes the language in full.
