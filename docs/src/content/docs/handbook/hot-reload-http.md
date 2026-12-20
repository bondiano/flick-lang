---
title: Hot-reloading an HTTP server on the VM
description: Attach a REPL to a live VM HTTP server, hot-swap handlers over keep-alive connections, migrate Ref state atomically, and restart from a warm .fvm image.
---

The Flick VM runs native HTTP servers with `Http.Server.serve`, allows an
authenticated REPL to attach at safe points without stopping traffic, swaps
handler functions in place over open HTTP/1.1 keep-alive connections, migrates
live `Ref` state cells atomically with pure `Old -> New` functions, and saves
warm `.fvm` snapshots that boot directly on every VM execution tier.

This chapter walks through
[`examples/http-hot-reload`](https://github.com/bondiano/flick-lang/tree/main/examples/http-hot-reload)
end to end. Every command and transcript below is checked automatically by
`flick/tests/cli/vm_http_hot_reload_guide/mod.rs` against the real `flick` CLI and
live TCP sockets.

You should already know how to [run a Flick project](../../start/getting-started/)
and use the [REPL](../../reference/repl/). For listener architecture and worker
threads, see [HTTP servers on the VM](../../reference/backends/#http-servers-on-the-vm).

## The example server

`examples/http-hot-reload/src/App/Main.fl` defines a small JSON API with a
`State` record, pure helpers, and a top-level `handle` function passed directly
to `Http.Server.serve`:

```flick
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Http.Method
import Host
import Platform
import Http.Server
import Effect
import Http.ServerError
import App

type alias State = { visits : Int }

initial_state : State
let initial_state = { visits = 0 }

json_ok : String -> ServerResponse
let json_ok body =
  Http.ServerResponse.text body {
    ...Http.ServerResponse.defaults
    contentType = Some "application/json"
  }

json_not_found : Unit -> ServerResponse
let json_not_found () =
  Http.ServerResponse.text "{\"error\":\"not found\"}" {
    ...Http.ServerResponse.defaults
    status = Some 404
    contentType = Some "application/json"
  }

render_stats : State -> String
let render_stats s = "{\"visits\":" ++ show s.visits ++ ",\"version\":\"v1\"}"

handle : ServerRequest ->{Prelude.State} ServerResponse
let handle request =
  match (Http.ServerRequest.method request, Http.ServerRequest.url request) with
  | (Http.Method.GET, "/stats") -> json_ok (render_stats initial_state)
  | _ -> json_not_found ()

main : Unit ->{Prelude.State, Host.Environment, Host.Console, Async; AppError} Unit
let main () =
  let port = Option.with_default 3000 (Option.bind String.to_number (Platform.env "PORT"))
  provide Http.Server.layer_services {
    try
      scope {
        let server =
          Http.Server.serve
            { host = "127.0.0.1"; port = port; gracefulShutdownTimeout = None }
            handle
        Platform.stdout_line
          ("listening on " ++ Http.Server.format_address (Http.Server.address server))
        Effect.never ()
      }
    with
    | Http.ServerError.ServeError _ -> App.fail ("cannot listen on port " ++ show port)
  }
```

Two details make this layout ready for live updates:

- Passing the top-level global `handle` directly to `Http.Server.serve` lets
  `:redef` relink the listener's active callback slot when `handle` is replaced.
- Module initialization in Flick is formally pure (`FLICK-E001`), so `.fl`
  modules keep initial data such as `initial_state` pure, while live mutable
  `Ref` cells are created at runtime (inside `main` or, for interactive
  inspection, migration, and warm `.fvm` snapshots, with `let!` in the live
  session).

## 1. Start the server with `--attach`

Open Terminal 1 in `examples/http-hot-reload` and start the server on the VM
with the attach listener enabled:

```sh
cd examples/http-hot-reload
flick run --target vm --attach
```

Pass `PORT=0` to ask the OS for an ephemeral port, or pass an explicit socket
path such as `--attach /tmp/http-hot-reload.sock`. The server writes its attach
endpoint to stderr and its HTTP address to stdout:

```text
[flick-attach] listening on unix:///run/user/1000/flick/attach-12345.sock
listening on http://127.0.0.1:3000
```

In Terminal 3, confirm the v1 handler responds over HTTP/1.1:

```sh
curl -s http://127.0.0.1:3000/stats
```

```text
{"visits":0,"version":"v1"}
```

## 2. Attach a REPL and inspect live definitions

In Terminal 2, connect to the running server (or pass `--attach <socket-path>`
if multiple attachable VM processes are running):

```sh
flick repl --attach
```

Inspect the loaded types, values, and module exports without interrupting the
HTTP listener:

```text
flick> :t initial_state
{ visits : Int }
flick> :t handle
ServerRequest ->{State} ServerResponse
flick> initial_state
{ visits = 0 } : { visits : Int }
flick> :browse
Modules (17): App, App.Main, Effect.Core, Exit, Failure, Host, Http.Etag, Http.Platform, Http.Server, Http.ServerRequest, Http.ServerResponse, Instances, Layer, Option, Platform, Scope, String
Globals in App.Main:
  handle : ServerRequest ->{State} ServerResponse
  initial_state : { visits : Int }
  json_not_found : Unit -> ServerResponse
  json_ok : String -> ServerResponse
  main : Unit ->{Console, Environment, Async; AppError} Unit
  render_stats : { visits : Int } -> String
```

The REPL client compiles every query locally against the interfaces reported by
the server over `flick-attach/0.1` and evaluates expressions at VM safe points.

## 3. Add live `Ref` state and hot-swap `handle` over keep-alive

Keep the same `flick repl --attach` session open in Terminal 2. Allocate a
persistent `Ref State` cell in the running server heap with `let!`, inspect it,
and hot-swap `App.Main.handle` to serve `GET /health`, `POST /visit`, and
`GET /stats`. The cell is a `Ref` of `std`, and the new `handle` names
`Http.Method`: the session imports each module before it uses it:

```text
flick> import Ref
flick> let! state = Ref.make initial_state
state = ref { visits = 0 } : Ref { visits : Int }
flick> :t state
Ref { visits : Int }
flick> Ref.get state
{ visits = 0 } : { visits : Int }
flick> format_v2 : State -> String
.. let format_v2 s = "{\"visits\":" ++ show s.visits ++ ",\"version\":\"v2\"}"
flick> import Http.Method
flick> :redef handle : Http.ServerRequest.ServerRequest ->{Prelude.State} Http.ServerResponse.ServerResponse
.. let handle request = match (Http.ServerRequest.method request, Http.ServerRequest.url request) with | (Http.Method.GET, "/health") -> json_ok "{\"status\":\"ok\"}" | (Http.Method.POST, "/visit") -> json_ok (format_v2 (Ref.update_and_get state ({ ..._1; visits = _1.visits + 1 }))) | (Http.Method.GET, "/stats") -> json_ok (format_v2 (Ref.get state)) | _ -> json_not_found ()
redefined handle : ServerRequest ->{State} ServerResponse (0 cells migrated; 0 dependents re-linked)
```

Notice that `App.Main.handle` keeps its exact type signature
`ServerRequest ->{State} ServerResponse`, and the update closure uses record spread
`({ ..._1; visits = _1.visits + 1 })` so extra fields added during a later
migration stay intact.

In Terminal 3, send requests over a single persistent HTTP/1.1 keep-alive
connection (for example, one `curl` invocation reusing the same TCP socket):

```sh
curl -s http://127.0.0.1:3000/stats \
  --next -s -X POST http://127.0.0.1:3000/visit \
  --next -s -X POST http://127.0.0.1:3000/visit \
  --next -s http://127.0.0.1:3000/health
```

```text
{"visits":0,"version":"v2"}
{"visits":1,"version":"v2"}
{"visits":2,"version":"v2"}
{"status":"ok"}
```

The open TCP connection never drops, and `Ref.get state` in Terminal 2 observes
the live mutations immediately.

## 4. Migrate the `State` record type atomically

Before changing `State`, verify how the VM protects live traffic against bad
updates:

1. **Incompatible `:redef` is refused** before mutating the process:

```text
flick> :redef handle : Int -> Int
.. let handle n = n + 1
refused `:redef` for `handle` (defined in `App.Main`):
  old type: ServerRequest ->{State} ServerResponse
  new type: Int -> Int
  reason: type mismatch between `Int -> Int` and `ServerRequest ->{State} ServerResponse` (Types(Con { module: "Http.ServerRequest", name: "ServerRequest" }, Con { module: "Prelude", name: "Int" }))
hint: enter a plain declaration without `:redef` to shadow `handle`, or supply a migration (`:redef ... with <Old -> New>` / `:migrate <cell> <fn>`).
```

2. **A failing migration rolls back atomically** with zero heap leaks and leaves
   `state` untouched:

```text
flick> :redef type alias State = { visits : Int; label : String } with fun _ -> todo
migration failed and rolled back atomically (session unchanged): migration for `Repl.P2.state` failed (rolled back): Repl.Redef6:27: `todo` reached
```

Now evolve `State` with a pure `Old -> New` migration function that preserves
`visits` and adds `label = "warm"`, then update `handle` to include `label` in
JSON responses:

```text
flick> :redef type alias State = { visits : Int; label : String } with ({ visits = _.visits; label = "warm" })
redefined type State (1 cell migrated)
flick> Ref.get state
{ label = "warm", visits = 2 } : { label : String; visits : Int }
flick> format_v3 : State -> String
.. let format_v3 s = "{\"visits\":" ++ show s.visits ++ ",\"label\":\"" ++ s.label ++ "\",\"version\":\"v3\"}"
flick> :redef handle : Http.ServerRequest.ServerRequest ->{Prelude.State} Http.ServerResponse.ServerResponse
.. let handle request = match (Http.ServerRequest.method request, Http.ServerRequest.url request) with | (Http.Method.GET, "/health") -> json_ok "{\"status\":\"ok\"}" | (Http.Method.POST, "/visit") -> json_ok (format_v3 (Ref.update_and_get state ({ ..._1; visits = _1.visits + 1 }))) | (Http.Method.GET, "/stats") -> json_ok (format_v3 (Ref.get state)) | _ -> json_not_found ()
redefined handle : ServerRequest ->{State} ServerResponse (0 cells migrated; 0 dependents re-linked)
```

For individual cells, `:migrate <cell> <fn>` runs the same pure atomic
migration pipeline on one binding. Here is the migrated record shape in plain
Flick:

```flick
type alias OldState = { visits : Int }
type alias NewState = { visits : Int; label : String }

migrate_state : OldState -> NewState
let migrate_state s = { visits = s.visits; label = "warm" }
```

In Terminal 3, query the server again on the open connection:

```sh
curl -s http://127.0.0.1:3000/stats \
  --next -s -X POST http://127.0.0.1:3000/visit
```

```text
{"visits":2,"label":"warm","version":"v3"}
{"visits":3,"label":"warm","version":"v3"}
```

The live visit counter (`2`) survived the record layout change intact and
incremented cleanly to `3`.

## 5. Save a warm `.fvm` image and restart directly

From the same attached REPL in Terminal 2, snapshot the running VM's code,
hot-swapped `handle`, and migrated `Ref State` heap into a `.fvm` image:

```text
flick> :image save server-state.fvm
saved VM image to server-state.fvm (150694 bytes, 26 modules, 81 initialized globals); skipped host resources (not serialized; reopen on restart): http://127.0.0.1:3000 (Http.Server.listener)
flick> :quit
```

Stop the running server in Terminal 1 with `Ctrl-C` (or `SIGTERM`). Its stderr
log records only connection events and swapped symbol names — never tokens or
runtime values:

```text
[flick-attach] listening on unix:///run/user/1000/flick/attach-12345.sock
[flick-attach] client connected (unix)
[flick-attach] hot swap committed: App.Main.handle
[flick-attach] hot swap committed: Repl.P2.state
[flick-attach] hot swap committed: App.Main.handle
[flick-attach] client disconnected (unix)
```

Restart the server directly from `server-state.fvm` on the default VM tier
(the Engine, with native code on native hosts, or `--native off` /
`--vm-tier reference` — no `--vm-tier reference` override is required for
warm images), using either `flick run --target vm` or
the standalone `flick-vm run` runtime (`:image load` is intentionally disabled
on an attached REPL so the process reopens host resources cleanly on restart):

```sh
flick run --target vm server-state.fvm
```

```text
listening on http://127.0.0.1:3000
```

Verify that the newly opened TCP listener serves the migrated state and
hot-swapped v3 handler immediately:

```sh
curl -s http://127.0.0.1:3000/stats \
  --next -s -X POST http://127.0.0.1:3000/visit \
  --next -s http://127.0.0.1:3000/health
```

```text
{"visits":3,"label":"warm","version":"v3"}
{"visits":4,"label":"warm","version":"v3"}
{"status":"ok"}
```

## How live updates stay safe

### In-flight requests, two-version frames, and keep-alive relinking

- **Two-version code and store**: A hot swap commits only at a VM safe point.
  Active call frames, parked fibers, suspended continuations, and closures
  captured before the swap keep their existing `CodeId` (`v_old`) and finish
  cleanly. Subsequent global lookups of `App.Main.handle` resolve to `v_new`.
  During a `Ref` migration, the VM allocates a fresh versioned `Cell` for
  `New` while keeping the pre-migration `Cell` intact for any in-flight frame
  that already loaded the old `Ref` handle.
- **Worker decertification**: At startup, pure handlers may be certified onto
  private HTTP worker VMs. When any swap commits, `relink_http_handlers` calls
  `decertify()` on every live listener so worker threads hand subsequent
  requests back to the owner VM, where the updated bytecode and shared `Ref`
  state live.
- **Keep-alive relinking**: Because `Http.Server.serve options handle` stores
  the handler closure on the listener entry, `relink_http_handlers` replaces
  that slot whenever `App.Main.handle` is swapped. Existing HTTP/1.1 keep-alive
  TCP sockets stay open and run the new handler on the very next request.

### Why host resources are never serialized into `.fvm` images

Operating-system handles — TCP listeners (`Http.Server.listener`), accepted
client sockets, open file descriptors, and child processes — belong to the live
kernel process table and cannot be copied into a portable image file.

- `:image save` snapshots all loaded modules, hot-swapped bytecode/IR, pure
  globals, closures, and live `Ref` cells, while omitting active host resources
  and printing them in the summary.
- Warm `.fvm` images execute directly on Reference and on the Engine, with or
  without native code (disabling
  compile-time closed-dictionary folding of pre-initialized globals and keeping
  warm HTTP callbacks on the owner VM so migrated state is always observed).
- When `flick run --target vm server-state.fvm` starts, the VM restores the
  snapshotted heap and globals, then enters `App.Main.main`, which calls
  `Http.Server.serve` to bind a fresh TCP listener using the restored
  hot-swapped `handle` and migrated `Ref` cells.

### Security, capabilities, and `--attach` isolation

- **Off by default**: `flick run --target vm` never opens an attach socket
  unless `--attach` is passed explicitly, in both debug and release profiles
  (and standalone `flick-vm run` or `--exe` binaries embed no attach listener
  at all).
- **Authentication**:
  - Unix domain sockets (the default) are created with mode `0600` inside an
    owner-only runtime directory and verify kernel peer UID credentials on
    every connection.
  - TCP listeners (`--attach 127.0.0.1:9000`) require an explicit address and
    generate a 256-bit random token written to a `0600` file
    (`--attach-token-file <path>`), verified with constant-time comparison
    before any request is processed.
  - Only one attach session may be active at a time; concurrent connections are
    refused.
- **Capabilities and bounded execution**: Every `eval` and `hotSwap` payload
  passes CBOR depth/size budgets, memory-IR validation, sandbox capability
  checks (`net`, `env`, `fs`, `process`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input`),
  and Engine register-bytecode verification before executing at a VM safe point.
  This example requires `net` (for `Http.Server.serve`) and `env` (for
  `Platform.env "PORT"`); denying either capability on a standalone run (for
  example `flick-vm run --deny net server-state.fvm`) rejects the image before
  binding a socket. Attach evaluations run under a finite fuel bound
  (`5,000,000` steps by default), and pressing `Ctrl-C` in the attached REPL
  sends `interrupt` to cancel only the attach evaluation task — never the
  server process.
- **Secret-free diagnostics**: Server logs record client connections, refusals,
  and swapped binding names, and never log authentication tokens or runtime
  values.

For the full VM execution tier, `.fvm` image format, attach protocol, sandbox,
and embedding specification, see the [Virtual machine reference](../../reference/vm/).
