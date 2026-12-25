---
title: "Server functions"
---

A `server fn` is a function that runs on the server and that any code,
the browser included, calls by its name. Declare the `void-rpc` package in
[project dependencies](../project/#flick-dependencies). The built-in
`server` plugin generates the endpoint, the client call and the codecs
from one declaration. Import `Server` to name the service or handler.

```flick
module App.Shop exposing (Order, OutOfStock, place)

import Server
# import App.Db

type alias Order = { item : String; count : Float }
  deriving Schema

type error OutOfStock = OutOfStock String
  deriving Schema

/// count <= 3
place : Order ->{Server.Server, App.Db.Db; OutOfStock} String
server fn place order =
  if order.count > 3 then Fail.fail (OutOfStock order.item)
  else App.Db.save order
```

The signature right above `server fn` is what the server runs: its
parameters, the services it needs and its errors. Only the last arrow runs:
`String -> Float ->{Server.Server} String` takes two parameters. Callers see another type:

```flick
# import Rpc
#
# type alias Order = { item : String; count : Float }
# type error OutOfStock = OutOfStock String
#
place : Order ->{Async; Rpc.ClientError, OutOfStock} String
# let place order = order.item
```

The client call can suspend, so it requires `Async`. The server supplies
`Server.Server` and `App.Db.Db`. A client entry can therefore make the
call inside an action or a task such as `Atom.task (task { place order })`. A declared error comes back as itself; `Rpc.ClientError` says
the call did not reach the server or its answer did not decode. A call goes
to `Server.path` (`/_flick/fn`) at the origin of the innermost
`Server.with_origin`, and without one at the page's origin in a browser
(see [Outside a browser](#outside-a-browser)).

Secrets stay on the server the same way: `Config.redacted` needs
`Server.Server`, so a client entry that would read a password or a key is
`FLICK-E009`, and neither its name nor its value is in the page's bundle.

While `Server.handler` serves a function in a process, a call of it made
in that process, as a page rendered on the server makes, runs in memory:
with the handler's services, the headers of the request being served, and
what crosses written and read by its codecs, as over HTTP. A task an atom
runs while the page renders is part of the request's trace too.

## Outside a browser

A program that is not a page, such as a command-line client or a test,
has no origin of its own. `Server.with_origin` gives the calls of a task one,
and outside it such a call fails with `Rpc.ClientError`. Because the
call reads nothing from the environment, a program that takes the
server from a variable reads it itself and names `Host.Environment` in its row:

```flick
# import Server
# import Rpc
# import Host
# import Platform
# type alias Order = { item : String; count : Float }
# type error OutOfStock = OutOfStock String
#
# place : Order ->{Async; Rpc.ClientError, OutOfStock} String
# let place order = order.item
#
main : Unit ->{Host.Environment, Host.Console, Async; AppError} Unit
let main () =
  let origin = Option.with_default "http://127.0.0.1:3000" (Platform.env "FLICK_SERVER_URL")
  let placed =
    try Server.with_origin origin (task { place { item = "tea"; count = 1 } }) with
    | OutOfStock item -> "out of stock: " ++ item
    | Rpc.ClientError message -> message
  Platform.stdout_line placed
```

In a browser `Server.with_origin` sends the calls to another origin than
the page's, which then needs CORS (see [On the go target](#on-the-go-target)).
A call that runs in memory stays in memory within it.

## Serving

`server place` is the implementation, a `Server.Function r` whose row `r`
holds `Server` and what the body needs. `Server.handler` serves a list of
them on one route; a client entry that names `server place` reaches
`Server` and is refused.

```flick
# import Http.ServerRequest exposing (ServerRequest)
# import Http.ServerResponse exposing (ServerResponse)
# import Server
# import App.Db
# import App.Shop
#
serve : Unit ->{Scope s, Server.Server, App.Db.Db} (ServerRequest ->{Async} ServerResponse)^{s}
let serve () = Server.handler [server App.Shop.place]
```

Mount the handler on `Http.Router` as a POST of `Server.path`:

```flick
# import Http.ServerRequest exposing (ServerRequest)
# import Http.ServerResponse exposing (ServerResponse)
# import Http.Router
# import Http.Method
# import Server
#
# route : (ServerRequest ->{} ServerResponse) -> Http.Router.Route none none
let route = Http.Router.route (Some Http.Method.POST) Server.path _
```

## What crosses the network

The payload (the parameter, or a tuple of several), the success and each
error travel as JSON, so each has a
Schema witness: a record or tuple of witnessed types, `List`, `Option`, a
type that derives `Schema` (a type alias too). A type without one is
`FLICK-D001` at the function; the plugin checks the rest of the shape where
the function is declared (`std/E010`): pure arrows
before the last one, each parameter named, no type variables, the errors
listed.

## A public endpoint

Every `server fn` is a public endpoint: anyone who reaches the server can
call it with any payload, not only the program's own pages. `flick doc`
marks each one so.

## Who calls

A function that lists `Server.Unauthorized` among its errors is guarded:
its implementation is a `Server.Guarded`, which `Server.handler` takes only
through `Server.authenticated`. That runs a check on the headers of each
call and gives the function the service the check makes; a check that
fails with `Server.Unauthorized` answers the call with it, and the body
does not run. Serving a guarded function without `Server.authenticated`, or
guarding one that does not list `Server.Unauthorized`, is `FLICK-E011`.

```flick
# import Http.ServerRequest exposing (ServerRequest)
# import Http.ServerResponse exposing (ServerResponse)
# import Server
# import Http.Headers
#
service Session =
  user : Unit ->{} String

whoami : Unit ->{Server.Server, Session; Server.Unauthorized} String
server fn whoami () = Session.user ()

check : Http.Headers.Headers ->{; Server.Unauthorized} Session.Impl
let check headers =
  match Http.Headers.get "cookie" headers with
  | Some cookie -> { user = fun () -> cookie }
  | None -> Fail.fail Server.Unauthorized

# open_door : Unit ->{Server.Server} String
# server fn open_door () = "open"
#
# let example = task {
#   scope s {
# functions : (ServerRequest ->{Async} ServerResponse)^{s}
let functions =
  Server.handler (Server.authenticated Session check [server whoami] ++ [server open_door])
# ()
#   }
# }
```

The caller handles `Server.Unauthorized` as any declared error. Each call
has its own session, so concurrent callers do not see each other's. A call
made in memory while a page renders carries the headers of the page's
request, cookie included. Passing a guarded function to `Server.handler`
directly is a type error, and so is a function that needs `Session`
without listing `Server.Unauthorized` under `authenticated`: the session
would be left to whoever serves it.

## On the go target

A server entry built with `[build] target = "go"` (or `--target go`) serves `server fn` as one built
for the js target does: `Server.handler` answers the same POSTs of
`Server.path`, calls made in its process run in memory, and its other
calls go to the origin of `Server.with_origin`. So a Go backend serves a
frontend built for the js target from the same modules: build the client
entry for js and the server entry for go, each with its own `flick.toml`.

Neither server adds CORS headers: a page served from the same origin as
the functions calls them as it is, and a frontend on another origin needs
a CORS middleware on the router of `Server.handler`, on either target.

## Composing a Void application

The [Void example](https://github.com/bondiano/flick-lang/tree/main/examples/void)
runs a Node.js server on the Effect adapter (tier B). It is a source example
for a matching build of Flick, its packages and its JS backend. The [optional server entry](https://github.com/bondiano/flick-lang/blob/main/examples/void/todos/Server.fl)
runs the existing `fullstack` template on Void without changing its API or
browser code. The built-in template still works independently. No published
Void release is required.

A [plugin](https://github.com/bondiano/flick-lang/blob/main/packages/void-app/src/Void/App.fl)
is a record with a display name and a `Layer inputs errors outputs`. Use
`Layer.merge` directly where the application knows both providers. This lets
Flick report duplicate services (`FLICK-E004`) at the call site. A generic
wrapper can hide the overlap. For a dependent provider, use
`Layer.provide_merge` to supply its dependencies and keep both outputs.
Service rows determine dependencies. Reading a plugin's name does not
acquire its services or read configuration.

[App.Main](https://github.com/bondiano/flick-lang/blob/main/examples/void/src/App/Main.fl)
combines the Node platform with a `Greeting` layer. A verifier supplies
`Session` separately for each authenticated request. It reads a redacted
demo token on the server. Replace the demo verifier with your application's
session lookup. A malformed port fails before the listener starts.
The enclosing scope owns the RPC handler and the listener. Closing the scope
stops incoming requests before releasing the handler.

| Surface | Owner and migration |
| - | - |
| `Layer`, scopes, effects, `Schema`, codecs, typed URL values, HTTP clients and SQL | Keep their existing Flick imports. The application supplies live or test providers. |
| `server fn`, `server f`, `deriving HttpApi` | The trusted plugin registers the generators shipped with the Void providers. The compiler checks client reachability (`FLICK-E009`) and guarded implementations (`FLICK-E011`). |
| `@lang wire_codec`, `path_params`, `server`, `server_function`, `server_guarded` | `void-http` owns the first two roles and `void-rpc` the last three. Copying these roles or `flick:` bindings into an ordinary dependency fails with `FLICK-R016`. |
| `Http.Router`, `Http.Server`, `HttpApi`, `Server`, `Rpc`, `Config` | Declare `void-http` and `void-rpc`. Add the `void-app` source package to use `Void.Node.serve` for RPC and HTTP on one port or `Void.Server.run` for an existing handler. |
| `Runner.Browser`, `Runner.Cloudflare` | Declare `void-browser` for the browser and `void-http` for a Worker. Each Worker request gets its own `Env` bindings. |
| DOM, SSR, hydration, client routing and forms | [flick-ui](https://github.com/bondiano/flick-ui) owns these hosts and UI state. Keep existing `ui` consumers together until [the migration](https://github.com/bondiano/flick-ui/issues/14). Only public model data may enter a browser snapshot. |

From the repository root, `just fullstack-starter` tests the packaged
server and a fresh browser project. The server test fetches a tagged Git
fixture, removes the source and package seed, installs the lock offline
and builds. It checks startup failure, readiness, an unknown route,
concurrent accepted and rejected calls, and exactly one release on shutdown.
The browser test installs local npm archives. It runs the starter with both
server entries through Vite and Chromium, checks a hot update and scans
loaded scripts and the production bundle for server implementations. The Worker check calls
`fetch` locally with different bindings on concurrent requests.

[Conduit](https://github.com/bondiano/flick-lang/tree/main/examples/conduit)
uses `Void.Server.run` with PostgreSQL. The application migrates its database,
supplies the database, signing and filesystem layers and passes the API and
static file routes to the listener. Run `just conduit-realworld` for Hurl and
Playwright on Go and Node.js with Effect. It checks cancellation of a blocked
query and release of connections on shutdown. The native Flick runtime migration
is tracked in [#488](https://github.com/bondiano/flick-lang/issues/488).
