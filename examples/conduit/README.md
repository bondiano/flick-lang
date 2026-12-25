# Conduit in Flick

[RealWorld](https://github.com/realworld-apps/realworld)'s Conduit, a Medium
clone, written end to end in Flick. A Void server on Go or Node.js with
Effect talks to PostgreSQL. The browser and the server share a typed API
contract. The [vendored RealWorld suites](vendor/realworld/SOURCE.md)
check the API with Hurl and the frontend with Playwright.

The application defines no foreign bindings. Its queries and migrations
are checked `sql` blocks. JavaScript starts the browser entry and runs the
build and test tools.

```
contract/   the API as types: endpoints, wire forms, errors (a lib, built for js and go)
server/     the API on Go (default) or Node.js with Effect, over PostgreSQL
client/     the pages on the js target, built with Vite
vendor/     the RealWorld spec, theme and test suites, unchanged
```

## Running it

You need Docker, Go, Node with pnpm, and a `flick` built from this
checkout with the matching source packages. From the repository root,
run `pnpm install --frozen-lockfile`. For the Node server, build the local
runtime and adapter with `pnpm -C runtime build` and
`pnpm -C packages/effect-ts build`. The latter provides the PostgreSQL
driver in this workspace.

```sh
just conduit-run          # builds both, starts PostgreSQL and the server: http://127.0.0.1:8000
```

To run the server binary directly from this directory against an existing
PostgreSQL on port 54329, build the browser files first:

```sh
pnpm --dir client build
flick build --package server
DATABASE_URL=postgres://postgres:conduit@localhost:54329/postgres \
  JWT_SECRET=conduit-api PORT=8037 server/dist/flick-main
```

For Node.js, use the same database, browser files and server sources.
Stop the first process before reusing its port.

```sh
flick run build-node
DATABASE_URL=postgres://postgres:conduit@localhost:54329/postgres \
  JWT_SECRET=conduit-api PORT=8037 node server/dist/flick-main.js
```

Open `http://127.0.0.1:8037/`. The server serves `client/dist` by default;
set `STATIC_DIR` to another built client directory if needed. It listens on
`0.0.0.0` so it is also reachable on the machine's IPv4 addresses.

From this directory, `flick run <name>` runs the steps of
[`flick.toml`](flick.toml):

| Script | What it does |
| - | - |
| `lint` | `flick fmt --check` and `flick check --warnings-as-errors` over all three packages, under tight `[lint]` thresholds |
| `test` | every package's tests; the server's API suite starts its own PostgreSQL in Docker |
| `build` | builds every package |
| `db`, `migrate` | a PostgreSQL on port 54329, and the migrations applied to it |
| `build-node` | the same server with `--target js --runtime effect` |
| `api`, `api-node` | RealWorld Hurl against Go or Node.js with a fresh database (needs `hurl`) |
| `e2e`, `e2e-node` | RealWorld Playwright against the client served by Go or Node.js (set `CHROMIUM`, or `pnpm --dir client exec playwright install chromium`) |
| `ci` | lint, package tests and both RealWorld suites on each server |

[The acceptance runner](run-realworld.mjs) starts PostgreSQL 17 in a fresh
container, allocates a port and waits for a successful response. The API
check verifies that a duplicate bind fails before reporting readiness.
It holds a table lock, aborts a blocked tags request and checks in
PostgreSQL that the waiter disappears before releasing the lock. A new
request must still succeed. Both suites send SIGTERM, expect exit 143
and check that the listener and database sessions are gone before
stopping PostgreSQL.

To work on the client, run the server (`flick run --package server main`
with `DATABASE_URL` and `JWT_SECRET`) and `pnpm --dir client dev`: Vite rebuilds
a changed module and keeps the page's state, and sends `/api` to the
server on `API_PORT` (8000).

## A tour

### One contract, two targets

[`contract`](contract/flick.toml) is a source package. The client and
server compile it for their own targets. `void-http` provides `HttpApi`
and its derivation. The client uses `Runner.Browser` from `void-browser`
and passes `Conduit.Api.Request` values to the generated endpoints.
`Conduit.Api.prefix` sets the base path for the client and the server.
The server takes `Config` from `void-rpc` and composes its providers through
[`void-app`](../../packages/void-app). The API tests independently expect
the RealWorld paths under `/api`.

### Every path, one type

The paths of the API are values of one type that derives `Url`
([`Conduit.Route`](contract/src/Conduit/Route.fl)). A last field of
another route type is the rest of the path, so the type covers the whole
REST surface:

```flick
type ApiRoute =
  | Users (Option UserAction)                 // /users, /users/login
  | User                                      // /user
  | Profiles Username (Option ProfileAction)  // /profiles/:username[/follow]
  | Articles (Option ArticleRoute)            // /articles, /articles/feed, /articles/:slug/…
  | Tags
  deriving Eq, Show, Schema, Url
```

The endpoints ([`Conduit.Api`](contract/src/Conduit/Api.fl)) are records
that derive `HttpApi`. Each names its path with those constructors, the
type of each parameter in place of a value, its request parts, its answer
and the errors it may answer with:

```flick
type alias Users = {
  follow : Authed (Post FollowUrl { path : ProfilePath } ProfileBody {Unauthorized, NotFound})
  …
} deriving HttpApi { headers = Credentials }
```

`FollowUrl` names `Profiles Username (Some Follow)`, which is
`/profiles/:username/follow`. A misspelt path is a type error. `Authed` and `MaybeAuthed` say which
endpoints need a user. The server mounts the whole API under `/api`
(`HttpApi.Mount.under`), and its OpenAPI document comes from the same
value:

```sh
flick schema export Conduit.Server.Routes.api --target openapi-3.1 --out openapi.json
```

In an editor, `Api.` after `import Conduit.Api as Api` lists the groups,
`Api.Public.` their companions, and hovering `Public` shows its doc.

### Typed errors

Each error of the API is a type with a
[`Problem`](contract/src/Conduit/Problem.fl) instance: its status and the
RealWorld body. A handler fails with `Unprocessable problems`, and a
client catches the same constructor:

```flick
try (Session.call request Api.Public.endpoints.login).user with
| Unauthorized found -> …
| Unprocessable found -> …
```

### The schema is its migrations

[`Conduit.Server.Schema`](server/src/Conduit/Server/Schema.fl) holds the
database as `sql migration` declarations. Each table they leave is a type
of the module, so the typed queries read exactly the columns the
migrations make, and `migrations` is what `Database.Migrate.run` applies
when the server starts:

```flick
sql migration 1 "conduit" {
  create table users (
    id bigint primary key generated always as identity,
    username text not null unique,
    …
  );
  …
}
```

A query names tables and columns of that schema
([`Conduit.Server.Articles`](server/src/Conduit/Server/Articles.fl)), with
joins, aggregates and subqueries; its row type is checked against what it
selects.

### Services and lifetime

The server's handlers say what they need in their types:
`{Session, Database, Crypto.Crypto | r; Unauthorized, NotFound}`.
[`Conduit.Server.Main`](server/src/Conduit/Server/Main.fl) reads its
settings with `Config`, provides the database, the signing key and the
system's cryptography as layers, and adds `Void.Server.platform.layer`
and the file system. `Void.Server.run` starts the
[`Conduit.Server.App`](server/src/Conduit/Server/App.fl) handler, reports
the address only after binding, and keeps the listener in a scope inside
the database layer. On interruption the listener drains before the pool
closes. Passwords are
PBKDF2 (`Crypto.hash_password`), tokens HS256 JWTs (`Jwt`), and the
validation of every request is a pure module
([`Validate`](server/src/Conduit/Server/Validate.fl)) with tests of its own.

### End-to-end tests in Flick

[`ApiTest`](server/test/Conduit/Server/ApiTest.fl) tests the API as
Fastify's `inject` does: typed requests of the contract's endpoints go to
the server's own router in the same process, `HttpApi.Inject.call`, and
come back as typed answers. The tests are a `Test.suite` whose layer is
its `beforeAll` and `afterAll`:
[`Postgres`](server/test/Conduit/Server/Postgres.fl) starts PostgreSQL in
Docker from Flick with `ChildProcess`, migrates it, and stops it after the
last test.

```flick
import Test

tests : List Test.Test
let tests = [Test.suite "the API over PostgreSQL" services (accounts ++ publishing)]
```

### The client

[`Conduit.Client`](client/src/Conduit/Client/Main.fl) is the RealWorld
frontend on the js target, rendered with React:

- The pages are a type that derives `Url`
  ([`Route`](client/src/Conduit/Client/Route.fl)), so `/profile/ada/favorites`
  is `Profile "ada" (Some Favorites)` and a link names its page.
  `Atom.route` holds the page of the address bar; writing it navigates.
- Data is queries keyed by the reader and the page (`Atom.family`,
  `Atom.query`), which mutations of the same keys load again.
- Forms bind their inputs to states (`Ui.field`), and actions
  (`Action.exhaust`) send them as typed requests.
- The token lives in `Atom.stored "jwtToken"`, so a session survives a
  reload.
- Article bodies go through `Markdown.to_html`, which escapes every text:
  the spec's XSS tests pass by construction.
- The look is the client's own two-ink press theme
  ([`theme.css`](client/src/theme.css)): warm paper, one fluoro ink and one
  indigo ink, Anton/Figtree/Source Serif/Plex Mono. The classes the spec's
  tests find by are unchanged; the vendored theme stays untouched.

## Tests at a glance

From the repository root, `just conduit-realworld` runs the acceptance
gate with Docker, Hurl and Chromium. It first installs the Go server's
dependencies from a local release fixture, removes the source and seed,
then reinstalls from the lock file offline and runs Hurl on that build.
It also runs Playwright on the workspace Go server, then Hurl and
Playwright on Node.js with the Effect adapter. Each run gets a fresh
database. The server's native JavaScript runtime and Cloudflare Workers
are outside this gate.

| Suite | Where | Runs |
| - | - | - |
| unit | `contract/test`, `server/test/…/CoreTest.fl`, `client/test` | `flick test` |
| API, in process | `server/test/…/ApiTest.fl` | `flick test` (Docker) |
| API, over HTTP | RealWorld Hurl | `flick run api`, `flick run api-node`, `just conduit-api` (Go) |
| frontend | RealWorld Playwright, `fullstack` mode | `flick run e2e`, `flick run e2e-node`, `just conduit-e2e` (Go) |
| independent releases | `tools/http-compat`, `compat/` (4-pair matrix + live migration & rollback) | `just conduit-compat` |

See the [independent client and server releases handbook](../../docs/src/content/docs/handbook/independent-releases.md)
and [`tools/http-compat/README.md`](../../tools/http-compat/README.md) for the
supported client/server matrix, expand-cutover-contract order, declared
`v2-bridge` rollback floor, and redacted CI evidence bundle.
