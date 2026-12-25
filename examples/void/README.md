# Void on Node.js

This example consumes [void-app](../../packages/void-app/) as an ordinary
source package alongside `std`, `http`, `void-http` and `void-rpc`. It uses the Effect
adapter. The server packages and the `void-browser` runner are part of this
checkout. The published `std-v0.5.0` tag predates them.
Build the compiler and JS runtime from the same revision. From the repository
root, run

```sh
just e2e-js-prepare
FLICK_STD_PATH="$PWD/packages/std" target/e2e/flick build --project examples/void
VOID_DEMO_TOKEN=local-demo PORT=3000 node examples/void/dist/flick-main.js
```

With the server running, check a public route and a guarded function.

```sh
curl -fsS http://127.0.0.1:3000/health
curl -fsS http://127.0.0.1:3000/_flick/fn \
  -H 'content-type: application/ndjson' -H 'authorization: Bearer local-demo' \
  --data-binary @- <<'JSON'
{"_tag":"Request","id":"1","tag":"App.Main.greet","payload":null,"headers":[]}
JSON
```

The first response is `ready`. The second contains `hello Ada`. Remove the
authorization header to get the typed `Unauthorized` failure. The token is
for this loopback demonstration only. The server chooses a free port when
`PORT` is absent. Interrupting the process releases the listener and prints
`closed` once.

## Use Void in a generated application

The [optional server entry](todos/Server.fl) uses the generated application's
`App.Api`, `App.Store` and browser as they are. It replaces the template's
manual RPC handler and HTTP platform setup with `Void.Node`. Its sample
`session=ada` cookie is only for local testing. Replace the verifier before
using a real account.

With a matching compiler, JS backend and npm packages, start in the
repository root and choose a new directory for the project.

```sh
export FLICK_STD_PATH="$PWD/packages/std" FLICK_BACKENDS_PATH="$PWD/backends"
export PATH="$PWD/target/e2e:$PATH"
flick new todos --template fullstack
cp examples/void/todos/Server.fl todos/src/App/Server.fl
cd todos
flick add void-app --path ../packages/void-app
flick install
flick dev
```

Open the URL Vite prints. The server and Vite proxy use port 3000 by
default. Set `PORT` for both with `PORT=3001 flick dev` if needed.

For a development checkout, `just fullstack-starter` at the repository root
packs the local npm dependencies and creates temporary projects outside the
workspace. It runs the generated application with each server entry. The
Void cases use a tagged Git fixture, remove its source, then reinstall
offline from the lock. Chromium checks the typed refusal and the accepted
write, reload, hot update and absence of server code in the scripts.
The [Conduit application](../conduit/) instead uses `Void.Server.run` to
own its HTTP listener on Go and on Node.js with Effect. Run
`just conduit-realworld` for the installed Go consumer, API cancellation
and PostgreSQL cleanup, and the same browser flows on both servers.
See [the ownership and migration guide](../../docs/src/content/docs/reference/server-fn.md#composing-a-void-application).
