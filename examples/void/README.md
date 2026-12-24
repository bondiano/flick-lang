# Void on Node.js

This example consumes [void-app](../../packages/void-app/) as an ordinary
source package alongside `std`, `http` and `rpc`. It uses the Effect adapter.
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

Run `just fullstack-starter` for the fetched-package test and the separate
fullstack template's browser test. The tests use temporary projects and
local archives. See [the ownership and migration guide](../../docs/src/content/docs/reference/server-fn.md#composing-a-void-application).
