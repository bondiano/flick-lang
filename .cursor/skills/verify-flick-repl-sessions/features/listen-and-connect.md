# Headless RPC Server (`--listen`) and Remote Client (`--connect`)

## Sub-features

- `flick-repl/0.1` Content-Length framed JSON-RPC over `--listen stdio`, `--listen <unix.sock>`, and `--listen tcp:<host>:<port>`
- Core RPC methods: `describe`, `eval`, `evalBuffer`, `phraseAt`, `complete`, `typeAt`, `inspect`, `interrupt`, `restart`, `setBackend`, `shutdown`, and `auth`
- Owner-only (`0600`) Unix socket and TCP bearer-token discovery files
- Multi-client broadcast notifications (`state`, `output`, `result`, `diagnostics`)
- Remote `--connect` client actions: `--status`, `--eval`, `--file --line`, `--eval-file`, `--restart`, `--interrupt`, `--start` auto-launch, and streaming terminal mode

## How to get to it (user POV)

Run a shared REPL backend with `flick repl --listen stdio|<sock>|tcp:127.0.0.1:<port>` for IDE plugins or remote terminals, and connect one or more clients with `flick repl --connect <target>` (optionally `--start` to launch on demand) to evaluate phrases, files, or editor lines and stream shared output.

## Driving it with repl-rpc.py

Preconditions: `repl-rpc.py doctor` passes.

- **Full stdio RPC method sweep**: run `.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py rpc-stdio --requests-json '[{"method":"describe","params":{}},{"method":"eval","params":{"text":"let alpha = 42"}},{"method":"eval","params":{"text":"alpha + 1"}},{"method":"complete","params":{"text":"alp","offset":3}},{"method":"typeAt","params":{"text":"alpha + 1","offset":2}},{"method":"inspect","params":{"kind":"type","target":"alpha"}},{"method":"inspect","params":{"kind":"info","target":"alpha"}},{"method":"inspect","params":{"kind":"doc","target":"Int"}},{"method":"restart","params":{}},{"method":"eval","params":{"text":"alpha"}},{"method":"shutdown","params":{}}]'` -> returns `flick-repl/0.1`, `43 : Int`, completion items including `alpha`, hover markdown for `alpha : Int`, type/info/doc outputs, and restored `42 : Int` after `restart`.
- **Unix socket `--listen` + `--connect` actions**: start `flick repl --listen <tmp>/repl.sock`, verify socket permissions are `0600`, then run `flick repl --color never --connect <tmp>/repl.sock` with `--status`, `--eval 'let cx = 100' --eval 'cx + 23'`, `--file <fl> --line 1`, `--eval-file <fl>`, and `--restart` -> prints `backend: vm (flick-repl/0.1, flick 0.3.0)`, `123 : Int`, `30 : Int`, and `restarted vm; restored 1 declaration, 0 values`.
- **TCP `--listen tcp:127.0.0.1:<port>` bearer auth**: start server, read `discovery` JSON (`0600`), confirm unauthenticated `describe` returns JSON-RPC error `-32001` (`unauthorized: missing or invalid REPL bearer token`), and `auth` with valid `token` returns `{"authenticated": true}`.
- **Security & resilience probes**: test `complete` with non-UTF-8 char-boundary offset (`{"text":"привет","offset":1}`), passive unauthenticated TCP broadcast eavesdropping, `--connect --eval ':ls'`, and `--connect <missing.sock> --start --target bogus`.

## Gotchas

- **Product bug [CRITICAL SECURITY] (unauthenticated TCP clients receive all broadcast events)**: `transport.rs:246` calls `hub.register_client(client_tx)` **before** bearer-token authentication completes. Any passive unauthenticated TCP socket connecting to `--listen tcp:...` immediately receives every `state`, `output` (stdout), `result` (return values), and `diagnostics` broadcast from authenticated clients without ever supplying the token.
- **Product bug [CRITICAL CRASH] (non-UTF-8 byte offset in RPC `complete` panics worker thread and breaks the session)**: sending `complete` with `{"text":"привет","offset":1}` panics `flick-repl-worker` at `flick/src/repl/vm_engine.rs:519` (`byte index 1 is not a char boundary`), returns empty `{"items":[]}` with no error, and causes the **next** innocent `eval` to fail with `internal REPL error ... worker thread panicked` and force-restart the session.
- **Product bug [HIGH] (`--connect --start` discards child stderr and hangs 60 seconds on startup failure)**: if the auto-started `flick repl --listen` child exits immediately (e.g., invalid `--target`), `--connect --start` ignores child exit status, suppresses stderr, and polls the missing socket for the full 60-second timeout.
- **Product bug [MEDIUM-HIGH] (`--connect` and RPC `inspect` drop most REPL colon commands)**: `inspect` rejects `kind: "ls"` and `kind: "env"` (`unknown inspect kind`), and `--connect --eval` sends `:ls`, `:help`, `:backend` (without arg), `:set`, `:redef`, and `:reload` directly to `eval` as Flick syntax, failing with `1:1: expected an expression, found ':'`.
- **Transport syntax**: `--listen` expects `tcp:127.0.0.1:<port>` (colon, NOT `tcp://`; passing `127.0.0.1:<port>` without `tcp:` creates a Unix socket file in CWD, while `tcp://...` fails DNS lookup). Contrast with `--attach` which expects `tcp://127.0.0.1:<port>`.
