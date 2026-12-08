# HTTP Hot Reload on the Flick VM

A JSON HTTP API with in-memory `Ref` state built to walk through live
hot-reloading, atomic state-record migration, and warm `.fvm` image restarts on
the Flick VM.

Start the server with the REPL attach socket enabled (defaults to port `3000`;
set `PORT=0` for an OS-assigned port):

```sh
flick run --target vm --attach
```

In a second terminal, attach a REPL to inspect live state, hot-swap `handle`,
migrate `State`, and save a warm `.fvm` snapshot:

```sh
flick repl --attach
```

See the full walkthrough in the handbook (`handbook/hot-reload-http`).
`flick/tests/cli/vm_http_hot_reload_guide.rs` verifies every step of the guide
end-to-end against this project.
