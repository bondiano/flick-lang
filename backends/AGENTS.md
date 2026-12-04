# backends

The official code generators ship as components of the
[`flick:backend`](../flick-backend/AGENTS.md) world. The [JS emitter](js/README.md)
generates JavaScript and TypeScript. The Go emitter generates one Go module per
entry and embeds `runtime-go`. The Wasm emitter builds WIT components, WASI
commands and core modules for Node and browsers. All three read portable
`flick_ir` and the inputs declared by their descriptors. Keep `flick-core`
out of their dependency graph.

## Layout

- `<name>/src/codegen/` — the emitter.
- `<name>/src/component/` — the world's exports: request data, optimize,
  emit.
- `<name>/package/` — `component.wasm` and its pin `backend.json` with the
  ranges its descriptor accepts. A compiler built from this checkout reads
  them (`flick/src/backends/official.rs`); a release resolves them from the
  release a tag `backend-<name>-v<version>` publishes (`backends.yml`).
- `flick/src/backends/request/` — the projections the host sends.
- `flick-core/src/codegen/` — emitter tests, linking these crates natively.

## Rules

- `flick build/run/test` run the committed `package/component.wasm`.
  After changing anything a component links, run `just update-component
  <name>`, or the CLI and the e2e suites keep the old code. The browser
  compiler (JS) and `flick-core` tests see a change at once.
- The JS and Go images embed the binding tables `flick-backend-support/build.rs`
  reads; the Go image also embeds `runtime-go/flickrt`, its optional
  packages and `go.mod`/`go.sum` (`go/build.rs`).
- Find built-ins through `Program.lang` by role (`flick-ir/src/lang.rs`),
  not by module or name; their target forms belong here.
- Go tables of `packages/*/src/go/` bind foreign keys to `flickrt`; their
  format is on `Bindings::parse` in `go/src/codegen/foreign.rs`.

## Checks

- `cargo test -p flick-core --lib codegen::` and the JS README's
  standalone checks.
- Run `just check-component <name>` for each affected emitter (`js`, `go`,
  `wasm`), then `just wasm-backends`.
- The "IR, lowering or optimization" row of the
  [validation matrix](../docs/agents/validation.md).
