# VS Code REPL Client (`editors/vscode/repl-*.js`)

## Sub-features

- Content-Length JSON-RPC `FrameDecoder` (split chunks, multi-frame packets, multi-byte UTF-8)
- Automatic endpoint discovery: project Unix socket -> TCP discovery + bearer token -> `flick repl --listen stdio` fallback
- `createReplClient` lifecycle: `sendPhrase`, `sendSelection`, `sendFile`, `interrupt`, `restart`, `dispose`
- Status bar backend/busy indicator, inline result decorations (`=> <val> : <Type>`), and exact buffer-line diagnostics

## How to get to it (user POV)

Open a `.fl` file in VS Code, press `Shift+Enter` to evaluate the top-level phrase or selection at the cursor (or send the entire file), view inline results and buffer diagnostics, interrupt runaway loops from the status bar, and restart the session.

## Driving it with repl-editors.py

Preconditions: `repl-editors.py doctor` passes.

- **Full unit + live `FLICK_BIN` integration suite**: run `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py vscode --evidence /opt/cursor/artifacts/repl-verification/editors-vscode.json` -> all 7 tests pass (`let + expr`, type error at exact buffer line, infinite `loop ()` + `interrupt`, `restart`, Unix/TCP discovery, framing, decorations).
- **Mid-flight line deletion and concurrent `evalRange` probes**: drive `createReplClient` with a mock `vscode` host against `target/e2e/flick`, shrink the document while an `eval` is in flight, and fire a fast `1 + 1` concurrently with `spin 3000000`.

## Gotchas

- **Product bug (uncaught `RangeError` if lines are deleted while an `eval` is in flight)**: `editors/vscode/repl-client.js:119` calls `editor.document.lineAt(endLine)` without bounds-checking against `editor.document.lineCount`; deleting lines before an async `eval` returns throws `RangeError: Illegal value for line: 2 (lineCount=1)`.
- **Product bug (concurrent `evalRange` clobbers the busy status bar)**: `session.busy` is a boolean rather than an in-flight counter, so `evalRange`'s `finally` block resets the status bar to idle when a fast evaluation finishes even while another evaluation is still running on the server.
