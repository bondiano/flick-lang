# Browser Web REPL Command Scanner, Share Codec & Value Serialization (`docs/src/repl/`)

## Sub-features

- Authoritative Web REPL command catalog (`WEB_REPL_COMMANDS`, 39 commands), prefix scanner (`scanReplCommandPrefix`), and completion filter (`filterWebReplCompletions`)
- Gzip + base64url `#session=...` URL share codec (`buildReplShareHash`, `decodeReplShareHash`) with 64 KiB bound and malformed-input handling
- `WireValue` plain-data classification (`isPlainData`) and Flick literal synthesis (`wireValueToFlickLiteral`) for `let!` transfer across `:backend js` / `:backend vm` switches and reload fallback

## How to get to it (user POV)

In the browser Web REPL (`docs/src/repl/`), type colon commands with live syntax highlighting and completions, share sessions via `#session=...` links, and switch between `vm` and `js` backends preserving plain-data `let!` bindings.

## Driving it with repl-editors.py

Preconditions: `repl-editors.py doctor` passes (`node` v24+ executes `.ts` directly). Full browser WASM E2E (`docs/test/repl-engine.test.ts`, Playwright `docs/e2e/`) requires prebuilt `docs/src/playground/wasm/{flick_wasm,flick_vm_wasm}.wasm` (`wasm-pack` + Binaryen `wasm-opt`) and is skipped when those build artifacts are unavailable.

- **Web REPL command & host unit suite**: run `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py web-unit --evidence /opt/cursor/artifacts/repl-verification/editors-web-unit.json` -> all 4 tests in `docs/test/repl-commands.test.ts` pass.
- **Direct codec & serialization probe**: run `node --input-type=module` importing `commands.ts`, `share.ts`, and `value.ts` to verify `#session=` gzip round-trip, malformed base64/gzip rejection (`status: "invalid"`), `NaN`/`Infinity` rejection (`isPlainData: false`), and record literal rendering.

## Gotchas

- **Product bug [HIGH] (`wireValueToFlickLiteral` serializes multi-field records with commas instead of semicolons, producing invalid Flick syntax)**: `docs/src/repl/value.ts:102` returns `` `{ ${parts.join(", ")} }` `` (e.g. `{ a = 1, b = 2 }`), which is a Flick parse error (`error[FLICK-S007]: unexpected ','`; Flick record literals require semicolons `{ a = 1; b = 2 }`). The exact same bug exists in the CLI REPL at `flick/src/repl/compare/literal.rs:86`, breaking every multi-field record `let!` binding on `:backend js`/`go`, `:compare`, `:restart`, and `:reload!`.
- **WASM build precondition**: if `docs/src/playground/wasm/` is absent and `wasm-pack`/`wasm-opt` are not installed, report browser WASM worker and Playwright E2E checks as `SKIP (unmet precondition)` rather than claiming them verified.
