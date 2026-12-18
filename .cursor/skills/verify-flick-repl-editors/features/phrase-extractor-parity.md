# 3-Way Phrase Extractor Parity (Rust `phraseAt` vs VS Code vs Emacs)

## Sub-features

- Top-level declaration extraction (`let`, `let!`, `effect`, `service`, `type alias`, doc comments `///`, `@attributes`, preceding signatures)
- Multiline lexical scoping: `"""..."""` strings, `r#"..."#` raw strings, `/* /* nested */ */` block comments, `"\{...}"` interpolation with nested quotes, pipe chains, and `match` arms
- Exact 0-based UTF-16 LSP start/end ranges across multi-byte UTF-8 and surrogate-pair emoji (`🚀 привет`) and CRLF line endings

## How to get to it (user POV)

Place the cursor on any line of a Flick file in VS Code, Emacs, or a `--connect --file --line` task and evaluate the enclosing top-level phrase; all three clients must extract the exact same phrase text and 0-based UTF-16 LSP range.

## Driving it with repl-editors.py

Preconditions: `repl-editors.py doctor` passes.

- **Automated 3-way parity matrix**: run `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py phrase-parity --evidence /opt/cursor/artifacts/repl-verification/editors-phrase-parity.json` -> sends all tricky Flick snippets to live Rust `phraseAt` RPC (`flick repl --listen stdio`), VS Code `editors/vscode/repl-phrase.js`, and Emacs `editors/emacs/flick-repl-phrase.el` and asserts `discrepancies: {}` (exact equality on `found`, `text`, and `range`).

## Gotchas

- **Missing `effect` in `RESERVED_NON_SIGNATURE_HEADS` (`editors/vscode/repl-phrase.js:34`)**: `service`, `type`, and `let` are listed in `RESERVED_NON_SIGNATURE_HEADS` while `effect` is omitted; standard `effect Ask =` declarations currently stay aligned because they have no top-level `:` on the header line, so keep `effect` cases in the parity matrix whenever syntax evolves.
