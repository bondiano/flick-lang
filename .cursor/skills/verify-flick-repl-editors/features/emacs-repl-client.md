# Emacs REPL Client (`editors/emacs/flick-repl*.el`)

## Sub-features

- Content-Length unibyte JSON-RPC framing (`flick-repl--encode-frame`, `flick-repl--parse-frames`)
- Automatic transport discovery: Unix socket -> TCP discovery + bearer auth -> `flick repl --listen stdio`
- `flick-repl-mode` keymap (`C-c C-z`, `C-c C-e`, `C-c C-n`, `C-c C-r`, `C-c C-b`, `C-c C-c`, `C-c C-k`)
- `*Flick: <project>*` comint buffer, inline result overlays, diagnostic overlays, and dynamic mode-line lighter

## How to get to it (user POV)

Enable `flick-repl-mode` in a `.fl` buffer in Emacs, send phrases (`C-c C-e`), regions (`C-c C-r`), or buffers (`C-c C-b`) to the per-project REPL, view inline result/error overlays, or switch to the `*Flick: <project>*` comint buffer (`C-c C-z`) for interactive evaluation.

## Driving it with repl-editors.py

Preconditions: `repl-editors.py doctor` passes.

- **Full ERT suite (including live `FLICK_BIN` integration)**: run `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py emacs --evidence /opt/cursor/artifacts/repl-verification/editors-emacs.json` -> 5/5 ERT tests pass (`framing`, `integration-with-flick-bin`, `keymap`, `mode-line-and-overlays`, `phrase-at-point`).
- **Comint colon-command and same-basename multi-project probes**: start two sessions in `/tmp/.../a/app` and `/tmp/.../b/app` via `emacs --batch -L editors/emacs -l flick-repl`, send `:t x`, `:ls`, `:backend` through `flick-repl--comint-sender`, and inspect buffer identity and transcript.

## Gotchas

- **Product bug (comint buffer rejects `:t`, `:ls`, `:info`, `:doc`, `:help`, bare `:backend`, and never re-emits `flick> ` prompt)**: `editors/emacs/flick-repl-transport.el:201-218` only recognizes `:restart`, `:interrupt`, and `:backend <name>`, sending every other colon command to `eval` as Flick syntax (`1:1: expected an expression, found ':'`); after the initial `describe` prompt, `flick> ` is never printed again after evaluations.
- **Product bug (two projects with the same directory basename collide on one `*Flick: <name>*` buffer)**: `flick-repl--ensure-session` names the comint buffer from `(file-name-nondirectory root)` alone, so opening REPLs for `/a/app` and `/b/app` reuses the same `*Flick: app*` buffer and overwrites `flick-repl--buffer-session`.
