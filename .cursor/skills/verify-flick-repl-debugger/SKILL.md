---
name: verify-flick-repl-debugger
description: Verify the Flick REPL TUI inspector (`:tui`), interactive bytecode browser (`:bc`), stepped VM TUI debugger (`:debug <expr>` / `:tui <expr>`), and CLI breakpoint/stepping debugger (`:break`, `:step`, `:next`, `:finish`, `:stack`, `:frame`, `:locals`, `:abort`).
---

# Verify Flick REPL TUI Inspector, Bytecode Browser & Debugger

This skill verifies every full-screen TUI view and VM debugging workflow in `flick repl`, using a real Linux PTY coupled with a built-in VT100 primary/alternate screen emulator so every frame, pane, resize, and terminal restoration is captured and asserted directly.

## Launch

Build the `e2e` binary from the repository root:

```bash
FLICK_STD_PATH="$PWD/packages/std" cargo build -p flick --profile e2e --bin flick
```

Environment variables:
- `FLICK_STD_PATH="$PWD/packages/std"` — defaulted automatically by the helper script.
- `FLICK_BIN="$PWD/target/e2e/flick"` — optional binary override.
- `FLICK_DATA_DIR` / `XDG_CONFIG_HOME` — isolated automatically per run in a fresh temporary directory.
- `TERM=xterm-256color` — required so `flick repl` enables full-screen `ratatui` alternate-screen rendering (do not set `TERM=dumb`).

Startup timeout: allow up to 15 seconds for the first `flick>` prompt and up to 8 seconds for full-screen views to draw their first frame.

## Doctor

Run the TUI doctor check. It spawns `flick repl` in a real PTY, opens `:tui`, confirms alternate-screen entry (`in_alt: true`) and `Inspector` header rendering, presses `q`, confirms clean restoration to the primary screen (`in_alt: false`) and `flick>` prompt, and exits cleanly:

```bash
.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py doctor \
  --evidence /opt/cursor/artifacts/repl-verification/02-tui-doctor.json
```

Exit code `0` with `"ok": true` confirms full PTY + alternate-screen TUI readiness.

## Drive

Drive interactive TUI views via `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py run`:

```bash
.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py run \
  --cols 100 --rows 28 --no-color \
  --script-json '[
    {"op":"wait_screen","pattern":"flick>","timeout":15,"fatal":true},
    {"op":"line","text":"let inc x = x + 1"},
    {"op":"wait_screen","pattern":"vm ·","timeout":10},
    {"op":"line","text":":debug inc 41"},
    {"op":"sleep","ms":400},
    {"op":"screen","label":"dbg_paused"},
    {"op":"key","key":"s"},
    {"op":"key","key":"c"},
    {"op":"sleep","ms":300},
    {"op":"screen","label":"dbg_finished"},
    {"op":"key","key":"q"}
  ]' \
  --evidence /opt/cursor/artifacts/repl-verification/tui-run.json
```

Supported script ops:
- `wait_screen` (`pattern`, `timeout`, `fatal`) — wait until rendered 2D VT100 grid matches regex.
- `line` (`text`) — type a line followed by `\r`.
- `type` (`text`) — send raw characters without `\r`.
- `key` (`key`) — named key (`enter`, `tab`, `shift-tab`, `esc`, `backspace`, `space`, `up`, `down`, `left`, `right`, `home`, `end`, `pgup`, `pgdn`, `ctrl-c`, `ctrl-d`, or single letter like `a`, `r`, `t`, `m`, `p`, `s`, `c`, `e`, `q`, `/`).
- `mouse_click` (`col`, `row`, `button`) — send 1-indexed SGR mouse click press + release.
- `resize` (`cols`, `rows`) — resize PTY (`TIOCSWINSZ`) and deliver `SIGWINCH`.
- `sleep` (`ms`) — pump output for `ms` milliseconds.
- `screen` (`label`, `settle_ms`) — snapshot the 2D screen grid, `in_alt` flag, dimensions, and cursor position.

For non-interactive CLI breakpoint scripts (`:break`, `:step`, `:next`, `:finish`, `:stack`, `:frame`, `:locals`, `:abort`), you may also drive via `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going ...`.

## Evidence

Save proof artifacts as `.json` (structured frames + metadata) or `.txt` (human-readable rendered frames) under `/opt/cursor/artifacts/repl-verification/`. Every frame records:
- `in_alt` (`true` while inside `:tui`/`:bc`/`:debug`, `false` after quitting back to `flick>`);
- `cols`, `rows`, `cursor`, and the full rendered 2D `screen` text;
- `ended_in_alt` and `returncode` for the entire session (both must be `false` and `0` on clean exit).

## Cleanup

The helper closes the PTY, exits any open alternate screen, kills child process groups on exit/timeout, and removes per-run temp directories. To sweep any leftover scratch directories:

```bash
.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py cleanup
```

Confirm no stray `flick repl` processes remain (`ps -ef | grep '[f]lick repl'`) and verify saved artifacts under `/opt/cursor/artifacts/` persist.

## Helpers

- `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py` — executable Python 3 stdlib-only PTY + VT100 primary/alternate screen emulator (`doctor`, `run`, `cleanup`). Bounded frame draining handles 60fps `tachyonfx` animations without hanging.

## Feature Map

See `.cursor/skills/verify-flick-repl-debugger/features/README.md` for all TUI and debugger feature journeys.
