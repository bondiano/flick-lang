# Interactive Editing, Completion, Paste, and History

## Sub-features

- Welcome banner, prompt, and right-prompt timing display
- Multiline auto-continuation (`.. `) and blank-line submission
- Live IDE Tab completion menu (bindings, commands, options)
- `:paste` verbatim block mode (`:end`, Ctrl-D, Ctrl-C cancel)
- Cross-session deduplicating history persistence and `.corrupt` quarantine
- Edit mode switching (`:set editmode vi` / `emacs`)
- Ctrl-C interrupt during evaluation and Ctrl-D exit on empty prompt

## How to get to it (user POV)

Launch `flick repl` in an interactive terminal, type expressions across multiple lines, press `Tab` to open the completion menu, enter `:paste` for verbatim blocks, recall previous commands with `Up` / `Ctrl-R`, switch edit mode with `:set editmode vi`, interrupt infinite loops with `Ctrl-C`, and exit with `Ctrl-D` or `:q`.

## Driving it with repl-pty.py

Preconditions: `repl-pty.py doctor` passes with PTY support enabled.

- **Welcome, Tab completion, and multiline continuation**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py pty --no-color --script-json '[{"op":"wait","pattern":"flick>"},{"op":"send","text":"let my_unique_val = 41\\r"},{"op":"wait","pattern":"vm ·"},{"op":"send","text":"my_uniq\\t"},{"op":"wait","pattern":"\\[val\\] my_unique_val"},{"op":"send","text":"\\r + 1\\r"},{"op":"wait","pattern":"42 : Int"},{"op":"send","text":"let dbl x =\\r"},{"op":"wait","pattern":"\\.\\. "},{"op":"send","text":"  x * 2\\r\\r"},{"op":"sleep","ms":300},{"op":"send","text":"dbl 21\\r"},{"op":"wait","pattern":"42 : Int"},{"op":"send","text":":q\\r"}]'` -> completion menu displays `[val] my_unique_val  Int`, both expressions print `42 : Int`, exit code `0`.
- **`:paste` block and Ctrl-C cancellation**: in a PTY session, send `:paste\r`, wait for `paste mode`, send `let p_a = 10\rlet p_b = 32\r:end\r`, evaluate `p_a + p_b` -> `42 : Int`; enter `:paste\r` again, send `let cancelled = 1\r`, deliver `{"op":"signal","name":"INT"}` -> prints `^C (paste cancelled)` and returns to `flick>`.
- **Edit mode switch and Ctrl-D exit**: send `:set editmode vi\r`, wait for `editmode = vi` and `flick[I]>`, then send `\x04` -> process exits cleanly with return code `0`.
- **Ctrl-C interrupting an infinite loop**: define `spin : Int -> Int\nlet rec spin n = spin (n + 1)` and `let keep_me = 77`, run `spin 0\r`, sleep 400ms, deliver `{"op":"signal","name":"INT"}` -> prints `interrupted`, returns to prompt, and `keep_me\r` still returns `77 : Int`.
- **Cross-session history and corrupt file quarantine**: pass `--data-dir <dir>` across three PTY sessions: session 1 runs `111 + 222` and exits; verify `<dir>/repl/history-global.jsonl` exists; session 2 recalls history with Up arrow; overwrite `history-global.jsonl` with `\xff\x00not jsonl` and start session 3 -> prints `warning: corrupt REPL history ... moved aside to ...corrupt` and creates `history-global.jsonl.corrupt`.
- **Flag completion for `:js --`, `:time --`, `:alloc --`, `:profile --`**: in PTY, send `:js --\t` (shows `[opt] --all`, `--debug`, `--release`), then test `:time --\t`, `:alloc --\t`, `:profile --\t`.

## Gotchas

- **Product bug (flag Tab completion corrupts `:time`, `:alloc`, `:profile`)**: pressing `Tab` after `:time --`, `:alloc --`, or `:profile --` appends the flag onto the existing `--` instead of replacing it, mutating the buffer into `:time ----runs`, `:alloc ----check-leaks`, and `:profile ----` with `NO RECORDS FOUND`.
- **Product bug (`:paste` loses interactive terminal status)**: inside an interactive PTY, pasting a screen command like `:tui` inside `:paste`/`:end` fails with `` `:tui` requires a local interactive terminal ``.
- **Product bug (`:paste` fails via `--eval`)**: `flick repl --eval ':paste'` fails with `unknown command ':paste' (try ':help')` instead of explaining that `:paste` requires interactive or streamed input.
- **History saves `:q` as the most recent entry**: exiting with `:q` writes `":q"` as the last entry in `history-global.jsonl`, so opening a new session and pressing `Up` + `Enter` recalls `:q` and exits immediately instead of recalling the last evaluated expression.
