# Measurement and Profiling (`:time`, `:alloc`, `:profile`)

## Sub-features

- Wall-time and VM counter benchmarking via `:time [--runs N] <expr>`
- Reference VM heap allocation, FBIP reuse, RC, and leak checking via `:alloc [--check-leaks] <expr>`
- VM frame sampling and folded stack export via `:profile [--interval N] [--folded FILE] <expr>`
- Backend availability diagnostics (`js`/`go` support `:time`, refuse `:alloc` and `:profile`)

## How to get to it (user POV)

Measure execution speed, VM dispatch counts, heap allocations, FBIP reuse, leak counts, and sampled call stacks directly from the REPL prompt with `:time`, `:alloc`, and `:profile`.

## Driving it with repl-pty.py

Preconditions: `repl-pty.py doctor` passes.

- **`:time`, `:alloc --check-leaks`, and `:profile --folded` on VM**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color $'sum_to : Int -> Int -> Int\nlet rec sum_to n acc = if n <= 0 then acc else sum_to (n - 1) (acc + n)' ":time --runs 3 sum_to 100 0" ":alloc --check-leaks sum_to 100 0" ":profile --interval 5 --folded /tmp/verify-flick-profile.folded sum_to 5000 0"` -> exit code `0`; stdout reports `runs: 3 | median: ... | IQR: ... | dispatches: ...`, `allocations: ... | frees: ... | leaks: 0 (ok)`, and `wrote folded stacks to /tmp/verify-flick-profile.folded`; verify `/tmp/verify-flick-profile.folded` contains `Repl.P1.sum_to` sample counts, then delete the temp file.
- **Invalid numeric flags**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going ":time --runs 0 1 + 2" ":time --runs -1 1 + 2" ":profile --interval 0 1 + 2"` -> stderr reports `` `--runs` must be at least 1 ``, `` `--runs` expects a positive integer, got `-1` ``, and `` `--interval` must be at least 1 ``.
- **JS backend availability**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --target js --keep-going ":time --runs 3 1 + 2" ":alloc [1, 2, 3]" ":profile 1 + 2"` -> `:time` prints `3 : Int` and wall timing (`backend: js`); `:alloc` and `:profile` report `not available on js`.
- **Expressions with leading `--` comments and `--folded` paths**: test `:time -- comment\n1 + 2`, `:profile --folded /tmp/nonexistent_dir_xyz/out.folded 1 + 2`, and `:profile --folded "/tmp/dir with space/out.folded" 1 + 2`.

## Gotchas

- **Product bug (leading `--` comments rejected as unknown options)**: `:time`, `:alloc`, and `:profile` do not recognize `--` as an end-of-options separator or Flick comment prefix, so valid expressions starting with `-- comment\n1 + 2` fail with `unknown ':time' option '--'`.
- **Product bug (`--folded` does not support quoted paths with spaces or missing parent directories)**: `:profile --folded "/tmp/dir with space/out.folded" 1 + 2` splits on whitespace, treats `"/tmp/dir` as the path, and attempts to parse the remainder as Flick code; `:profile --folded /missing/parent/out.folded 1 + 2` fails with `No such file or directory` instead of creating parent directories (unlike `:save` and `:stash`).
- **Product bug (Tab completion corrupts flags)**: see `interactive-editing.md` — `:time --<Tab>`, `:alloc --<Tab>`, and `:profile --<Tab>` produce `----runs` / `----check-leaks` / `----`.
- **Cold run skews `:time --runs N` on `js`**: `:time --runs 3 1 + 2` on `--target js` includes first-run compile/startup overhead in the sample set without a warmup iteration, yielding wide IQR (~1.2s for `1 + 2`).
- **Line number `:0` in `:profile` output**: the top-level expression wrapper appears as `Repl.P2.it (<repl:2>:0)` with line `0` instead of `1`.
