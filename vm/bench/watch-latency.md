# Save-to-value latency of REPL project watches

This study measures `flick repl --watch` in a real terminal. Each sample runs from the moment a project file is saved to the moment the updated typed value of every watch is on the screen. It is the baseline for VM performance budgets (#986) and for the decisions on Tier 1 (#1535) and native regions. [Driver](watch-latency.py) · [Raw samples](watch-latency/)

## Decision

With one watch, a save shows its new value after 237 ms at the median and 269 ms at the 95th percentile. About 200 ms of that is fixed waiting:

- the watcher polls the files every 80 ms;
- it waits until two snapshots taken 120 ms apart agree;
- the line editor prints output from other threads only every 100 ms.

The reload itself takes about 16 ms: checking, lowering and preparing the VM. The watch then takes 19 ms to check, lower and run.

With twenty watches, an edit they all depend on takes 604 ms (p95 645 ms). Each watch checks its expression against the new revision and lowers its own view, about 9 ms and 8 ms per watch. Running all twenty takes 16 ms.

Execution is under 3% of save-to-value for every single save measured. Neither Tier 1, native regions nor a record field cache can noticeably shorten this workload, so the record representation stays the baseline. The time that can be won back is in the fixed waits and in checking and lowering each watch separately.

The live heap stays at four objects. The code the session holds grew by 4.6 functions with every accepted save and was never reclaimed, until #2263 fixed it (see [Retained state](#retained-state)).

## Setup

| Item | Value |
| --- | --- |
| Host | AMD Ryzen 9 9950X3D, 32 threads, Linux 6.6 under WSL2 |
| Build | `cargo build --release -p flick`, Flick 0.4.0 on `e89160eb6` with the trace of this change |
| Load average | 0.3 at the start, 0.7 at the end |
| Terminal | PTY of 200 × 50, `TERM=xterm-256color`, `--color never` |
| Samples | 20 per edit kind and 5 bursts per gap, in each of four sessions; seed 1534 |

The project has three modules:

- `App.Calc` exposes `price`, which calls the private `helper`;
- `App.Cart` imports `App.Calc` and defines `quote n = App.Calc.price n + 1`;
- `App.Shop` defines `fee` and is not imported by either.

The watches are `App.Cart.quote i` for `i` from 1 to N, with N = 1 or 20. The edits are:

- **Dependent:** changes the constant in `helper`, a private helper reached through a transitive import, so every watch runs again.
- **Unrelated:** changes `App.Shop.fee`. Selective refresh (#1530) carries every watch forward.
- **Bursts:** five saves of `App.Calc`, either 40 ms apart (inside the settle window) or 300 ms apart (each its own reload).

A **cold** session starts with an empty cache directory and compiles the standard library before its first prompt. The **warm** session for the same watch count reuses the cache the cold one filled.

Before each save the driver pauses for a random 300–700 ms. That range spans 400 ms, a whole period of both the 80 ms poll and the 100 ms printer drain, so saves fall at every phase of both. An earlier run with fixed pauses gave nearly identical totals for every sample, because each save fell at the same point of both cycles. A sample starts when the write begins, since the watcher can poll halfway through it. It ends with the terminal read that completed the last watch line with the expected value.

## Save to value

Times are in milliseconds. *Runs* is the median number of watch calculations per sample; *superseded* counts the reloads whose result a later save of the same burst replaced.

| Watches | Cache | Edit | Samples | p50 | p95 | Runs | Superseded |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | cold | dependent | 20 | 250 | 313 | 1 | 0 |
| 1 | cold | unrelated | 20 | 223 | 283 | 0 | 0 |
| 1 | cold | burst, 40 ms | 5 | 243 | 306 | 1 | 0 |
| 1 | cold | burst, 300 ms | 5 | 259 | 273 | 5 | 20 |
| 1 | warm | dependent | 20 | 237 | 269 | 1 | 0 |
| 1 | warm | unrelated | 20 | 217 | 253 | 0 | 0 |
| 1 | warm | burst, 40 ms | 5 | 261 | 339 | 1 | 0 |
| 1 | warm | burst, 300 ms | 5 | 224 | 273 | 5 | 20 |
| 20 | cold | dependent | 20 | 615 | 681 | 20 | 0 |
| 20 | cold | unrelated | 20 | 217 | 254 | 0 | 0 |
| 20 | cold | burst, 40 ms | 5 | 664 | 722 | 20 | 0 |
| 20 | cold | burst, 300 ms | 5 | 618 | 734 | 60 | 10 |
| 20 | warm | dependent | 20 | 604 | 645 | 20 | 0 |
| 20 | warm | unrelated | 20 | 222 | 267 | 0 | 0 |
| 20 | warm | burst, 40 ms | 5 | 595 | 722 | 20 | 0 |
| 20 | warm | burst, 300 ms | 5 | 619 | 672 | 60 | 10 |

A burst is timed from its last save. Setup costs:

- **Prompt:** 6.04 s and 6.14 s with a cold cache, 54 ms and 58 ms with a warm one.
- **Adding the watches:** 21 ms (cold) and 20 ms (warm) for one; 425 ms and 368 ms for twenty, about 18–21 ms each.

Cold and warm sessions differ mainly before the first prompt: once the standard library is compiled, saves cost about the same.

## Where the time goes

Medians in milliseconds for the warm sessions; the CSV files have every sample.

| Phase | 1, dependent | 1, unrelated | 20, dependent | 20, unrelated |
| --- | --- | --- | --- | --- |
| detect | 29.7 | 44.0 | 44.5 | 35.3 |
| debounce | 120.2 | 120.2 | 120.2 | 120.2 |
| check | 6.2 | 5.6 | 6.0 | 6.0 |
| lower | 8.9 | 9.2 | 8.7 | 8.7 |
| prepare | 1.1 | 0.9 | 1.1 | 0.8 |
| watch-plan | 0.0 | 0.0 | 0.0 | 0.1 |
| watch-check | 9.6 | — | 182.4 | — |
| watch-lower | 8.8 | — | 159.2 | — |
| watch-prepare | 0.1 | — | 1.8 | — |
| watch-run | 0.9 | — | 16.1 | — |
| watch-finish | 0.0 | — | 0.3 | — |
| deliver | 49.4 | 34.9 | 56.8 | 41.0 |
| unaccounted | 0.7 | 0.5 | 3.8 | 0.4 |

What each phase covers:

- **detect:** from the save to the watcher's poll noticing it. The watcher polls every 80 ms and reads and hashes every watched file each time.
- **debounce:** from detection until two snapshots 120 ms apart agree. It takes 240 ms or 360 ms when saves keep coming, or when a poll caught a half-written file.
- **check:** finding the project files, parsing and type checking the changed modules, and planning the reload.
- **lower:** lowering the whole compilation to memory IR, every module and not only the changed one.
- **prepare:** validating the new code and swapping definitions into the live VM.
- **watch-plan:** deciding which watches to carry forward (#1530).
- **watch-check, watch-lower, watch-prepare, watch-run, watch-finish:** each recalculated watch is checked against the new revision and its view lowered. It then gets a fresh sandboxed VM host and runs, and the host is shut down and leak-checked before the value is formatted.
- **deliver:** from handing the summary to the line editor's printer to its arrival on the terminal. reedline 0.53 drains that printer every 100 ms, its default `poll_interval`.
- **unaccounted:** the total minus every phase: the hand-off to the session worker thread, the commit, and refresh bookkeeping.

The sum of detect, debounce and deliver has a floor of 120 ms and a ceiling near 300 ms whatever the project does. Since [#2265](https://github.com/bondiano/flick-lang/issues/2265), the watcher polls every 40 ms with a word-wise content hash, so a poll of a std-sized tree (195 files, 1.1 MB) costs about the same CPU as before: 1.0 ms every 40 ms, against 1.7 ms every 80 ms. reedline drains the printer every 20 ms. The 120 ms settle window is unchanged. In a rerun with one watch (warm cache), the dependent edit went from 237 ms to 185 ms p50 and the unrelated edit from 218 ms to 161 ms; *deliver* fell from about 50 ms to 9 ms. Per-watch checking and lowering grow linearly with the number of watches, because each watch compiles its own view module.

Since [#2264](https://github.com/bondiano/flick-lang/issues/2264), a refresh checks and lowers all its recalculated watches together, in one view module with one binding each. Each watch still runs in its own host. In a rerun of this bench with twenty watches (warm cache, dependent edit), p50 went from 633 ms to 245 ms. *watch-check* fell from 199 ms to 9 ms and *watch-lower* from 180 ms to 8 ms. A 300 ms burst now makes five reloads, as with one watch, because each refresh ends before the next save arrives.

## Counts

- **Checks:** one project check per save, plus one per recalculated watch: 2 per dependent save with one watch, 21 with twenty, and 1 per unrelated save.
- **Watch calculations:** 1 or 20 per dependent save and none per unrelated save. A 300 ms burst ran 5 calculations with one watch and 60 with twenty.
- **Tier:** all 1,700 calculations made during reloads ran on Reference.

## Retained state

The trace samples the live session after each refresh finishes, when it is idle:

| | Start | After 60–70 accepted saves |
| --- | --- | --- |
| Live heap objects | 4 | 4 |
| Live heap bytes | 256 | 256 |
| Functions held | 15 | 331 (one watch, 70 saves), 291 (twenty, 60 saves) |
| Retired functions waiting to be reclaimed | 0 | 0 |
| Process RSS, warm session (one / twenty watches) | 127.9 MiB / 129.4 MiB | 130.4 MiB / 132.3 MiB |

Cold sessions stay near 601–610 MiB of RSS, because they compiled the standard library in the same process.

The code grows by 4.6 functions per accepted save, roughly one copy of the project's code each time. A hot swap lowers the whole compilation, and `stage_swap` loads every function of it under new code IDs. Only the replaced initializers of the swapped bindings are retired, and those are reclaimed once nothing reaches them. The fresh copies of everything else are never referenced and never removed. The growth is proportional to project size times the number of saves.

[#2263](https://github.com/bondiano/flick-lang/issues/2263) fixed this: `stage_swap` now keeps only the incoming code that an installed initializer reaches. In a debug-build rerun of this bench, the session held 11 functions after every one of 20 accepted saves, with one watch and with twenty.

Each watch calculation uses its own VM host, which is shut down afterwards. A leak fails the watch, so no watch heap outlives its calculation.

## Superseded work

| Gap | Watches | Reloads per burst | Superseded reloads | Superseded runs | Superseded work, median |
| --- | --- | --- | --- | --- | --- |
| 40 ms | 1 | 1 | 0 | 0 | 0 ms |
| 40 ms | 20 | 1 | 0 | 0 | 0 ms |
| 300 ms | 1 | 5 | 4 | 4 | 628 ms (cold), 616 ms (warm) |
| 300 ms | 20 | 3 | 2 | 40 | 1,057 ms (cold), 1,005 ms (warm) |

Saves inside the settle window coalesce into one reload. A save that lands while a reload is running waits for it, because the watcher does not cancel a running reload. Its result is printed and then replaced. With twenty watches, two thirds of the calculations in a 300 ms burst produced values nobody needed.

## Tiers

| Evaluation | Tier | Evidence | Fallback |
| --- | --- | --- | --- |
| Watch calculation | Reference | the trace records the tier each run used | none: `flick repl` accepts only `--vm-tier reference` and rejects the Engine with `FLICK-P012` |
| Ordinary phrase | Reference | the same session tier | none |
| `:time` | Engine | prints Engine counters: `dispatches: 14 \| frames: 2 \| native regions: 0` | Reference when `:handle` wrappers are installed or the Engine refuses the program; the counters then disappear, but the reason is not shown |
| `:alloc` | Reference with a counting heap | prints allocation, reuse and RC counts | none |
| `:profile` | Engine | samples every 64 instructions | as `:time` |

## Comparison with a fresh run

At the end of each session, a fresh `flick repl --eval 'App.Cart.quote i' …` on the final files gave the same value and type as each watch showed. The shown revision equalled one plus the number of accepted reloads in the trace:

- **One watch:** revision 71, from 70 reloads (20 dependent, 20 unrelated, 5 for the 40 ms bursts and 25 for the 300 ms bursts).
- **Twenty watches:** revision 61, because each 300 ms burst made three reloads.

## Counters that are not available

- **Why `:time` or `:profile` fell back to Reference:** the output does not say. This covers only those two commands.
- **Allocations of a watch calculation:** watch hosts use the uncounted heap. Only `:alloc` counts, and it measures the live session.
- **Heap of a watch host after quiescence:** the host is gone by then. Its shutdown fails the watch if anything leaked, so the count is zero by construction, not by measurement.
- **The watcher's snapshot cost:** reading and hashing every `.fl` file and `flick.toml` under the project root on each poll is inside *detect*. It is not timed separately and grows with project size.
- **Compiler memory kept for the session** (checked compilations, interfaces): visible only in RSS.

## Record representation and native code

The REPL runs on the default heap: per-instance named records, with guarded static slots for closed layouts ([record-shapes.md](record-shapes.md)). Execution was 0.4% of save-to-value with one watch and 2.7% with twenty. No field-cache or JIT variant was measured, because the most any of them could save on this workload is that share. Such a variant should be measured against this baseline on a workload where *watch-run* dominates.

## Reproducing

```sh
just repl-watch-bench            # 20 samples per edit kind
python3 vm/bench/watch-latency.py target/release/flick --samples 20 --bursts 5 --seed 1534 --out DIR
```

`watch-latency/w{1,20}-{cold,warm}.csv` hold one row per sample:

- **Times in ms:** the total, then each phase (summed over the reloads of a burst).
- **Counts:** checks, calculations and carried watches.
- **Superseded work:** reloads, calculations and time.
- **Tier:** the tier of each calculation.
- **Retained state:** the counters after quiescence and the RSS.

`sessions.json` holds the host, setup times, the `:time`/`:alloc`/`:profile` lines and the fresh-run comparison.

The trace comes from setting `FLICK_REPL_WATCH_TRACE` to a file. `flick repl` then appends one JSON object per step: `{"t": <µs since the Unix epoch>, "ev": …}`. The events are:

- `detected`, `reloaded` (with its outcome) and `printed`, from the watcher;
- `phase` with `name` and `us`;
- `watch` with the carry-or-rerun decision;
- `quiescent` with the heap and code counters.
