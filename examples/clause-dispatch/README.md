# Dispatch over 24 curried arguments

A device reports 23 channel flags and a protocol revision. `dispatch` has 99
registered routes. Each route requires exactly one active channel and matches
one revision. The 100th clause returns zero for any other input.

`lookup` converts a route ID to its flags and revision. It supplies the flags
in groups of eight, eight and seven, then supplies the revision to finish the
call. The program prints the results for the first, middle and last registered
routes and for the first unregistered route. The final line counts how many of
the 99 registered routes returned their own ID.

Run these commands from this directory. Each target should print the five lines
in `expected.stdout`.

```sh
flick run --target vm
flick run --target js
flick run --target go
```

## Measure build time

Install the workspace dependencies, then run the benchmark from the repository root.

```sh
pnpm -C runtime build
cargo build --release --locked -p flick
node tools/perf/clause-dispatch.mjs target/release/flick 5 > clause-builds.jsonl
```

The benchmark derives an explicit `fun … -> match …` from the same 100 rows.
Each round builds both versions on VM, JavaScript (RT) and Go in alternating
order. A cold build starts with empty Flick caches and a copy of the same
prewarmed Go and Wasmtime caches. The repeat builds the unchanged project
and checks for a whole-build cache hit. The wall time includes writing the
artifacts. After timing, the runner executes each artifact and checks all
five output lines. It runs the VM image on both tiers.

[Build times by target across five paired rounds on Apple M4 Max](https://github.com/bondiano/flick-lang/issues/1650#issuecomment-7374849663)
