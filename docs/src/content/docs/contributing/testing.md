---
title: "Testing"
---

Install the dependency checker used locally and in CI:

```sh
cargo install cargo-machete --version 0.9.2 --locked
```

| Command | What runs |
| - | - |
| `just lint` | fmt, clippy (`-D warnings`, also for `wasm32`), `cargo machete` (unused Rust dependencies) |
| `just check` | `just lint`, `cargo test --workspace` |
| `just e2e` | `pnpm install --frozen-lockfile`, runtime tests, `tests/run/**` on Node, `flick test` on sample projects, `just language` |
| `just language` | the language tests of `tests/language` on Node and as a Go executable, which must pass with the same report |
| `just bench` | release builds of `tools/bench/*.fl` on rt, Effect and Go, against hand-written JS in `tools/bench/native-js/<name>.mjs` and hand-written Go in `tools/bench/native/<name>/main.go`; fails when stdout differs or a `rt / native` or `Go / native` CPU-time ratio exceeds its budget in `tools/bench/budgets.json` |
| `just bundle-size` | release builds of `tools/bundle-size/pure.fl`, `tests/run/ui/counter.fl`, `tests/run/ui/atoms.fl` and the playground, bundled for the browser with rolldown; fails when a gzip size exceeds its budget in `tools/bundle-size/programs.mjs` |
| `just wasm` | `wasm-opt -Oz` builds of `flick_wasm.wasm` (playground compiler and `ReplSession`) and `flick_vm_wasm.wasm` (browser VM), printing and enforcing raw and gzipped byte budgets in `justfile`; the compiler then saves the checked interfaces of its built-in modules to `builtin-interfaces.json` for the browser workers |

Snapshot tests use [`insta`](https://insta.rs); review changes with
`cargo insta review` or accept them with `INSTA_UPDATE=always cargo test`.

## Checker fixtures — `tests/check/`

- `tests/check/pass/**/*.fl` must check without any diagnostics and must not
  contain annotations. Each file is checked on its own, so it declares the
  types and services it uses.
- `tests/check/fail/**/*.fl` declare every expected diagnostic in annotation
  comments. Missing and unexpected diagnostics are reported per file.

Annotation forms:

```flick ignore the markers are the subject: their codes and positions are illustrative, not what the snippet reports
let x : Float = "hi"
//               ^^^^ FLICK-T012 expected `Float`
//~ FLICK-E003 @4:1-6:9 effect row is not closed
//~ FLICK-P001 cannot read
```

- **Carets** `// ^^^ CODE text` mark columns of the nearest preceding line that
  is not an annotation. Several caret lines may follow one source line.
- **Explicit** `//~ CODE @L:C-L:C text` gives a 1-based range with the end
  column exclusive; use it for multi-line spans and for spans starting in
  columns 1–2, which the `//` of a caret line covers.
- **No span** `//~ CODE text` matches a diagnostic without a source location.

Each directory of `tests/check/projects/` is a whole project, checked like
`flick check` without paths: `flick.toml`, the source and test roots, and a
`package.json` with a fake `node_modules/` when a case needs packages. Any of
its files may carry annotations, `flick.toml` with `#` instead of `//`;
diagnostics without a span are annotated in `flick.toml`. A project without
annotations must check cleanly.

Columns count characters, not bytes. `text` is optional and must be a
substring of the diagnostic message, with each help line appended as
`: help`. Warnings about unused code (`FLICK-R012`–`R014`) count only in
files that mention their code: fixtures of other rules bind names they never
use. Codes must be registered in
`flick-diagnostics/src/diagnostics/codes.rs`.

## E2E programs — `tests/run/`

Each `<name>.fl` is built with `flick build <name>.fl --out-dir …` and its
runner is run with `node --enable-source-maps`. Expected results sit next
to it:

| File | Default when absent |
| - | - |
| `<name>.stdout` | required |
| `<name>.stderr` | empty |
| `<name>.stderr.contains` | instead of `<name>.stderr`: lines stderr must contain |
| `<name>.exit` | `0` |
| `<name>.combined` | not checked; when present, a case that passes runs again with stdout and stderr on one pipe, which must carry exactly these bytes |

Every case runs three times: compiled to JS, compiled with `--typescript`, whose
`flick-main.ts` Node runs directly, and compiled to JS in the release
profile, which must behave as the debug build. Within each pass the cases
run in parallel, `FLICK_E2E_JOBS` at a time (default: the number of CPUs;
`FLICK_E2E_JOBS=1` runs them one by one). Afterwards `tsc --noEmit` (strict) checks all of
the TypeScript output. Output goes to `target/tmp/e2e/` and imports `@flick-lang/effect-ts` from the
workspace. A foreign module next to a case (`./tags.mjs`) is imported from
there. `just e2e` also builds every `tests/check/pass/**` fixture and runs
`node --check` on the output, and `e2e_numbers.rs` compares random `Float`
arithmetic, compiled from Flick, with the same expressions in JS.

## `flick test` — `flick/tests/cli/test_command.rs`

Builds sample projects in `target/tmp/test_command/` and runs `flick test` on
them: each kind of outcome (assertion, typed failure, defect, failed cleanup)
is reported apart, a seed draws the same values again, `--filter` and
`--jobs` apply, and under `--watch` the next run starts only after the
previous one released its resources.

The standard library declares every signature the specification gives for
it word for word: `flick-core/tests/stdlib_signatures.rs` reads them from the
Russian spec's (`ru/spec`) `text` blocks.

## Book project snapshots

The book follows Birdwatch, a bird-observation log. Chapter `01-hello` prints
a greeting. Chapter `02-values-and-functions` adds a function that totals
observations and keeps the first chapter's greeting and test.

The fixtures live in `tests/book/chapters/`. Name each directory
`NN-topic` and put files to add or replace under its `overlay/`. The
harness starts with an empty temporary project outside the checkout and
applies overlays in directory order. Files omitted from an overlay carry
forward. Chapter 1 declares its Flick dependency at a versioned relative
path and includes the package sources at that path. Its manifest also pins
the exact JS runtime version. The harness stages that runtime from the
checkout build and uses the checkout's standard library and backend
components. Each Flick command runs offline.

For each chapter, write down the expected stdout, exit code and full test
names in `expected.stdout`, `expected.exit` and `expected.tests`. Put the
intentional error in `diagnostic.fl` and its full error code in
`diagnostic.code`. After a clean whole-project check, the harness checks the
project with the diagnostic example temporarily added. It then runs
`flick test` and `flick run` on both Node (`js/node`) and Go (`go/native`).
Every named test must pass and stdout must match exactly.

The browser is outside the first two chapters' target matrix. The browser
compiler accepts a single module and its built-in dependencies. Use the
existing Playwright worker tests under `docs/e2e/` for a chapter with a
browser entry. The [T2a environment inventory](https://github.com/bondiano/flick-lang/blob/main/docs/backends/targets.md)
describes the host capabilities.

To run just the chapter checks from the repository root with Node and Go
on your PATH, use the commands below. The docs test suite and the Pages
workflow also run these checks.

```sh
just e2e-compiler
pnpm -C runtime build
FLICK_BIN="$PWD/target/e2e/flick" node --test docs/test/book-chapters.test.ts
```

## Language tests — `tests/language/`

A Flick project whose test modules, one per area of the language
(`Language.Ints`, `Language.Strings`, `Language.Effects`, …), pin its
semantics with literal expected values: `Int` wrapping, how `show` writes
numbers, UTF-16 strings, equality, records, patterns, recursion, hash
order, JSON and schema errors, effects and the cases a seed draws for
property tests. `just language` runs them with `flick test --target js` and
`--target go` and one `--seed`; both runs must pass, and their reports must be
the same byte for byte. A test belongs here when both targets must agree
on it; a difference between them is fixed in a runtime, not in the test.

`flick/tests/unicode_path.rs` builds, runs and tests a project in
`target/tmp/проект ⭐` on both targets, as Gleam's `test/unicode_path ⭐`,
and checks that the source map and Go's `//line` directives still lead to
its `.fl` files.

## Runtime tests — `runtime/test/` and `packages/effect-ts/test/`

Both packages use TypeScript 7 and build declarations. `just e2e` type-checks
their sources and tests with `tsc` (strict, with `noUncheckedIndexedAccess` and
`exactOptionalPropertyTypes`), lints them with `oxlint --type-aware`, and runs
their tests. The runtime tests cover Flick's own RT kernel and its pure helpers;
the adapter tests cover Effect integration, including recovery, cleanup,
concurrency, the Effect `4.1.2` pin and its capability matrix, and codecs.

`node --test` runs each package's `.test.ts` files after its `dist/` build.
Entry runner tests start `packages/effect-ts/fixtures/entry.ts` in a child
process and send it signals.

## Syntax corpus and fuzzing — `flick-core/tests/{corpus,fuzz}.rs`

- Every ```` ```flick ```` block of `docs/` must parse without diagnostics,
  and each block of the site's pages must check on its own
  (`docs_examples_check`), its imports taken on trust: hidden lines, `#`
  alone or starting with `# `, declare what it uses and are left off the
  page. A `flick fail CODE` block must report that code and no other error;
  a plain block must check without an error, and a `flick ignore reason`
  block, outside the reference, is only parsed and says why in at least 20
  characters. In the reference the reason is not in the fence: the generated
  page of a code names the code its example fails with (`flick fail T010`),
  and `docs/error-examples.txt` lists every `flick ignore` example with its
  fingerprint and a reviewed reason, so the corpus test fails when an example
  becomes checked, changes text, or a new one is ignored without a line
  there.
  The blocks of the Russian specification (`ru/spec`), the original text, are
  pinned by fingerprint in `tests/syntax/spec_examples.txt`: a new or edited
  example fails the test until its parse is reviewed and the printed line is
  added there, and a pin whose example is gone fails it too.
- Every `.fl` file under `tests/` and every doc block must round-trip through
  the lossless tree byte for byte; those without diagnostics must format
  idempotently, and the formatter re-checks that the AST is unchanged.
  `fmt`'s own corpus test formats every `.fl` file of the repository and
  fails when one is not a fixed point or a declaration is left as written,
  and `fl_sources_are_formatted` keeps the sources formatted, all but the
  fixtures of checker failures (`tests/check/fail`, `tests/check/projects`)
  and of the editor grammar, whose annotations point at lines and columns.
- `tests/syntax/*.fl` exercise the grammar only: they must parse without
  diagnostics, but their names need not resolve.
- `fuzz.rs` mutates the corpus and asserts that the parser does not panic or
  hang, stays lossless and keeps spans in bounds, and that the checker does
  not panic on inputs that parse. `FLICK_FUZZ_ITERATIONS`
  sets the number of inputs: 20 000 in `just check`, 1 000 000 in the nightly
  CI job (`just fuzz`). Each input is written to `target/tmp/fuzz-input.fl`
  before it is parsed, so after an abort that names no input, such as a stack
  overflow, the file holds it; the nightly job uploads it with its log.
- `DUMP=out.txt [DUMP_FILE=x.fl] cargo test -p flick-core --test corpus dump -- --ignored`
  writes the trees of the spec examples (or of one file) for inspection.

## Checking time — `flick-core/tests/scaling.rs`

Checks a record of 200 fields read field by field and a function of 2000
lines, each also at a quarter of the size: the full size must stay within a
time budget, and the ratio between the sizes must stay linear.

## Performance and runtime cost

`just perf` checks compiler and LSP latency, build time, server throughput,
executable size, RSS and cold start against `tools/perf/budgets.json`. Cold start is the median
of five fresh server processes, from spawn to the first successful HTTP response,
with 10 ms readiness polling and no warm-up. Throughput uses separate warmed
processes. A missing measurement fails the run, even when a later stage fails.
The load suite starts the same JSON HTTP server on both targets; the JS rows
`load.json.js.rps`, `load.json.js.rss.peak` and `load.json.js.cold_start` hold
the rt server to their own budgets alongside `load.json.go.*`.

For matched CLI builds and editor edits, the incremental compilation benchmark compares every sample with a fresh compiler and records runtime output, diagnostics, work counts and timing. [Reproduce the workloads](https://github.com/bondiano/flick-lang/blob/main/tools/perf/incremental/README.md)

`just bench-quantified` (`tools/perf/quantified/`) measures quantified superclass compilation, solver step/cache scaling (depths 1–32, repeated uses, cross-module vs single-module imports, and pass/`FLICK-C001`/`FLICK-C003` cases), portable IR and codegen structural proxies, output bytes, and alternated runtime cost across VM, JS, Go, and Wasm (`wasm/node`) by comparing explicit (`A`), quantified (`B`), concrete (`C`), and existential dynamic (`D`) transformer stacks on an independently verified subtotal (`2500 + 200 = 2700`) and hot-loop workload. Expensive deep sweeps stay opt-in; fast unit and smoke checks run via `node --test tools/perf/quantified.test.mjs`, and baseline samples track follow-up optimizations (#1977, #1978, #1979). [Suite protocol](https://github.com/bondiano/flick-lang/blob/main/tools/perf/quantified/README.md) · [Baseline results](https://github.com/bondiano/flick-lang/blob/main/tools/perf/quantified/results/README.md)

The build metrics copy `examples/mtl` to `target/perf/build-mtl` and build it
for JS once to fill the caches. `build.mtl.miss` is the median wall time of five
fresh `flick build --target js` processes, each after a comment line is appended
to `src/App/Capabilities.fl`; `build.mtl.emit` is the median `Emitting backend
output` stage of the same runs, read from the `timings` event; `build.mtl.hit`
is the median of five fresh processes that change nothing and hit the build
cache. `node tools/perf/build-scaling.mjs target/release/flick` builds a wide
import graph of 10, 100 and 1000 leaf modules (the graph the language server
measurements use) and prints request preparation and emission for each width,
so preparation that grows faster than the module count shows.
`build.scaling.ratio` holds it to linear growth: request preparation per own
module at 1000 leaf modules is at most 1.5 times that at 100 (the fixed work
of the built-in modules makes a linear preparation well below 1).

Linux reads RSS from `/proc`; macOS uses `ps`. The LSP uses Linux's lifetime
high-water mark or samples every 250 ms on macOS. Server RSS is sampled during
the soak. `target/perf-environment.json` records the platform, CPU, Node version
and methods beside the measurements. Compare runs on the same host and toolchain;
these budgets do not promise equal latency on different hardware. A budget's
`runners` give CI's hosted CPU models, by the start of the model name, their
own budget with a `reason`: those models measure the same code slower or faster,
by a different factor for each metric. Any other CPU is held to the metric's
budget, and a failure names the model whose budget it missed.

`just bench` builds each `tools/bench/<name>.fl` in release for rt (the
default runtime), for Effect, and for Go, and compares them with a hand-written
JS program, `tools/bench/native-js/<name>.mjs`, and a hand-written Go program,
`tools/bench/native/<name>/main.go`. The native JS program is plain Node ESM
with no dependencies: it uses `Array`, `Map`, `Set`, `String`, `BigInt` and
`JSON` where the Flick program calls std, `| 0` and `Math.imul` where `Int`
wraps, and keeps the program's own algorithm for code it defines (a persistent
tree stays persistent). A header comment names every place where the algorithm
differs, such as a mutated `Map` in place of a persistent `HashMap`. Every
native Go program uses Go 1.23 and the standard library only, built with
`go build`, with no `unsafe`, pools, manual loop unrolling or precomputation
that the Flick program does not perform; a header comment there names its
differences too. rt, Effect, Flick Go, native JS and native Go must write
identical stdout. `tools/bench/rusage` alternates the programs at the same
`GOGC` (`400` unless `GOGC` is set in the environment) and reports least
`user + sys` CPU time, host CPU, Node and Go versions, `GOGC`, load average
and the `startup` ES module count. The table reports `rt / native`, `rt / native` without the
startup difference (`(rt − (startup_rt − startup_native)) / native`),
`effect / native` and `Go / native`. Rows whose native program mutates in place
what Flick keeps persistent (`hashmap*`, `trie*`, `classes*`, `insert_many*`)
are reported in a separate table. Each ratio must stay within its single-line
budget in `tools/bench/budgets.json`; budgets only go down, and `just ratchet`
rejects a loosened one.

`just bench-kernel` runs microbenchmarks of single rt kernel operations on
`runtime/dist` (`tools/bench/kernel.mjs`), executing `N` operations per round
for `R` alternated rounds after a warm-up, checking every row's computed
result on each round, reporting best `ns / op` with the host line, and writing
the measurements to `target/bench-kernel.json`: a bind, `flatMap`, `map2`, a
queue offer and take, an empty scope opened and closed, an operation call,
structural equality and hashing, stdout writes, and a generator step. Its rows
carry no budget and never fail on a budget (a wrong result exits non-zero
naming the row); the whole-program ratios of `just bench` are what the budgets
hold.

`just bundle-size` compares the same arithmetic-and-output source on Effect
(`pure`) and the native runtime (`pure-rt`), and checks a separate pure library
(`none`) with no host I/O or foreign declarations. It also reports minified source
bytes attributed to the runtime, adapter, Effect and UI/React. Those categories
describe retained code; gzip sizes cannot be added per category. Action spans
are opt-in through `Ui.Tracing`; a bundle regression checks that unused span
construction is removed. `just ratchet` prevents silently loosening budgets in `justfile` (`just wasm`),
`tools/perf/budgets.json`, `tools/bench/budgets.json` and
`tools/bundle-size/programs.mjs`.

## What the test suites cover

Where to look for the tests of a behavior, and where a new one goes:

| Behavior | Tests |
| - | - |
| kinds, instance resolution and coherence | `tests/check/{pass,fail}/types/kinds.fl`, `tests/check/fail/classes/` |
| cold tasks, direct calls binding results, stage and evaluation order | `tests/run/codegen/{task_twice,stage_order,eval_order}.fl`, `tests/check/{pass,fail}/effects/`, `flick/tests/cli/first_slice.rs` over `examples/first-slice/` |
| error rows and `Cause`, services and layers | `tests/run/stdlib/effect/`, `tests/run/codegen/{errors,defect,services}.fl`, `packages/effect-ts/test/{cause,layer}.test.ts` |
| scopes, owners, `parallel` and races | `tests/run/runtime/`, `packages/effect-ts/test/{scope,concurrency,race}.test.ts` |
| regions and captures | `tests/check/{pass,fail}/regions/`, `tests/check/projects/regions/` |
| `Float` semantics in debug, release and constant folding | `flick/tests/cli/e2e_numbers.rs`, `tests/run/codegen/numbers.fl`, `flick-core/tests/compiler/consteval_node.rs` |
| optimizer passes | `flick-core/src/opt/tests.rs`, `tests/run/codegen/release.fl` |
| `deriving Schema`, codec policies, strict export, OpenAPI | `tests/{check,run}/**/schema/`, `packages/effect-ts/test/{schema,httpapi}.test.ts`, `flick/tests/cli/schema_export.rs` |
| FFI callbacks, `.d.ts` import and reviewed bindings | `tests/run/ffi/`, `packages/effect-ts/test/callbacks.test.ts`, `flick-ffi/src/ffi/tests.rs`, `flick/tests/ffi_command.rs`, `tools/dts-importer/test/` |
| SQL | `tests/check/{pass,fail}/sql/`, `tests/run/sql/`, `packages/effect-ts/test/sql.test.ts`, `flick/tests/sql_postgres.rs` over `tests/postgres/` |
| UI | `tests/check/{pass,fail}/ui/`, `tests/run/ui/`, `packages/effect-ts/test/ui-*.test.ts` |
| the `cli` block | `tests/check/{pass,fail}/cli/`, `tests/run/stdlib/cli/`, `flick-core/src/project/load/plugins_tests.rs` (the calls it stands for), `flick/tests/cli/lsp_editor/cli.rs` |
| hover, the language server and the TypeScript projection | `flick-core/src/ide/tests.rs`, `flick/tests/cli/{lsp_command.rs,lsp_editor/}`, `flick-core/tests/projection.rs`, `flick-core/src/codegen/ts/tests.rs` |
| the CLI: no code run by `check`/`build`, run generations, `dev`, cache, pnpm, exit codes, NDJSON | `flick/tests/cli/{cli_project,cli_run,check_command}.rs` |
| `.d.ts` façades and `pack` | `flick/tests/cli/dts_command.rs`, `flick/tests/cli/cli_run.rs` |
