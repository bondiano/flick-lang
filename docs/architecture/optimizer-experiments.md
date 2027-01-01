# Changing the release optimizer

Status: accepted. This page decides what a change of the release optimizer is
compared with, what it has to keep and what it may claim. It changes no build.

A faster optimizer, an optimizer that finds better code and an optimizer that
knows a new rewrite need different evidence. A benchmark that mixes them proves
none: code that got faster may come from a budget that ran out later, and a
faster compiler may have tried less.

This page is about experiments: an artifact beside the reference, or a claim of
result A or B below. Ordinary work on the reference goes on as before, by a
reviewed pull request with the checks of the
[validation matrix](../agents/validation.md). Such a pull request says which kind
of change it is, and one that calls itself an engine change shows an equal
replay. It moves the reference, so an experiment that runs at that time keeps
the reference it was started with.

## Words

| Word | Meaning |
| - | - |
| request | Everything the optimizer reads: the typed IR of the module, what it exports, the definitions of other modules, the instances, the lang items and the reviewed primitives. In code, a `Module` and the `OptimizeContext` without its `eval_config` and `inline_cost`. |
| policy | Everything that chooses among rewrites that are all allowed: which passes run and in which order, the order of items and call sites, how ties are broken, the cost model, the limits, and when and how much work is charged to them. |
| engine | The Rust code that carries out a policy. |
| capability | A rewrite, a rule, an evaluated primitive or an abstraction that the reference cannot use. |
| reference | The optimizer a build gets when nobody asks for another. |
| logical work | A count that can stop the search: evaluator steps, trials, nodes of trials, growth. Time, fuel and memory are not logical work. |

## Three kinds of change

Ask the questions in this order. The first "yes" names the change.

1. Can it make a rewrite for which the reference has no rule, whatever its
   limits? It is a **capability**.
2. Can it, for some request, choose another rewrite, try in another order,
   stop at another place or charge another amount? It is a **policy** change.
3. Otherwise it is an **engine** change.

| Change | Kind | Why |
| - | - | - |
| Another order of rules, passes, items or call sites | policy | The order decides what is left of a limit for the next candidate. This holds also when every output of the corpus is the same. |
| A limit, its unit, the cost model, or the moment of the charge | policy | It moves the place where the search stops. |
| A trial that ended in `declined_work_budget` and is now accepted, or the reverse | policy | A different outcome of a logical budget is a different search. |
| A trial skipped because its result is known to be a refusal | policy | The refusal was recorded and its steps were charged. An engine may skip the computation only if it reports the same refusal and charges the same steps. |
| Hashing, sharing, allocation, a memo, threads, with the same records and charges | engine | |
| A new primitive in the evaluator, a rule from a catalog, a generated helper | capability | |
| A rewrite removed because it was wrong | none of these | It is a fix. The fixed optimizer becomes the reference, and runs against the old one are not compared with it. |

A change of two kinds is two changes, each with its own comparison. If that
cannot be done, it is judged as the first kind it matches above.

## Same-policy replay

An engine change is checked by running the reference and the candidate on the
same requests. These must be equal:

| Compared | Today's record |
| - | - |
| The optimized module | the module `optimize_with_cost` leaves, for the native code. A component does not show it |
| The emitted files, byte for byte | the output directory of `flick build`, with the source maps |
| The decisions, in the order they were made | `EvalDecision`, `InlineDecision`, `FusionDecision`, `BoundsRewrite` |
| How each trial ended, with its reason | `EvalDecisionOutcome`, `InlineDecisionOutcome`, `FusionOutcome` |
| The logical work of each trial and of the module | `EvalDecision.steps`, `EvalCounters`, `ModuleInlineStats` |

Free to differ, and reported: elapsed time, processor time, peak memory,
allocations and `WorklistStats`. The last one counts visits of bodies, and no
visit is charged to a limit.

Three rules keep the comparison meaningful:

- No decision reads a clock, a processor count or free memory. Today the
  optimizer reads a clock only to fill a report.
- The fuel of `generate` is a limit of the host. An engine change moves the
  place where it runs out, so a run without enough fuel is a failed run. It is
  not a decision and not an equal result.
- The answer does not depend on the order of a hash map, on a warm memo or on
  the number of threads. The host already runs `generate` twice and refuses a
  component with two answers. That finds differences inside one component, not
  between two.

### The record

`flick_core::opt::replay` writes the record of one run on one module and compares
two. The `opt_telemetry` example does both for a file, so the reference and the
candidate can be two checkouts of the compiler:

```sh
cargo run --release -p flick-core --example opt_telemetry -- app.fl js > reference.json
# the same in the other checkout, into candidate.json
cargo run --release -p flick-core --example opt_telemetry -- compare reference.json candidate.json
```

| Answer | What it means |
| - | - |
| the same search | Decisions, charges, outcomes and the module are equal. |
| another request | A module of the program, such as one with an instance that this one uses, or the table of lang items differs. Nothing is compared. |
| another search | The policy or a limit has another name or number, or a decision, a charge or an outcome differs. This is a policy change or a capability. The answer names the first different decision of each pass. |
| another module, by a pass that records no decisions | The records are equal and the modules are not. |

The optimizer chooses nothing at random, so a record has no seed. The request has
the code of every module of the program, so an edit anywhere makes a new one.

Logical work is counted in these units. The name of a unit is the name of its
limit in the record:

| Unit | One is | Limit | When it is charged |
| - | - | - | - |
| evaluation: steps of a module | a step of the evaluator | 20,000 | Before the step, also where the evaluator only learns what a local name holds. What a refused trial used stays charged. |
| evaluation: steps of a trial | the same | 2,000 | With the step of the module. |
| inline: trials | a call whose function is tried in its place | 512 | Before the trial. |
| inline: nodes of trials | a node of the function, and of what the trial gives | 16,384 | The function before the trial, the result after it, so the last trial may go past the limit by the size of its result. |
| inline: nodes of growth | a node that an accepted trial adds | 1,024 | When the trial is accepted. |

The record of a search that a limit stopped is the same on every run, as
`a_limit_that_is_reached_stops_every_run_at_the_same_place` checks at the limit
and one unit below it.

What the records do not show yet: devirtualization, specialization, known
shapes, scalar replacement, lazy cells and the simplifier report no decisions.
For them only the two outputs are compared, and a difference names no pass.
Static refusals of the inliner are recorded once for a place, not at each try.

## What an engine change can claim

The optimizer is one source that runs in two places: in the JavaScript
component under Wasmtime, which is what `flick build` uses, and as native code
in tests and tools.

| Evidence | Supports | Does not support |
| - | - | - |
| Equal replay on a corpus | The candidate made the same search on these requests. It is as correct there as the reference. | That it does so on every request, or that a rewrite is correct. |
| Time of the native code | A faster native optimizer. | A faster `flick build`. Bounds checks, memory growth and hashing cost differently under Wasmtime. |
| Time of `generate` in the component | A faster `generate` in the release profile. | A faster build, if decoding or emission is most of it. |
| Time of a whole `flick build`, cold and warm | What a user waits for. | Which part got faster. |
| Fewer instructions or allocations | An explanation. | A speed claim alone. |

The report compares with two references: the revision right before the change
and a fixed older one, so that a row of small losses shows. It has the raw runs,
with those that failed or ran out of time, peak memory, the size of the
component and the time to build it. An engine change says nothing about the
speed of the generated code. That code is the same.

## Where the time goes

`flick build --timings` shows a generation of the component with the phases of
the optimizer, what each of them did and why it stopped. Use it to choose what to
change, not to prove a speed: the numbers of one run move with the load of the
machine. The report has a price of its own, and a new phase has to keep it small.
The fuel that the calls of a build use shows it exactly, because instructions are
counted the same on every run:

| Project, `--profile release` | Calls | Without phases in the component | With them, nobody listens | With them, `--timings` |
| - | - | - | - | - |
| `examples/mtl` | 118 | 900.1 M | 903.6 M, +0.38% | 903.6 M, +0.39% |
| `tools/load/ssr` | 173 | 1,148.1 M | 1,153.1 M, +0.44% | 1,153.6 M, +0.48% |

A call for a module that names its phases uses 30,000 instructions more, whatever
the size of the module. What the host does for a listener is not in these numbers.

## Results

**A, the same search in less time.** One hot path of the current engine, chosen
from a profile, gets faster in the component. The replay is equal on the whole
corpus.

**B, a better search at an equal price.** One frozen policy finds verified code
of the declared quality sooner, or finds better verified code with the same
logical work, on the class `ScalarDecision-v1`. The time of the checker and of
the searches that found nothing counts.

The goal, the thresholds, the protected measures, the corpus with its split and
the number of runs are written down and committed before the first measurement.
A result is then one of four:

| Result | When |
| - | - |
| met | Every threshold holds, and no protected measure is worse than allowed. |
| not met | The plan was carried out, and a threshold does not hold. |
| inconclusive | The plan was carried out, and the interval contains the threshold. |
| failed coverage | A required case has no pair of runs. |

Only "met" closes A or B. The others can close the experiment.

`ScalarDecision-v1` has small functions that are pure and total, over `Bool` and
`Int`, with linear comparisons and branches. `Int` wraps modulo 2³², and the
integers of a proof do not. So each intermediate `Int` operation needs a checked
range. A function without one is outside the class. A function with a call of
foreign code, an effect, a loop, a mutable place or a float is outside it too.

## The first profile

Results A and B are for `js-release-v1`. A number for another target, runtime or
option is a number of another profile.

| Part | Value |
| - | - |
| Target and environment | `js`, `js/node` |
| Build | `--profile release`, `[target.js] runtime = "rt"`, all other options as they are without a word in `flick.toml` |
| Limits | `EvalConfig::default()`, `InlineBudget::default()`, `InlineWorkBudget::default()`, 2 rounds, 8 steps |
| Cost model | `NoInlineCost`: on JavaScript the generic rules decide, and no target cost |
| Primitives | `ReviewedPrimitives::for_js` |
| Node | the version in `.tool-versions` |

The attributes `@inline` and `@optimize` are a part of the source, so they are
a part of the request and not of the profile.

### The starting point

| Part | Value |
| - | - |
| Compiler | [`1d934108c`](https://github.com/bondiano/flick-lang/commit/1d934108c) |
| IR and backend contract | `0.37.0`, `flick:backend@0.1.0` |
| `flick/js` component | version `0.5.0`, SHA-256 `280e0a7576667eda97c0dd7007fe6e6d2da602e7fea23ca9ca3fa39ed78ede81` |
| Node | `24.18.0` |
| Size of the optimizer | `flick-backend-support/src/opt`, 48,908 lines with tests |

This is the older reference of every report until a later decision moves it.
To check that a machine has the same starting point, build the benchmarks at
that revision and compare the digest of the emitted JavaScript. The source maps
are left out, because they hold the path from the output to the source:

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo build -p flick
for f in tools/bench/*.fl; do
  target/debug/flick build "$f" --target js --profile release \
    --out-dir "target/start/$(basename "$f" .fl)" || exit 1
done
(cd target/start && find . -name '*.js' | LC_ALL=C sort | xargs sha256sum) | sha256sum
```

It prints `085f7602a442b6cef2daa409eb63f100c302fbdd2a84396cf29b901718d6d46c`.

### What moved since the design

The plan was written against `85f5a46c6`. 62 commits changed the
optimizer since then, and some of its premises:

| Then | Now |
| - | - |
| Inlining in several passes, each with its own size limits | One decision for each call site in a round, with one growth limit and one work limit |
| Counters of how evaluator trials ended | Records of each decision of the evaluator, the inliner, list fusion and guarded reads ([`opt_telemetry`](../../flick-core/examples/opt_telemetry.rs)), and a paired harness ([`opt_measure`](../../tools/bench/opt_measure.mjs)) |
| Every body visited in every round | A list of the bodies that changed, with their users |
| No independent check of a rewrite | The reference model proves each [guarded read](../../flick-model/src/opt_evidence.rs) again, with an arithmetic certificate |
| One cost model | Go has a cost of its own boundaries, and native builds can use a measured profile. `js-release-v1` uses neither. |

## From an experiment to the default

| Stage | What it is | What it needs |
| - | - | - |
| proposed | A branch. Nothing is published. | |
| opt-in | A published artifact that a project names itself | Its kind, a fixed digest, and the evidence below |
| default | The artifact becomes the reference | A separate reviewed pull request with result A or B met, the protected measures kept, and every check of the validation matrix for the optimizer |

| Kind | Evidence for opt-in |
| - | - |
| engine | An equal replay on the corpus, natively and in the component |
| policy | The checks of the reference: the end-to-end corpus in both profiles, and the outputs of the corpus reviewed. Where a checker exists for a rewrite, its answer for each use |
| capability | For each use, an independent check against the actual IR region and its assumptions. Passing tests alone do not admit a rule |

When a proof, a quality check or a budget fails, the build takes the result of
the reference and says so in its report. An optional optimizer never fails a
build that the reference can do.

### How the reference stays selected

- An experimental engine is a backend component with **its own id**, such as
  `flick/js-candidate`. It is never a version of `flick/js`, not even a
  pre-release: an unpinned project takes the newest version of that id.
- A project selects it with `[build.backend]`: id, version, digest and file. A
  developer can also name its directory in `FLICK_BACKENDS_PATH` and its target
  on the command line. Nothing selects it by itself, neither a file that lies
  beside the project nor an entry in the index.
- A policy or another artifact is given by an option that the component declares
  in `describe`. Without the option the component does what the reference does.
  The option is a part of the build request, and so of every cache key.
- A new default gets a new digest. The old component stays in the package
  store and among the releases under its own digest. A project returns to it
  with `flick.lock` or `[build.backend]`, and the repository returns to it by
  reverting the change of `backends/js/package`.

[`backend_assets.rs`](../../flick/tests/backend_assets.rs) holds these rules:
a candidate in the index with a newer version changes neither `build` nor
`update`, and a pin in `flick.lock` stays until `update`.

## Later

Capabilities come after A and B, in this order: a certified helper, then one new
rule or abstraction that is admitted again in each run of the experiment. Finite
machines, collections and lazy cells are extensions with criteria of their own.

Not planned under these rules: another order of float operations, rewrites
across a service, a task or a scope, and rewrites of foreign calls. A plan that
needs one of them changes what a program can observe, and that is a decision
about the language.
