# Exercises

Each `<topic>/<number>/` contains `check.toml`, `starter.fl`, `solution.fl`,
and `broken.fl`. The starter is the original prompt. The broken answer must compile
and have the requested export, but produce the wrong output.

An optional `suite.fl` holds hidden tests: `import` lines, then a `suite`. After
the output matches, its imports join the answer's, its suite follows the code,
and every test of the file must pass, the answer's own among them; otherwise
the check answers `tests`. An exercise with a suite has one more file,
`overfit.fl`: an answer that prints the expected output and fails the suite.
`testing/01` has both: its `overfit.fl` returns 2 or 3 for the two inputs shown.
The page's data holds the suite, so a learner who looks for it finds it, but
neither the goal nor the messages quote it.

`check.toml` supplies the exported function name, its TypeScript
`argument_types` and `return_type`, expected trimmed stdout (`output`), and
English/Russian `title`, `task`, and hints (Russian keys end in `_ru`): one
`hint`, or `hints`, a list shown one at a time, empty for an exercise to solve
alone. `question`, `choices` and `answer` (the index of the right choice) add
a question the learner answers before the code is checked.
`starter_error` names the one error code the starter reports (`FLICK-T003`
when absent). Until it is fixed the answer is `fix-errors`; with any other
error it is `other-errors`, and the learner reads that this is not the error
the task starts with. For `signatures/01` the starter gives `fix-errors`, and
a source that does not parse gives `other-errors`.
A `todo` in an expression compiles with the warning T022 and is not an answer:
the check gives `todo`. Any other warning is advice and does not fail an
answer, while CI keeps the solution free of all of them.
`runs = true` asks for an export that runs (`->{}`): its declared result is
an Effect of the `return_type` that needs and fails with nothing.
The current checker supports one or more curried primitive string, number, and boolean arguments,
and those result types plus void. Add support in the shared checker and loader
before using more complex signatures.

The site loads and validates TOML at build time. Its normalized data is embedded
in the lesson page; the browser never parses TOML or reads the filesystem.
`src/playground/exercise.ts` applies the same rules to browser-worker and native
CLI results. `test/lesson.test.ts` discovers all exercises automatically and
checks each starter, solution, and broken answer.
The running `effects/01` exercise is also tested with both emitted runtime
forms and in the browser: errors, wrong output, then a correct answer. The Docs workflow runs these
checks before publishing.

## Steps of a project

A topic can build one program over several steps, as `till/` does, the fixture
of these rules. Its numbered directories hold directories in place of the
single files, and each keeps only the files it adds or changes, by their paths
in the project:

| Path | Holds |
| - | - |
| `starter/` | files the step gives: `src/Receipt.fl`, `prices.txt` |
| `solution/` | the learner's files as the reference answer writes them |
| `broken/` | the learner's files of an answer that compiles and fails the suite |
| `suite.fl` | the hidden tests, a whole module `Suite exposing (tests)` |
| `check.toml` | the texts above, and the fields below |

The files of a step are the answer to the step before, without those in
`remove`, with `starter/` over them. Nothing is patched: a changed file is
written out in full.

| Field | Means | Accepted | Rejected |
| - | - | - | - |
| `edit` | the files the learner writes; the page shows the rest as read-only | `["src/Price.fl"]` | `["src/None.fl"]`, which the step does not have |
| `remove` | files of the step before that this one starts without | `["src/Receipt.fl"]` | `["src/Receipt.fl"]` in the first step |
| `starter` | the outcome of a check where the learner starts: `todo`, `fix-errors`, `other-errors`, `missing` or `tests` | `"todo"` | no value |
| `starter_error` | as above; a step with a starter that compiles leaves it out | `"FLICK-R004"` | |
| `local` | the browser cannot check the step | `true` | `"yes"` |

`export`, `argument_types`, `return_type` and `output` are not read. A step
passes when every module of the project compiles, none holds a `todo`, and
every test of the suite passes. An error in one of the learner's modules or in
a given one is `fix-errors` or `other-errors`, as for one file; when only the
suite does not compile, the project lacks what the task asks for, and the
answer is `missing`. The page lists each test, with what the matcher of a
failing one expected and got.

A step that needs a clock, files or a server gets a fake from its own suite,
which provides the layer: no check reaches a live service. `starter/` may not
hold a file that an earlier step let the learner write, since the learner's
own code takes its place.

The next step starts from the code that passed the one before. **Start from
the reference** puts the reference answer in its place, and **Show solution**
the answer to this step; neither completes the step. A draft is kept for each
file the learner writes, so a change of the files a step gives does not lose
it.

A `local` step says that the browser does not check it. The learner downloads
the project with the suite in `test/`, runs `flick test --target vm`, and marks
the step as done. CI runs that suite as it does every other.

`test/steps.test.ts` builds every step from the first and checks its start,
reference and broken answer; `e2e/project-course.spec.ts` checks the same
answers in a browser.

## Pages

A page of the tour mounts an exercise through `tour/index.json`, with
`{ "id": "<page>", "exercise": "signatures/02" }`; other pages can use
`<Playground locale="en" lesson="signatures/02" />` (and a corresponding
Russian page). State and actions live in Flick. Drafts
and completion use per-exercise local storage keys; existing signatures/01 keys
remain compatible. Showing a solution does not mark it complete.

The goal beside the editor comes from the same `check.toml` fields: the
export with its type as the `.d.ts` declares it (an Effect for `runs`), and
the expected output. It shows nothing the check does not compare. When the
checker reports a `todo`, the goal says what it is: in an expression, a
placeholder of the required type (warning T022) that fails when it runs; in a
signature, error T024, whose fix writes in the inferred type. Neither is an
expression hole that shows its inferred type: the goal does not infer holes.


## Limits of the rules

The evaluator checks the emitted export signature and runs the program's entrypoint,
then compares stdout. It does not invoke an arbitrary exported API with secret
arguments: a compilable wrong-output fixture is a rejection regression, not a
hidden test, which `suite.fl` holds. Complex argument/result types must be
added to the shared loader/evaluator with browser and CI regressions when a
course actually needs them. A `todo` in a
signature needs no rule of its own: it is an error.

In the browser, preparing the program, running it and running a hidden suite
have ten seconds each; past any of them the check answers `timeout`. A second press of the button, an edit
and a newer check stop the running one, and a stopped check never marks the
exercise done. The program runs in a worker of the learner's own page: the
rules keep an honest learner honest, and do not guard the answer.
