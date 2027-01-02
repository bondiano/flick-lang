# Changelog of checks, builds and caches in Flick 0.6

The part of the [changelog](CHANGELOG.md) on how fast the tools work.

## Unreleased

- An edit of a comment in a program for `native` or `wasm` no longer leaves the
  files of the old text. They named old places in the source, and a release
  build with `--debug-info none` could print the line a call had before the edit.
  Such an edit is now built like any other: in a small native program it takes
  about 175 ms, not 25. The `trivia-cache/` directory in `.flick` is no longer
  used and can be deleted.
- Two clean `native` builds with debug information write the same executable.
  Before, it named a temporary directory of the build.
- A release build for `native` names the types in its LLVM code in the order of
  the program. The names could follow where the compiler had its data in memory,
  so an edit could change the code of modules it did not reach.
- `.flick-backend.cbor`, which a build writes beside its output, names the
  program by one digest for all targets, and lists the target, its options, the
  tools and every file with its digest. See
  [the record of a build](docs/backends/registry.md#the-record-of-a-build).
- A `package.json`, or another file or directory of installed packages, that
  cannot be read is an error that names it, in `flick doctor` too. Before, it
  passed for a missing one, and an editor went on without the package after the
  file could be read again.
- `flick check` and builds no longer slow down on many cores in a project whose
  modules import each other in a long chain. On 32 cores an edit of the first
  module of a chain of 32 takes 35 ms to check, not 220.
- The first build after one that changed something no longer loads the backend
  when there is nothing to do: 16 ms in a small project for JS, not 57. Only the
  second such build was that fast before.
- A debug build for JS or Go emits again only the modules an edit reaches, and
  writes the files a clean build writes. After an edit of one function in a
  project of 22,000 lines it takes 0.2 to 0.3 s for JS, not 0.9, and 0.9 to
  1.6 s for Go, not 1.5 to 2.6, most of it `go build`. A backend of your own can
  [do the same](docs/backends/contract.md#optional-emission-in-units).
- A build for Go writes each Flick module as a Go package of its own, so
  `go build` compiles and keeps them apart. In a program that uses all of its
  22,000 lines an edit of one function takes 1.0 s in debug, not 3.3, and 2.5 s
  in release, not 4.8. Programs are as fast and as large as they were. The files
  are in `go/main/m_App_Main/`, no longer beside `main.go`;
  [`--sources-only`](docs/src/content/docs/reference/codegen.md#go-target) keeps
  the one package. Fields of the structs in generated code are exported now:
  `F0`, not `f0`.
- A release build for JS does so too, with the code it copies between modules:
  after the same edit it takes 0.4 s, not 1.1. A build of everything is no
  slower.
- A release build for Go emits again only the modules that an edit reaches, and
  those that copy or specialize a function it changed: after the same edit it
  takes 1.0 s, not 2.4. An instance of a generic function is now in the module
  whose code needs it, so two modules that sort a `List Int` have one each, and
  the executable is 0.3 to 1.6 % larger. Go builds no longer share instances of
  a fetched library between projects; native builds still do.
- A build, in debug and in release, decodes from its cache only the modules it
  works on, not the whole project, and keeps its files in the store of the user
  cache: a project has a small record of them in `.flick/cache/`.
- A module with a chain of thousands of operators is kept in the cache like any
  other. Before, every command checked it again.
- `.iface` files are written on one line, which makes them three times smaller.
- An edit in a large project checks less. A module is checked again only when
  something its check read has changed, so a new module or an edit of
  `flick.toml` that no check reads leaves the rest alone, and an undone edit
  takes its earlier result. In a project of 22k lines `flick check` after an
  edit in a function body takes about 70 ms, not 160. A module that imports
  another is checked again for the values its text names, and for types, classes
  and instances: a function added to a module that much of the project imports
  takes 60 ms, not 290. In the editor a new edit ends the analysis it replaces.
  After an edit of a `std` of your own, only the built-in modules it reaches are
  checked and compiled again: `flick build` takes 0.3 s, not 1.1. A package of a
  `path` dependency is checked module by module too, not whole.
  [`--timings`](docs/src/content/docs/reference/cli.md#timings) names the first
  read that differs. The old `modules/` directory of the user cache is no longer
  used and can be deleted.
- The editor asks the disk about each file and directory once after an edit, not
  up to seven times, and hashes only the text that changed. In a project of 22k
  lines diagnostics come 37 ms after an edit in a function body, not 44; 15 ms of
  both wait for the next key.
- `flick build --timings` shows where a
  [generation of the backend](docs/src/content/docs/reference/cli.md#timings)
  spends its time and memory: each phase of the release optimizer, printing and
  source maps, how many calls were inlined, and why the optimizer stopped. A
  backend of your own can
  [name its phases](docs/backends/contract.md#optional-spans) too.
- A plugin that rewrites the IR may
  [send evidence](docs/src/content/docs/reference/plugins.md#evidence-for-a-rewrite)
  that the parts it changed give the same values. Flick checks it, takes the
  program only if all of it holds, and otherwise builds the program it had.
  `flick build --freeze` keeps such a result in
  [a file of the project](docs/src/content/docs/reference/plugins.md#a-result-in-a-file),
  and later builds check it there and do not run the plugin.
- The first `flick check` waits less: a module is checked as soon as those it
  imports are, not after every module of a level. The server of the Conduit
  example takes 0.54 s, not 0.83. After an edit, `flick check` for JS or Go no
  longer reads the code of all modules to see what the environment lacks, and
  takes a third less time in a project of 22k lines.
- A check of a large module takes less: 0.44 s, not 0.61, for one of 974 lines.
  What is found of the ownership of a type is kept for the whole check.
- A Go build keeps a name such as `x_x24_1` apart from the one it gives to the
  second `x` of a function. Before, a function with both did not compile.
- A second `flick migrate explicit-std` in a workspace no longer panics when only
  some of its members use `std`.
- A project with a warning is cached like any other. Before, one warning made
  every `flick build` and `flick test` compile again and every `flick check`
  check that module again. The cached run says the same warnings.
- Checked packages and the outputs of toolchain steps are kept in the one
  store of the [user cache](docs/architecture/user-cache.md), which has a limit
  of 2 GB. The steps of `go build` and of LLVM had none, and the same file was
  kept once for each step. A package is read only as far as a check needs it. A
  directory of the old form is removed a week after its last use.
- The user cache no longer grows with every build: it keeps the last 256
  answers of each of the last 8 backends, and all output directories share
  256 lock files. Each run removes up to 1000 files of a cache that is
  already large.
- `flick test` [does not repeat a run that passed](docs/src/content/docs/reference/testing.md)
  while the tests, their options and what they read stay the same: it shows
  what that run wrote. `[test] inputs` and `env` in `flick.toml` declare the
  files and variables the tests read. Tests that reach time, randomness, the
  network or host code still run each time, and `--no-cache` runs them all.
- The first build with a backend is quicker: on a machine with 32 cores,
  preparing the JavaScript backend takes 0.7 seconds instead of 7.4.
- A release brings the checked built-in modules with it, so the first
  `flick repl`, `check` or `build` after an install starts as fast as a later
  one: `flick repl` in 0.08 seconds instead of 0.8. The archive grows by 4 MB.
- The first command that builds or runs code with a new compiler or a new
  `std` checks the built-in modules once instead of twice.
- `check`, `build`, `test` and `prove` with `--watch`, and `dev`, start on a
  notification of the file system instead of walking the project every
  200 ms; where none come, they walk it as before. A path dependency added
  to `flick.toml` is [followed without a restart](docs/src/content/docs/reference/cli.md).
- The compiler no longer fails with `verified indexed stdlib declarations`
  when another version of it runs at the same time and cleans the user cache.
- `flick lsp` keeps what it checked when a file is saved. Before, an editor
  that watches the files, as VS Code does, made it check the whole project
  again after each save.
- `--timings` tells [what a check did](docs/src/content/docs/reference/cli.md#what-a-check-did):
  how many answers of earlier runs stood, what ran again and because of what,
  and which values of an interface changed. With `--diagnostics json` a program
  reads the same, with the `status` of the run.
- `flick inspect <M> --emit deps` prints
  [what a module depends on and what depends on it](docs/src/content/docs/reference/cli.md#dependencies-of-a-module),
  as the last check recorded it.
- A check without an edit no longer writes what it knows of the project again.
