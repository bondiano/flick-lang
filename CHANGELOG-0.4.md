# Changelog of Flick 0.4

## 0.4.0 — 2026-12-19

To upgrade a 0.3 project, update existing official package and runtime pins
to `0.4.0`. Run `flick migrate explicit-std` to preview new dependencies and
imports. Apply them with `flick migrate explicit-std --write`, then run
`flick install` and `flick check --fix`. Review the
[breaking changes](#breaking) below before rebuilding.

### Language and libraries

- **Ownership.** The checker tracks moves and borrows on each control-flow
  path. An `affine` value can be used at most once and a `linear` value
  must be consumed. `Dup` and `Discard` express those permissions in generic
  code. Mutable records support checked writes and fresh shallow updates.
- **Local state.** Local code can fail with typed errors and call functions
  that pass through its service row. `Local.Array` checks reads and writes.
  The standard library adds bounded buffers and checked indices.
- **Conversions.** `TryInto` supports fallible conversions. A `From`
  instance supplies the corresponding `Into` conversion, and `?` can
  convert a propagated `Result` error with a single `From` step.
- **Classes.** Superclasses and GADT constructors can carry quantified
  constraints. A premise may itself be quantified once (`FLICK-T116`
  for deeper nesting). `flick check --fix` flattens nested `forall`
  binders in a constraint head. Instances can derive via a named strategy.
- **Type-level programming.** Core adds logic, lists, grids, sets and text
  parsing. The editor shows type-level definitions and reduction steps.
- **Function hints.** `@inline`, `@inline always` and `@inline never` on
  top-level functions survive specialization and publication. The compiler
  checks placement and duplicates but does not yet optimize based on them.
- **Networking and data.** JS and Go servers support WebSockets. The SQL
  plugin checks SQLite queries, and VM builds with SQLite enabled can run
  them through `Vm.Sqlite.fetch` and `Vm.Sqlite.apply`.

### VM and tooling

- **REPL.** Debug VM phrases in the terminal and browser. In a project,
  inspect dependencies with `:deps`, `:dependents` and `:impact`, refresh
  pure expressions on reload with `:watch`, and run tests against the
  accepted revision with `:test`. VS Code, Zed and Emacs can connect to
  the project REPL.
- **Embedding.** Rust and C hosts can embed the VM and supply callbacks.
  The VM can call C libraries on Linux, macOS and Windows. New hosts
  support native graphics, input and mobile apps.
- **Reproducible runs.** `flick build --target vm --store <dir>` pins each
  program and its image and prints its root. Run the saved program after
  its sources change with `flick run --target vm --store <dir> --program <root>`.
- **VM plugins.** In the default `dev` runtime, `flick run --target vm`
  links plugins declared by source dependencies with `[package] vm-plugin`.
  It checks pins, imports, bindings and capabilities before `main`. Plugin
  functions accept records of scalars in label order. Hot intrinsics can
  take records of `Int`s directly. See `vm/tests/plugin-bytes` for an
  example and `Plugins::copies` for payload copy counts.

### Breaking

- **Dependencies.** Projects must declare `std` and the official packages
  they use in `[dependencies]`. Import modules outside the prelude
  explicitly. The migration above updates manifests and imports together.
- **Assertions.** Replace `let assert` (`FLICK-T027`) with `let … else` or
  `match`, or set `no-let-assert = false` under `[lint]` for internal
  invariants. Use `flick inspect <module> --emit defects` to trace potential
  defects.
- **Instances.** Remove same-type `Into` and `From` instances. Use a named
  function or a distinct nominal target to change a value. If matched
  evidence overlaps a quantified assumption (`FLICK-T115`), remove the
  redundant assumption from the signature.
- **Record arguments.** Update calls to `Cli.flag`, `Http.ClientRequest.make_with`,
  `Crypto.pbkdf2` and `Route.path` and rebuild with matching runtime adapters.
  `FLICK-T039` now warns above four parameters by default. Set `[lint] max-params`
  or use `[lint.max-params-by-function]` for fixed external signatures.
- **Plugin SDK.** Pass records to `Quote.binding`, `Ir.fold_bodies` and the
  `complete`, `hover` and `derive` methods. Standalone `derive` hooks take
  a request record. Regenerate the entry module. WIT exports keep their
  positional arguments. Rename any plugin attribute called `inline`.
- **VM tiers.** Replace tiers 0, 1 and 2 with `--vm-tier reference`,
  `--vm-tier engine --native off` and `--vm-tier engine` respectively.
  Use `--tier` for VM builds. Rust embedders should use `reference`,
  `engine` and `engine::native`. Their `execute_main_with_plugins` functions
  now take program arguments and an optional console sink.
- **VM plugin ABI.** Only type imports from `flick:vm-plugin` are allowed.
  `bytes` and `owned-bytes` carry buffers in plugin memory. Implement
  `adopt`, `take` and `release` on `PluginHost`. Guest plugins implement
  `flick_plugin::vm_guest::Plugin` and use `flick_plugin::export_vm_plugin!`.
- **Build artifacts.** Portable IR `0.28.0` carries quantified constraints
  and inline hints. Published interfaces use schema 53. Rebuild packages,
  backend components and plugins with 0.4 and refresh their pins.
