# The Prelude boundary and `std` as a dependency

This record defines what the language provides with an empty dependency
graph, what lives in the `std` source package, and how the compiler,
optimizer and backends identify standard-library entities after the
explicit-`std` cutover.
It originated as [#1752](https://github.com/bondiano/flick-lang/issues/1752)
for the epic [#1751](https://github.com/bondiano/flick-lang/issues/1751).

## Decisions

| Question | Decision | Alternatives rejected |
| - | - | - |
| What is ambient with no dependency | A minimal **language Prelude**: language types and constructors, the classes that syntax and deriving use, their instances for language types, and the hooks lowering calls. No library functions. | Keep `Prelude.fl` whole (library API keeps versioning with the compiler); one Gleam-style prelude with nothing else ambient. |
| What a project declaring `std` sees | A second, **package prelude**: `Std.Prelude`, imported into every module of a project that declares `std`. It exposes convenience names and the qualifiers `List`, `String`, `Option`, `Result`, `Int`, `Float` and `Seq`. Other modules need `import`. `std = { …, prelude = false }` opts out. | Names only, so `List.map` needs `import List`; every module of every declared package reachable by qualifier. |
| How optimizations find std | **Roles bound to package identity.** An entity is `(package, module, name)`. A trusted provider declares roles in source; `LangItem` in the IR carries the package. Name matching is replaced by roles or by package-scoped bindings. A missing optimization role means ordinary code, never a panic. | Content-digest roles in the style of Lean's `@[csimp]` (every std body change needs a compiler update); kernel-only with rewrite rules (an optimizer redesign beyond this epic); package-name matching as Gleam's withdrawn inliner did. |
| Who may declare roles | **Official sources plus explicit development trust.** Accepted from an official package whose locked source is the official repository at a `std-v*` tag or the toolchain-seeded store (always re-verified by SHA-256 tree hash before trusting). A checkout or fork needs development trust: `FLICK_STD_PATH`, or being the compiler's own checkout that the run develops in (around the project or the working directory, or the one the binary was built from, unless `FLICK_NO_CHECKOUT_STD` disables checkout fallback); a copy or fork reached as a dependency is not trusted. Any other `@lang` is `FLICK-R016`. | Signed releases now (key infrastructure inside this epic); any package with a matching scheme (a wrong body silently miscompiles fused code, as unchecked GHC `RULES` can). |
| Versioning | `std` keeps its own semver (`DEFAULT_STD_VERSION`, parsed from `packages/std/flick.toml` at build time and decoupled from the compiler version). Every built-in official package's `[package] flick` semver range (`FLICK-P033`) and `roles` ABI version (`FLICK-P068`) are checked before checking modules. `flick.lock` pins the exact source. The compiler embeds no std; release archives bundle `seed/` (`seed.json` + official packages) to seed the store offline. | std versioned with the compiler, as `base` is with GHC. |
| Hosts without a manifest | A standalone file, the REPL outside a project and the playground use the **host graph**: language Prelude plus `std` (`DEFAULT_STD_VERSION`) with `Std.Prelude` alone. Optional packages (`stream`, `process`, `ui`, `http`, `rpc`, `observability`, `cli`, `js`) require a project manifest (or explicit host package selection, as in the playground, #1759). | Prelude only with a `--with std` flag; all nine packages implicitly available. |
| Rollout | **One user-visible cutover in one release.** No public opt-in flag and no forwarding period. `flick migrate explicit-std` rewrites manifests and imports. | Manifest flag, then default, then removal; permanent editions. |
| Landing | The integration branch `epic/explicit-std`. Child PRs target it; one merge reaches `main`. | Hidden switch on `main`. |
| Orphan instances | The language package (Prelude and kernel modules) is one package for `FLICK-C006`. Instances of language classes for language types live there. A class that moves to `std` takes its instances along. `std` gets no orphan exemption. | Granting `std` a language-companion exemption. |

## Package structure

| Package | Identity | Holds | Visible as |
| - | - | - | - |
| Language | reserved, compiler-embedded | `Prelude`, the public kernel modules (`Instances`, `Row`, `Symbol`, `Services`, `Errors`, `Record`, `Enum`, `TypeEq`, `Numeric`, `CallSite`, `Fail`, `FuncRef`, `Flick.Defect`, `Flick.Debug`, and `Fiber`, `Scope`, `Layer`, `Exit` whole) and internal hook modules | `Prelude` unqualified in every module; the kernel modules by qualifier, without `import` |
| `std` | `std`, official source | the library, `Std.Prelude` and the moved core modules | `Std.Prelude` imported implicitly when declared (or in the host graph); the rest by `import` |
| Optional | `stream`, `process`, `ui`, `http`, `rpc`, `observability`, `cli`, `js` | domain packages | by `import` when declared in `[dependencies]`; each declares its own `[dependencies]` |

A module is identified by its package and its path. A user module `List` next
to a declared `std` is a second module: `import List` names the user's and
`import std.List` the official one. Inside the compiler the user's has the id
`List__own`, a function of the module and its package alone, so a library
checked on its own keeps its ids in every graph. Two libraries, or a library
and the project, still cannot both have a module `List` (`FLICK-R002`). A user
module `List` cannot match a std role, because roles bind to package identity.

### What leaves `Prelude.fl`

Stays in the language Prelude: the types and constructors marked `@lang`,
`Ordering`, `SchemaIssue`/`SchemaError` (`enum.parse`), `AppError` (the
launcher), `Exit`, `Failure`, and the classes `Eq`, `Ord`, `Hash`, `Show`,
`Display`, `Functor`, `Applicative`, `Monad`, `Alternative` (`do` and its
guards), `Iterable` (`for`), `Awaitable` (`await`), `Dup`, `Discard`,
`NoControl` and `Detached`, with the hooks `from_result`, `await_eff`,
`lazy_*` and `borrow_*`.

Moves to `std` and `Std.Prelude`: `identity`, `parallel`, `parallel_all`,
`parallel_results`, `parallel_exits`, `race_success`, `race_first`,
`timeout`, `timeout_option`, `TimeoutError`, `bind`, `bind_eff`, the codec
helpers (`field`, `optional_field`, `field_effect`, `option_as_null`,
`option_as_nullish`, `on_missing`, `on_missing_effect`,
`ignore_extra_fields`, `FieldCodec`), and the classes `Into`, `Foldable`,
`Traversable`, `Semigroup` and `Monoid` with their instances.

They live in `std`'s module `Std.Base`, which `Std.Prelude` re-exports, and
the instances of those classes for the language's types live with them. The
range hooks `seq_from`, `seq_range`, `seq_range_to` and `seq_to_list` live in
the language's internal module `Flick.Seq`; `std`'s `Seq` has functions of
the same names and schemes, and its `to_list` keeps fusion through the
optimization role `seq_collect`. `Flick.Seq` also holds what the formal
elaboration and the reference model read `for` as, `flat_map`, `singleton`,
`empty` and `each_effect`, without roles: the compiler lowers `for` to IR
nodes of its own and calls none of them. The case tables `String.CaseData` stay in
the language package, private to it: the type-level `Symbol.Upper` and
`Symbol.Lower` read them, and `std`'s `String.Case` reads them too.

## Role classification

Classes:

- **L — language.** Syntax, typing or a representation depends on it. Declared
  by the language package; always present.
- **P — provider.** A typing, derive, lowering or DSL rule attached to a
  package's declaration. Accepted only from a trusted provider; if the
  provider is missing, using the feature is a diagnostic (#1756).
- **O — optimization.** Recognition for folding, fusion, lints or a fast path.
  Accepted only from a trusted provider; if it is missing, the code is ordinary
  and still correct.
- **D — no consumer.** No compiler reads it today; delete it, or name its
  consumer, before the cutover.

| Declared in | Roles | Class | Owner after | Issue |
| - | - | - | - | - |
| `core:Prelude` (80) | types, constructors, classes, sugar and lazy hooks, ownership | L | language `Prelude` | #1754 |
| `core:Prelude` | `ui` | P | `ui` (UI types leave the language with #474) | #1756 |
| `core:Prelude` | `setup` | D | — | #1754 |
| `core:Instances` | `instances`, `ord_lt`/`le`/`gt`/`ge` | L | language | #1754 |
| `core:Numeric` | `numeric`, `integer`, `floating`, operators, `from_int`, `from_float` | L | language | #1754 |
| `core:Row`, `Symbol`, `Record`, `Services`, `Errors`, `TypeEq`, `Enum`, `CallSite` | type-level primitives, record operations, `type_eq`, `enum`, `call_site` | L | language | #1754 |
| `core:Record` | `label` | D | — | #1754 |
| `core:Flick.Debug` | `todo_at`, `echo_at`, `assert_at` | L | language | #1754 |
| `core:Seq` | `seq_from`, `seq_range`, `seq_range_to`, `seq_to_list` | L | internal language module | #1754 |
| `core:Seq` | `seq_map`, `seq_filter`, `seq_flat_map`, `seq_take` | O | `std:Seq` | #1755 |
| `core:List`, `List.Core` | `list_map`, `list_filter` | O | `std:List` | #1755 |
| `core:Option`, `core:Result` | `option_bind`, `result_bind` | O | `std` | #1755 |
| `core:Float` | `float_infinity`, `float_nan` | O | `std:Float` | #1755 |
| `std:Scope` | `scope_run`, `scope_current` | L | language `Scope`, moved whole | #1754 |
| `std:Fiber` | `owner`, `outlives`, `provided` | L | language `Fiber`, moved whole | #1754 |
| `std:Layer` | `layer_run` (`provide` lowering), `layer_merge` | L | language `Layer`, moved whole | #1754 |
| `std:Bytes` | `bytes` | L (a representation) | language type; functions stay in `std` | #1754 |
| `std:Queue` | `queue` | P | `std:Queue` | #1756 |
| `std:Generic` | `generic`, `generic_sum`, `generic_con`, `generic_field` | P | `std:Generic` | #1756 |
| `std:Codec` | `codec_json` | P | `std:Codec` | #1756 |
| `http:HttpApi.Derive` | `path_params`, `wire_codec` | P | `http` | #1756 |
| `rpc:Server` | `server`, `server_function`, `server_guarded` | P | `rpc` | #1756 |
| `stream:Stream.Core` | `stream` | P | `stream` | #1756 |
| `ui:*` (25) | `atom*`, `action*`, `event_*`, `ui_*`, `view`, `serializable*`, `reactivity_*` | D (only `atom_read` has a checker read) | `ui` or removed with #474 | #1756 |

A generated per-role table (role, declaring module, consumers per crate) is
reproducible with `git grep "Lang::<Role>\b"` per area; this table groups it.

## Identity, trust and the backend contract

- An entity belongs to a trusted provider when its module is built in: the
  language's, or a trusted official package's, which the IR keeps
  package-less. A program's own module may bear a built-in name, as a
  project's `List` without `std` does, and a root module is package-less
  too, so the identity a backend can check is (built in or own, module,
  name). `Program.lang` names only items of built-in modules, and
  `Known::of_program` takes the program's own modules: a role, or a
  function a fast path knows by name (`Known::builtin`), counts only in a
  built-in module (#1755). `LangItem` also names the official package that
  provides the role, none for a role of the language (#1756, IR `0.22.0`):
  the role table binds each role to its owner, and only that package may
  declare it. Modules stay package-less in the IR, so the field informs a
  backend and does not identify the item.
- Each role is the language's or a provider's, in `lang_items!`
  (`flick-ir/src/lang.rs`). The role table reports, before checking, a role
  declared twice, by a package that does not own it, a family of roles
  declared in part (`generic` without `generic_sum`), or a language role the
  language does not declare (`FLICK-P043`). A provider's `flick.toml` names
  the roles version it declares for, `roles = 1` beside `flick`; another one
  is `FLICK-P068`. A use of a provider's feature without its role is a
  diagnostic at the use; an optimization role leaves ordinary code.
- A rule of the plugin linked into the compiler, a block head, a derive or a
  watched name, and a runner, apply only where the module sees the official
  package that has their module; otherwise a head, derive or runner is
  `FLICK-R021` with the manifest fix. A runner of a declared source package
  is loaded as a dependency root without an import. `result { … }` stays the
  parser's.
- A role declaration is accepted when the declaring package is the language
  package, or an official package whose locked source is official or
  trusted for development (see the decision table). Otherwise `FLICK-R016`, with a note naming the trust
  option.
- Each role has a scheme in the compiler. A provider's declaration that
  disagrees is a diagnostic at the declaration, not a panic at the use.
- `from "flick:…"` bindings are accepted from trusted providers only. Go
  binding tables become resources of the resolved package with an owner and
  a digest (#1757).
- Backend plugins read roles through `Program.lang` only. A backend that does
  not know a role compiles the Flick body. A std function without a binding
  for a target falls back to its portable body, as a Gleam external without a
  target implementation does.
- Name-based sites from the recognition table move to roles, package-scoped
  bindings or the language package's fixed module names (#1755). VM tags of
  language types keep their spelling, because `Prelude` stays the module that
  declares them.

## Visibility

- The language `Prelude` is imported unqualified everywhere. Public kernel
  modules, `Fiber`, `Scope`, `Layer` and `Exit` among them, resolve by
  qualifier without a dependency or an `import`, as they do today. `defer`
  and `errdefer` lower to `Scope.defer` and `Exit.is_failure` by name, which
  is sound because those modules are the language package's.
- `Std.Prelude` exposes names and module qualifiers via `exposing (module List, …)` (#1753).
- Any other module of an official package is reached by qualifier only
  through an `import` of it or a module an import exposes as `module M`;
  otherwise `FLICK-R022` with the fix that adds the import. Code that a
  `deriving` or a block generates names the modules of its package by
  path without an import, as a macro's absolute paths do, and a signature a
  fix writes imports the modules it names.
- Instances travel through imports as for ordinary packages. Language
  instances are global. A `Std.Prelude` import makes std's instances for its
  prelude modules visible.

## Versioning and hosts

- Official package manifests declare both `flick = ">=x, <y"` and `roles = 1`
  under `[package]`. The compiler checks `[package] flick` (`FLICK-P033`) and
  `roles` (`FLICK-P068`) for every built-in official package before checking
  modules.
- `DEFAULT_STD_VERSION` is parsed from `packages/std/flick.toml` at compiler
  build time so `std` can version independently from the compiler.
- Release archives bundle `seed/` (`seed/seed.json` with SHA-256 tree hashes
  plus the official package trees). On first offline use, `flick` seeds
  `<store>/<tree_hash>` and records `<store>/official/<name>-<version>`.
  Every store load re-verifies the directory's tree hash (rejecting symlinks
  and modified, added or missing files) before granting trust.
- `FLICK_NO_CHECKOUT_STD` (any non-empty value other than `"0"`) disables
  compiler-checkout package fallback for release-style testing; `FLICK_STD_PATH`
  remains an explicit override.
- Cache keys hash each project's resolved graph (package identities and
  interface digests) instead of one implicit set (#1753). The playground and
  REPL take the host graph (Prelude + `std`) or the project's graph (#1759).

## Migration and diagnostics

The cutover is one release (#1760). `flick migrate explicit-std` adds the
missing official package dependencies to `flick.toml` and writes `import`
lines for modules outside `Std.Prelude`.

Diagnostics distinguish a missing package from a missing import or unknown name:

- A name, module, block head, derive or runner that belongs to an official
  package the project does not declare: `FLICK-R021` with a safe manifest fix
  adding `<package> = "<DEFAULT_STD_VERSION>"`. A static table of names that
  moved from the language `Prelude` to `std` powers this diagnostic for moved
  unqualified names.
- A module of a declared package used without `import`: `FLICK-R022` with a
  safe fix that adds the import.
- `FLICK-T001` stays for names that exist nowhere in the graph.
- An untrusted `@lang` role or `flick:` binding: `FLICK-R016` with a note
  explaining why the source is untrusted.
- An incompatible `[package] flick` range: `FLICK-P033`. A roles ABI mismatch:
  `FLICK-P068`. A broken role table: `FLICK-P043`.

## Affected contracts

| Contract | Change | Owner |
| - | - | - |
| IR `Program.lang` | names only items of built-in modules | #1755 |
| Interface entities | package-qualified | #1753 |
| Runtime ABI (`flick:rt`, `flick.kernel`) | unchanged; trust restricted to providers | #1757 |
| VM value tags | unchanged for language types | — |
| Lean `PreludeSchemes.lean` | the generator reads the language package's modules into `PreludeSchemes.lean` and `std`'s into `StdSchemes.lean`, each module checked to be its package's; review `just formal-schemes`, run `just model` and `just lean` | #1755 |
| Reference model | its builtin inputs follow the explicit graph | #1754 |
| Cache keys | per-graph | #1753 |

## Fixtures

`tests/boundary/` pins the pair the cutover reuses
(`flick/tests/cli/prelude_boundary.rs`):

- `prelude-only`: no dependency. Literals, constructors, operators, pattern
  matching, `do` over `Option` and `Result`, `[a..b]` and `[a..<b]`, `task`
  and `await`, `scope` with `defer`. It writes through `echo` and `show`;
  `expected.stderr` holds the lines.
- `std-explicit`: declares `std` by path. `List.map`, `String.to_upper` and
  `identity` without import, `HashMap`, `Host` and `Platform` with one;
  `expected.stdout`.
- `prelude-only-library-name` (`List.length` without `std`) is `FLICK-R021`
  with the manifest fix: `List` is a module of `std`.
- `prelude-only-moved-name` (`identity` without `std`) is `FLICK-R021` too:
  the compiler's table of the names that left the language Prelude says
  which package has it.
- `std-explicit-missing-import` (`Duration` without `import`) is
  `FLICK-R022` with the fix that adds `import Duration`: a qualifier reaches
  a module of an official package only through an `import` of it, or a
  module an imported one exposes as `module M`, `Std.Prelude` among them.
- `prelude-only-std-module` (`Duration` without `std`) is `FLICK-R021`: a
  project sees the modules of an official package only when it declares it.
- `prelude-only-homonyms` has its own modules `List`, `String`, `Int`,
  `Json` and `HashMap`, whose functions mean something else than std's. With
  every implicit package empty it echoes its own results on the VM, JS and Go
  in debug and release: no fast path, fusion or folding takes them for std's.

Both programs run on the VM, JS and Go. `prelude-only` also runs offline with
a clean empty store (`FLICK_NO_CHECKOUT_STD=1`, `FLICK_STD_PATH` unset), and
`prelude-only-escape` is rejected with `FLICK-G002`, proving no `std` package
is loaded when a project declares none.

## Remaining follow-ups

| Topic | Tracking |
| - | - |
| UI roles: bound to `ui` by #1756; delete them, or keep them with #474 | #474 |
| Signatures or content identity (#1483) instead of source-based trust | after the epic |
| Optimizer rewrite rules checked by the model, for third-party libraries | after the epic |
