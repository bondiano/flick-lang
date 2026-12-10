# The Prelude boundary and `std` as a dependency

This record defines what the language provides with an empty dependency
graph, what moves into the `std` source package, and how the compiler,
optimizer and backends identify standard-library entities after the move.
It is the specification of [#1752](https://github.com/bondiano/flick-lang/issues/1752)
for the epic [#1751](https://github.com/bondiano/flick-lang/issues/1751).
The facts below were read from `origin/main` at `cb8895814`; line numbers
drift.

## Decisions

| Question | Decision | Alternatives rejected |
| - | - | - |
| What is ambient with no dependency | A minimal **language Prelude**: language types and constructors, the classes that syntax and deriving use, their instances for language types, and the hooks lowering calls. No library functions. | Keep `Prelude.fl` whole (library API keeps versioning with the compiler); one Gleam-style prelude with nothing else ambient. |
| What a project declaring `std` sees | A second, **package prelude**: `Std.Prelude`, imported into every module of a project that declares `std`. It exposes convenience names and the qualifiers `List`, `String`, `Option`, `Result`, `Int`, `Float` and `Seq`. Other modules need `import`. `std = { …, prelude = false }` opts out. | Names only, so `List.map` needs `import List`; every module of every declared package reachable by qualifier. |
| How optimizations find std | **Roles bound to package identity.** An entity is `(package, module, name)`. A trusted provider declares roles in source; `LangItem` in the IR carries the package. Name matching is replaced by roles or by package-scoped bindings. A missing optimization role means ordinary code, never a panic. | Content-digest roles in the style of Lean's `@[csimp]` (every std body change needs a compiler update); kernel-only with rewrite rules (an optimizer redesign beyond this epic); package-name matching as Gleam's withdrawn inliner did. |
| Who may declare roles | **Official sources plus explicit development trust.** Accepted from an official package whose locked source is the official repository at a `std-v*` tag, or the toolchain-seeded store. A checkout or fork needs development trust: `FLICK_STD_PATH`, a manifest option, or being the compiler's own checkout that the run develops in (around the project or the working directory, or the one the binary was built from); a copy or fork reached as a dependency is not trusted. Any other `@lang` is `FLICK-R016`, as for user modules today. | Signed releases now (key infrastructure inside this epic); any package with a matching scheme (a wrong body silently miscompiles fused code, as unchecked GHC `RULES` can). |
| Versioning | `std` keeps its own semver. Its manifest's `flick` range (already `>=0.3, <0.4`) gains a **roles ABI** version the compiler checks. The lockfile pins the exact source. The compiler embeds no std; the release archive seeds the store for offline use. | std versioned with the compiler, as `base` is with GHC. |
| Hosts without a manifest | A standalone file, the REPL outside a project and the playground use the **host graph**: language Prelude plus `std` of the toolchain's version with its prelude. Optional packages need a project, or the playground's package selection (#1759). | Prelude only with a `--with std` flag; all nine packages as today. |
| Rollout | **One user-visible cutover in one release.** No public opt-in flag and no forwarding period. `flick upgrade` rewrites manifests and imports. | Manifest flag, then default, then removal; permanent editions. |
| Landing | The integration branch `epic/explicit-std`. Child PRs target it; one merge reaches `main`. | Hidden switch on `main`. |
| Orphan instances | The language package (Prelude and kernel modules) is one package for `FLICK-C006`. Instances of language classes for language types live there. A class that moves to `std` takes its instances along. `std` gets no orphan exemption. | Granting `std` a language-companion exemption. |

## Today

### Loading

Nine packages are injected: `std, stream, process, ui, http, rpc,
observability, cli, js` (`flick-core/src/implicit_packages.rs:8-18`).
`flick/src/stdlib.rs` picks their sources once per process: `FLICK_STD_PATH`,
then a declared dependency, then the checkout, then the tag `std-v<compiler>`.
Together with 37 embedded core modules (`flick-core/src/types/builtin_sources.rs`)
they are checked into one builtin environment held in process-global
`OnceLock`s (`types/builtins.rs`, `types/lang.rs`, `build/go.rs`).

- The ordinary loader skips the implicit names (`project/packages.rs:326-330`,
  `:414-416`), so a declared `std` gets no `when`, ABI, plugin, cache-key or
  target-dependency handling, and `pack` short-circuits it
  (`commands/pack.rs:73-87`).
- A qualifier that names a builtin module resolves without an import
  (`types/env_impl.rs:468-493`); an ordinary package's module needs one
  (`types/qualified.rs:161-212`).
- Builtin instances are global (`types/env/shared.rs:59-67`) and the nine
  packages count as one package for `FLICK-C006` (`types/builtins_lazy.rs:72`).
- The packages declare no `[dependencies]` on each other although `http`,
  `rpc` and `ui` import `Stream.Core`, and `rpc` imports `Http.*`.
- One LSP process has one std: a second workspace gets the first one's std,
  lang items and Go tables, and cache salts hash that one implicit set.

### Recognition

Every mechanism compares bare module and item names, including lang items:
`LangItem` (`flick-ir/src/lang.rs:9-16`) and `Known::is`
(`flick-backend-support/src/lang.rs:32`) carry no package. Beyond the 206 roles:

| Area | Name-based recognition | Powers |
| - | - | - |
| Perceus source | ~2000 `global("HashMap","remove")`-style templates; `binding.from() == "flick:Crypto"` (`opt/perceus/source/`) | VM and memory-IR lowering of std facades |
| Release folding | `("String","slice")`, `("List.Core","get")`, `("flick:String","flickSlice")` (`flick-backend-support/src/opt/eval/primitives/mod.rs:97-149`) | Constant folding |
| Layout fallback | `module != "Prelude"`, then `"Int"`, `"List"` (`flick-backend-support/src/layout/catalog.rs:154-179`) | Layouts when a role is missing |
| JS | `matches!(module, "List.Core" \| "List")`, `("Json","parse")`, `module != "Schema"` (`backends/js/src/codegen/js/call_builtin.rs`, `call_rt.rs`, `inline_loops_schema.rs`) | `.length`, range fusion, JSON and Schema fast paths |
| Go | `"List" \| "List.Core"`, `flick:rt` exports `listSortBy`, `hashMapEmpty` (`backends/go/src/codegen/list_spec.rs`, `hash_spec.rs`); 3119 binding-table lines in `packages/*/src/go/*.txt` | Typed loops and collections, FFI |
| Wasm | `("flick:rt","listGet")` (`backends/wasm/src/codegen/intrinsic.rs`) | Intrinsics |
| VM | 602 tags such as `"Prelude.Option.Some"`; `starts_with("Net.")` (`flick-vm/src/sandbox/capabilities.rs`) | Runtime values; sandbox capabilities |
| Checker | `"Fail.fail"` (`ir/lower/handle.rs:73`), class names `"Eq"`…`"Show"` (`ir/lower/derived.rs:117`), services ending in `Server`/`Database`/`Db` (`project/target_preflight/gated.rs`), `HOST_SERVICES` (`types/lang.rs:229`), effect-bridge shapes (`types/ffi/bridge_shape.rs:129-144`) | Handlers, derives, `FLICK-E020`, entry validation, Effect bridge |
| FFI trust | any `from "flick:…"` (`types/ffi/ownership.rs:136`, `value_abi.rs:55`) | Ownership and value ABI |
| Formal | `MODULES = ["Prelude","Seq","Option","Result","List"]` filtering the global builtins (`flick-model/src/translate/lean.rs:47`) | `PreludeSchemes.lean` |

A project module shadows a builtin of the same name (`build/go.rs:102`). The
JS fast paths, the perceus templates and the checker matches above do not
check identity, so a user module named `List` or `HashMap` can reach them
(inferred from the shadowing rule, not reproduced). `ReviewedPrimitives`
(`backends/js/src/component/optimize.rs:56-65`) and Go's
`own_module(..).is_none()` guards are the exceptions.

Lookups that panic when a role is absent: `types/lang.rs:164`, and roles
declared outside core that are looked up unconditionally — `Lang::Generic`
(`types/classes/generic.rs:76`, from `std:Generic`) and `Lang::Provided`
(`types/regions/provided.rs:434`, from `std:Fiber`).

## Target structure

| Package | Identity | Holds | Visible as |
| - | - | - | - |
| Language | reserved, compiler-embedded | `Prelude`, the public kernel modules (`Instances`, `Row`, `Symbol`, `Services`, `Errors`, `Record`, `Enum`, `TypeEq`, `Numeric`, `CallSite`, `Fail`, `FuncRef`, `Flick.Defect`, `Flick.Debug`, and `Fiber`, `Scope`, `Layer`, `Exit` whole) and internal hook modules | `Prelude` unqualified in every module; the kernel modules by qualifier, without `import` |
| `std` | `std`, official source | the library, `Std.Prelude` and the moved core modules | `Std.Prelude` imported implicitly; the rest by `import` |
| Optional | `stream`, `process`, `ui`, `http`, `rpc`, `observability`, `cli`, `js` | as today | by `import`; each declares its own `[dependencies]` |

Module paths stay unique within a graph. A user module `List` next to a
declared `std` is a duplicate-module error instead of shadowing. Without
`std`, a user module `List` is ordinary and cannot match a std role, because
roles bind to package identity.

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
- `Std.Prelude` exposes names and module qualifiers. Module re-export in
  `exposing` is an additive syntax form (`exposing (module List)` is a parse
  error today), so it is allowed after the freeze of #944. It still needs the
  parser, formatter, editor grammars and English/Russian documentation (#1753).
- Any other module of an official package is reached by qualifier only
  through an `import` of it or a module an import exposes as `module M`;
  otherwise `FLICK-R022` with the fix that adds the import. Code that a
  `deriving` or a block plugin generates names the modules of its package by
  path without an import, as a macro's absolute paths do, and a signature a
  fix writes imports the modules it names.
- Instances travel through imports as for ordinary packages today. Language
  instances are global. A `Std.Prelude` import makes std's instances for its
  prelude modules visible.

## Versioning and hosts

- `packages/std/flick.toml` adds the roles ABI next to `flick = ">=x, <y"`.
  The compiler rejects a mismatch before checking.
- The release archive seeds the store with the matching `std`, so `flick new`
  and the host graph work offline. `flick new` writes `std` into the manifest.
- Cache keys hash each project's resolved graph (package identities and
  interface digests) instead of one implicit set (#1753). The playground and
  REPL take the host graph or the project's graph (#1759).

## Migration and diagnostics

The cutover is one release (#1760). `flick upgrade` adds the dependency,
writes `import` for modules outside `Std.Prelude`, and moves Prelude names it
knows.

Diagnostics must tell a missing package from a missing name:

- A name or module that exists in a package the project does not declare:
  a new resolve code with a safe manifest fix. The compiler keeps a static
  table of moved names for this message during the release that cuts over.
- A module of a declared package used without `import`: an error with a safe
  fix that adds the import.
- `FLICK-T001` stays for names that exist nowhere in the graph.
- An untrusted role: `FLICK-R016` with the trust note. A roles ABI mismatch:
  a project code.

#1753 allocates the codes; check `codes.rs` on `origin/main` first, since
parallel work takes the same next code.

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

Both programs run on the VM, JS and Go. `prelude-only` also runs, and
`prelude-only-escape` is rejected with `FLICK-G002`, with every implicit
package empty (`FLICK_STD_PATH` naming an empty tree), which is what a project
without dependencies gets after the cutover.

## Open questions

| Question | Issue |
| - | - |
| The manifest spelling of development trust | #1756 |
| The `exposing (module M)` form, or a manifest list, for `Std.Prelude`'s qualifiers | #1753 |
| UI roles: bound to `ui` by #1756; delete them, or keep them with #474 | #474 |
| Signatures or content identity (#1483) instead of source-based trust | after the epic |
| Optimizer rewrite rules checked by the model, for third-party libraries | after the epic |
