---
title: Upgrading to 0.5
description: What changed since Flick 0.1.0, and how to update a project.
---

For a 0.4 project, see [Changes in 0.5](#changes-in-05).

For a 0.3 project, first update any existing official package pins in
`flick.toml` and the Flick runtime dependencies in `package.json` to
`0.5.0`. Run `flick migrate explicit-std` to preview the
[missing dependencies and imports](#explicit-std-dependencies-and-imports).
Apply the changes with `flick migrate explicit-std --write`, then run
`flick install` and `flick check --fix`. The migration preserves existing pins.
Continue with the changes in 0.5.

This guide also covers earlier releases back to 0.1.0.

## Migrating to Void packages on the development branch

These changes postdate `std-v0.5.0`. Build the compiler, backends, packages
and Effect adapter from the same revision. Set `FLICK_STD_PATH="$PWD/packages/std"`
at the repository root. External applications using the published tag need
the next coordinated release to adopt these providers.

In `[dependencies]`, replace `rpc` with `void-rpc`. Declare `void-http` for
HTTP servers, routing, `HttpApi` or `Runner.Cloudflare`. Shared types and
the HTTP client stay in `http`. Add `void-browser` for browser entries,
including when `target = "client"` selects `Runner.Browser` by default.
Keep the same Flick imports. Run `flick install` and `flick check` to
refresh dependencies and check the project.

## Changes in 0.5

### Update a 0.4 project

1. Set the official packages in `flick.toml` and the Flick runtime
   dependencies in `package.json` to `0.5.0`. If a package of your own
   declares `flick = ">=0.4, <0.5"`, raise the range too, or the compiler
   refuses it with [`FLICK-P033`](../../reference/errors/flick-p033/).
2. Run the commands below in the project. `migrate` prints its plan when you
   leave out `--write`.

```sh
flick update
flick migrate unified-effects --write
flick check --fix
flick fmt
```

`flick install` keeps the backend that `flick.lock` pins, and a backend of 0.4
does not read the new IR: the build stops with
[`FLICK-P013`](../../reference/errors/flick-p013/) `incompatible IR version`.
`flick update` moves the pin.

| Change | Automatic | What you see |
| - | - | - |
| [Effects name allocation, state and I/O](#effects-name-allocation-state-and-io) | mostly: `flick migrate unified-effects --write` | `FLICK-E001`, `FLICK-E002`, `FLICK-F001` |
| [`ui` and `component` are imported](#ui-and-component-are-imported) | no | `FLICK-T001`, `FLICK-S007`, `FLICK-R011`, `FLICK-R022` |
| [Cells stay with their fiber](#cells-stay-with-their-fiber) | no | `FLICK-T120`, `FLICK-T121`, `FLICK-T117`, `FLICK-G001` |
| [Nested `provide` is one list](#nested-provide-is-one-list) | yes: `flick check --fix` | `FLICK-T141` |
| [Record fields are punned](#record-fields-are-punned) | yes: `flick fmt` | `flick fmt --check` fails |
| [Plugins, backends and libraries are rebuilt](#plugins-backends-and-libraries-are-rebuilt) | no | `FLICK-P010`, `FLICK-P013`, `FLICK-P035` |

### Effects name allocation, state and I/O

`->{}` now means the same as `->`: a function that does nothing but return.
Making a `Ref` needs `Alloc`, reading or writing one needs `State`, and a call
to the host needs `IO` or a service of its own.

```flick fail E002
import Ref

counter : Unit ->{} Ref Int
let counter () = Ref.make 0
```

```flick
import Ref

counter : Unit ->{Alloc} Ref Int
let counter () = Ref.make 0

next : Ref Int ->{State} Int
let next = Ref.modify _ (_1, _1 + 1)
```

A `foreign` without `pure` calls the host, so its row may not be empty:

```flick fail F001
now_ms : Unit ->{} Float
foreign now_ms from "./clock.mjs" "nowMs"
```

Write `->{IO}`, as the migration does, or `foreign pure` if the function only
computes its result.

The migration edits the signatures of functions. It lists what it leaves to
you under `remaining manual items`: a function in a record or a service gets
its effects from the declared field, so change the field. In the `fullstack`
template that is the service `Store`:

```flick
service Store =
  all : Unit ->{State} List String
  add : String ->{State} Unit
```

One function now takes pure and effectful callbacks, so `List.map` replaces
`List.map_effect`, and so on for the other `*_effect` names. The old names
still work.

### `ui` and `component` are imported

The package `ui` now brings its own syntax. Name the type and the blocks a
module uses:

| 0.4 | 0.5 |
| - | - |
| `import Ui`, or no import | `import Ui exposing (Ui, plugin ui, plugin component)` |

```flick fail S007 T001
greeting : String -> Ui
let greeting name = ui { text name }
```

```flick
import Ui exposing (Ui, plugin ui)

greeting : String -> Ui
let greeting name = ui { text name }
```

Without `plugin component` the parser does not know the block, so the first
error is often `FLICK-S007: expected a declaration, found component`. The
diagnostics of `ui` blocks are named `ui/U0…` instead of `std/U0…`.

### Cells stay with their fiber

A `Ref`, a `Local` and a mutable record belong to the fiber that made them. A
child fiber may not capture one, and neither may code typed `(A -> B)^{}`:

```flick fail T120
import Fiber
import Ref

run : Unit ->{Async, State, Alloc} Unit
let run () =
  let cell = Ref.make 0
  scope s {
    let child = Fiber.spawn s (fun _ -> ()) (task { Ref.set cell 1 })
    Fiber.join child
  }
```

Use a cell that is made for sharing:

```flick
import Fiber
import SynchronizedRef

run : Unit ->{Async, State, Alloc} Unit
let run () =
  let cell = SynchronizedRef.make 0
  scope s {
    let child = Fiber.spawn s (fun _ -> ()) (task { SynchronizedRef.set 1 cell })
    Fiber.join child
  }
```

Generic code does not know whether its argument is a cell. If it hands the
argument to a fiber, ask for `Send`; `a^{}` in the signature is not enough:

```flick fail T120
import Fiber

later : Fiber.Owner s -> a ->{Async, Scope s} Unit
let later s x =
  let _ = Fiber.spawn s (fun _ -> ()) (task { ignore x })
  ()
```

```flick
import Fiber

later : Send a => Fiber.Owner s -> a ->{Async, Scope s} Unit
let later s x =
  let _ = Fiber.spawn s (fun _ -> ()) (task { ignore x })
  ()
```

A function field of an `Owned` record is written `(A -> B)^{}`
([`FLICK-T117`](../../reference/errors/flick-t117/)). See
[ownership](../../reference/ownership/) for what each type may cross.

### Nested `provide` is one list

```flick fail T141
service Log =
  write : String -> Unit

service Clock =
  now : Unit -> Int

run : Log.Impl -> Clock.Impl -> Int
let run log clock =
  provide Log log {
    provide Clock clock { Clock.now () }
  }
```

`flick check --fix` writes one list, which runs the same:

```flick
service Log =
  write : String -> Unit

service Clock =
  now : Unit -> Int

run : Log.Impl -> Clock.Impl -> Int
let run log clock = provide Log log, Clock clock { Clock.now () }
```

To keep nested blocks, set `provider-lists = "off"` under
`[lint]`.

### Record fields are punned

`flick fmt` writes `{ title }` for `{ title = title }`. Run it once, or
`flick fmt --check` fails in CI.

### Plugins, backends and libraries are rebuilt

| Format | 0.4 | 0.5 | Refused with |
| - | - | - | - |
| Portable IR | `0.28.0` | `0.35.0` | `FLICK-P013` |
| `.iface` schema | 53 | 59 | `FLICK-P010` |
| `flick:plugin` | `0.6.0` | `0.7.0` | `FLICK-P035` |
| `flick:vm-plugin` | `0.1.0` | `0.2.0` | `FLICK-P035` |

Rebuild your own components and published libraries with the new compiler and
update their pins. `flick.lock` also records the VM plugin of a path
dependency, so `flick install --locked` fails until `flick install` has run
once.

## Changes in 0.4

Flick now rejects `let assert` by default, including in standalone files
([`FLICK-T027`](../../reference/errors/flick-t027/)). Use `let … else` or
`match` for expected cases. For example, return `List.head stops` with the
result type `Option String` when the route can be empty. The compiler no
longer suggests inserting `let assert`, even if you set `no-let-assert = false`
under `[lint]` in `flick.toml` to keep internal assertions. To review potential
defects, run `flick inspect App.Trip --emit defects` with your module name.

Four functions now group related parameters into records. Use the argument order below and update the compiler, packages and runtimes together.

| Function | New call |
| - | - |
| `Cli.flag` | `Cli.flag label { aliases = names; help = text } multi spec` |
| `Http.ClientRequest.make_with` | `Http.ClientRequest.make_with method url { urlParams = params; hash = hash; headers = headers; body = body }` |
| `Crypto.pbkdf2` | `Crypto.pbkdf2 { algorithm = alg; iterations = rounds; length = len } salt password` |
| `Route.path` | `Route.path constructor { path = path; segments = segments; query = query; optional = optional }` |

In the SDK, pass a `BindingSpec` after the source span to `Plugin.Quote.binding` and a `BodyScope` before the fold function and initial value to `Plugin.Ir.fold_bodies`. Migrate [plugin hooks](../../reference/plugins/) to request records and regenerate the entry module. The WIT contract is unchanged. The linter now warns at the fifth parameter by default. Give the `derive` export a [limit by qualified name](../../reference/project/).

A GADT constructor may now hold a quantified constraint, and a premise of a
quantified constraint may itself be quantified once
([classes](../../reference/classes/)), so a carrier class that only held
`forall a. Eq a => Eq (f a)` is no longer needed. Evidence a matched value
holds is never merged with other evidence: a branch on a constructor that
holds a plain constraint with a quantified superclass, in a function whose
signature assumes the same quantified constraint, now reports
[`FLICK-T115`](../../reference/errors/flick-t115/); drop the assumption from
the signature. `flick check --fix` rewrites a nested
`forall a. P => forall b. Q => H` to `forall a b. (P, Q) => H`.

Flick 0.4 uses portable IR `0.28.0` and `.iface` schema 53. Both carry
`@inline` hints on functions. Rebuild backend components, IR plugins and
published libraries with this compiler, then update their pins.

## How to upgrade

Build the compiler from a checkout of `main` (see
[Getting started](../../start/getting-started/#from-source)); it takes the
`std` of the same checkout (see [the next section](#std-comes-from-a-package)).
Then run in the project:

```sh
flick install
flick check --fix
```

`flick check --fix` applies the safe fixes: it rewrites `schema T` and
removes the imports of plugin heads every module has, along with the other
fixes it always applies. It reports what is left, and the sections below say what each
change needs.

| Change | `flick check --fix` | What you see |
| - | - | - |
| [Record updates use spread](#record-updates-use-spread) | no: rewrite the expression | `FLICK-S007` |
| [`std` comes from a package](#std-comes-from-a-package) | no: run `flick install` | `FLICK-P034` |
| [`schema T` is `T.schema`](#schema-t-is-tschema) | yes | `FLICK-T001` |
| [Blocks of `std` need no import](#blocks-of-std-need-no-import) | yes | `FLICK-R012` |
| [Diagnostic codes under `std/`](#diagnostic-codes-under-std) | no | new codes |
| [`deriving HttpApi` is stricter](#deriving-httpapi-is-stricter) | no | `std/D011`, `FLICK-C001` |
| [SQL queries are stricter](#sql-queries-are-stricter) | no | `std/Q010`, `FLICK-T003` |
| [What may suspend says `Async`](#what-may-suspend-says-async) | yes: `--only E002,F001,T003` | `FLICK-E002`, `FLICK-F001`, `FLICK-T003` |
| [Libraries are compiled from sources](#libraries-are-compiled-from-sources) | no | `FLICK-R003` |
| [A `tail` arm may not suspend](#a-tail-arm-may-not-suspend) | no | `FLICK-E018` |
| [`Scope.current` is not exposed](#scopecurrent-is-not-exposed) | no | `FLICK-T001` |
| [Work a region keeps holds no `control` effect](#work-a-region-keeps-holds-no-control-effect) | no | `FLICK-E017` |
| [The IR has no `Try`, `Provide`, `Scope` or `Operation`](#the-ir-has-no-try-provide-scope-or-operation) | no | — |
| [The IR carries lexical owner evidence](#the-ir-carries-lexical-owner-evidence) | no | — |
| [Instances belong to one package](#instances-belong-to-one-package) | no | `FLICK-C006` |
| [Plugins reach only what is granted](#plugins-reach-only-what-is-granted) | no | `FLICK-P038`, `FLICK-P039` |
| [`LogLevel` is an enum](#loglevel-is-an-enum) | no | `FLICK-T001` |
| [Plugins follow the compiler's interface](#plugins-follow-the-compilers-interface) | no | — |
| [`CallSite` replaces the `_at` writes](#callsite-replaces-the-_at-writes) | no | `FLICK-T001` |
| [Regions are checked by use](#regions-are-checked-by-use) | no | `FLICK-G002`, `FLICK-G003` |
| [Rust 1.100 builds the compiler](#rust-1100-builds-the-compiler) | no | — |
| [`mut` is a keyword](#mut-is-a-keyword) | no | `FLICK-S007`, `FLICK-S016` |
| [Children in `ui` stand one by one](#children-in-ui-stand-one-by-one) | yes: `--only T073` | `FLICK-T073`, `FLICK-T003` |
| [`refined type` is a declaration of std's plugin](#refined-type-is-a-declaration-of-stds-plugin) | no | `FLICK-P036`, `FLICK-R005` |
| [Braces after `then` and `else` hold statements](#braces-after-then-and-else-hold-statements) | yes: `--only T074` | `FLICK-T074` |
| [No build without a runtime](#no-build-without-a-runtime) | no | `FLICK-P005` |
| [A provided instance leaves the body no other](#a-provided-instance-leaves-the-body-no-other) | no | `FLICK-E019` |
| [Backends find the built-in types by lang item](#backends-find-the-built-in-types-by-lang-item) | no | `FLICK-S014` |
| [`Detached` forbids `abort`; `lazy` uses `NoControl`](#detached-forbids-abort-lazy-uses-nocontrol) | no | `FLICK-E017`, `FLICK-F002` |
| [Backend options move to `--target` and `[target.<name>]`](#backend-options-move-to---target-and-targetname) | no | `FLICK-P057`, `FLICK-P058`, `FLICK-P059` |
| [Target dependencies move to `[target.<name>.dependencies]` and backends own package managers](#target-dependencies-move-to-targetnamedependencies-and-backends-own-package-managers) | no | `FLICK-P051`, `FLICK-P057`, `FLICK-P063` |
| [The IR carries full layout types (`0.14.0`)](#the-ir-carries-full-layout-types-0140) | no | — |
| [Backends declare foreign adapter metadata (`0.15.0`)](#backends-declare-foreign-adapter-metadata-0150) | no | `FLICK-S011`, `FLICK-S014` |
| [Fixed-width numeric types in IR `0.16.0`](#fixed-width-numeric-types-in-ir-0160) | no | — |
| [Inline foreign bindings and module preambles (`0.17.0`)](#inline-foreign-bindings-and-module-preambles-0170) | no | `FLICK-F011` |
| [Versioned backend value ABI tables](#versioned-backend-value-abi-tables) | no | `FLICK-F013`, `FLICK-F014` |
| [`FuncRef` and callback retention in IR `0.18.0`](#funcref-and-callback-retention-in-ir-0180) | no | `FLICK-F015`, `FLICK-F013` |
| [Host exports and library build artifacts (`0.19.0`)](#host-exports-and-library-build-artifacts-0190) | no | `FLICK-F004`, `FLICK-P012`, `FLICK-S014` |
| [Plugin protocol `0.5.0`](#plugin-protocol-050) | no | `FLICK-P035`, `FLICK-P036`, `FLICK-P044` |
| [The kernel's defects](#the-kernels-defects) | no | — |
| [`Math.log` in the kernel, and an exact `Float.next_pow2`](#mathlog-in-the-kernel-and-an-exact-floatnext_pow2) | no | — |
| [Hot-swap compatibility and declared state-cell migrations (formal model)](#hot-swap-compatibility-and-declared-state-cell-migrations-formal-model) | no | — |
| [VM Tier 1 runs std and CLI intrinsics](#vm-tier-1-runs-std-and-cli-intrinsics) | no | — |
| [`flick-vm` `native-host` feature gate and `wasm32` runtime](#flick-vm-native-host-feature-gate-and-wasm32-runtime) | no | — |
| [Live VM hot swap and atomic typed state migrations](#live-vm-hot-swap-and-atomic-typed-state-migrations) | no | — |
| [VM Tier 1 is the default for `--target vm`](#vm-tier-1-is-the-default-for---target-vm) | no | — |
| [VM Tier 2 compiles integer loops through Cranelift](#vm-tier-2-compiles-integer-loops-through-cranelift) | no | — |
| [VM Tier 2 compiles pure regions through Cranelift](#vm-tier-2-compiles-pure-regions-through-cranelift) | no | — |
| [Plugin protocol `0.6.0`: extensible `@attributes`](#plugin-protocol-060-extensible-attributes) | no | `FLICK-P035`, `FLICK-P036`, `FLICK-P044`, `FLICK-S014` |
| [`String.capitalize` and `String.uncapitalize` case the first code point](#stringcapitalize-and-stringuncapitalize-case-the-first-code-point) | no | — |
| [Standalone VM runtime (`flick-vm`) and `--exe` executables](#standalone-vm-runtime-flick-vm-and---exe-executables) | no | `FLICK-P012`, `FLICK-P013`, `FLICK-P058` |
| [Attach an authenticated REPL to a running VM process](#attach-an-authenticated-repl-to-a-running-vm-process) | no | — |
| [The VM serves HTTP from worker threads](#the-vm-serves-http-from-worker-threads) | no | `FLICK-P012` |
| [Plugins extend the VM](#plugins-extend-the-vm) | no | `FLICK-P012` |
| [The VM debugger stops on breakpoints and failures](#the-vm-debugger-stops-on-breakpoints-and-failures) | no | — |
| [Breakpoints and stepping in the REPL](#breakpoints-and-stepping-in-the-repl) | no | — |
| [VM Tier 1 runs six preparation-time bytecode optimizations](#vm-tier-1-runs-six-preparation-time-bytecode-optimizations) | no | — |
| [Standalone `flick-vm run --stats-json` and VM performance budgets](#standalone-flick-vm-run---stats-json-and-vm-performance-budgets) | no | — |
| [Embed `flick-vm` in Rust and C applications](#embed-flick-vm-in-rust-and-c-applications) | no | — |
| [Browser VM instantiates Tier-2 native regions via WebAssembly](#browser-vm-instantiates-tier-2-native-regions-via-webassembly) | no | — |
| [Warm `.fvm` images on VM tiers 1 and 2 and `:image save` over `--attach`](#warm-fvm-images-on-vm-tiers-1-and-2-and-image-save-over---attach) | no | — |
| [The VM tiers are Reference and the Engine](#the-vm-tiers-are-reference-and-the-engine) | no: rename the tier | `FLICK-P058` |
| [Explicit `std` dependencies and imports](#explicit-std-dependencies-and-imports) | yes: `flick migrate explicit-std --write` | `FLICK-R021`, `FLICK-R022`, `FLICK-R016`, `FLICK-P033`, `FLICK-P043`, `FLICK-P068` |
| [Plugin protocol `0.7.0`: full AST arena nodes and `TargetFacts` projection](#plugin-protocol-070-full-ast-arena-nodes-and-targetfacts-projection) | no | `FLICK-P035`, `FLICK-P036`, `FLICK-P044` |

`flick check --fix page.md` rewrites the `flick` code blocks of a Markdown
page, each checked on its own.

## Functions are written in their shortest form

`_1`, `_2`, … are numbered placeholders now, never names, and sections,
`(+)`, `(10 /)`, `(_.price * 0.9)` and `(_2 - _1)`, stand for the functions
they spell. Two steps update a project, each on its own:

1. **Names spelled `_1`.** `flick migrate numbered-placeholders --write`
   renames each to a fresh name, such as `legacy_1`, with its uses; an
   exposed one is reported for its dependents instead. This changes no
   meaning, only names.
2. **Style.** `[lint] short-functions = "require"` is the default, so
   `flick check` reports a `fun` a shorter form spells (`FLICK-T097`), and
   `flick fmt` (or `flick check --fix`) writes that form. Set
   `short-functions = "warn"` or `"off"` to migrate later; mark a fenced
   example kept long on purpose ```` ```flick keep ````.

The shorter form keeps types, effects, captures and the order of
evaluation: a section's arguments run once, when it is called, as the
`fun`'s did. See [Sections](../../tour/sections/) and the
[syntax reference](../../reference/syntax/).

## Record updates use spread

This change uses portable IR `0.20.0` and `.iface` version 35. Rebuild backend
components, plugins and cached interfaces together with the compiler.

Replace the old `{ record with field = value }` form with
`{ ...record; field = value }`. The old form is no longer accepted, and
`flick check --fix` does not rewrite it.

Spread can add fields, change field types, and combine several records:
`{ ...defaults; enabled = true; ...overrides }`. Later entries win. Every
entry is evaluated once from left to right, including overwritten values.
Two explicitly written fields with the same name remain an error.

Existing signatures still enforce exact record shapes. A function declared
to return `User` cannot return a new field or a different field type unless
its result type changes too. See [Records and instances](../../spec/03b-records-and-instances/).

## `std` comes from a package

> For the subsequent cutover requiring explicit `[dependencies]` and explicit module imports outside `Std.Prelude`, see [Explicit `std` dependencies and imports](#explicit-std-dependencies-and-imports).

In 0.1.0 `std` was built into the compiler. Now the compiler holds only the
core modules, and `std` is a package. A project that does not name `std` in
`[dependencies]` depends on the `std-v<version>` tag of its compiler's
release, which `flick install` fetches and pins in `flick.lock`. Commit
`flick.lock`. Until `flick install` has run, every command that checks
modules stops:

```text
error[FLICK-P034]: `std` from `git+https://github.com/bondiano/flick-lang?tag=std-v0.1.0&subdir=packages/std` is not installed: run `flick install`
```

A compiler built from a checkout takes the `std` of that checkout instead,
while the checkout stays where it was built, so it needs no `flick install`
for `std`. A `std` written for another compiler stops every command with
`FLICK-P043`, which names the module that does not check. Then name the `std`
of the compiler's own source:

```toml
[dependencies]
std = { path = "../flick-lang/packages/std" }
```

The standard library uses several [implicit source packages](../../reference/project/#flick-dependencies).
Run `flick install` again and commit the updated `flick.lock`, so fetched
packages are pinned together. Then
`flick install --locked --offline` uses the installed set. Public module names
and the logical `std` plugin remain the same, including its diagnostic codes.
A project that uses only RT-supported bindings still needs no adapter; a mixed
project keeps the adapter version and runtime ABI its manifest requires.

For a local override, set `FLICK_STD_PATH` to `packages/std` of a complete
checkout, keeping the other implicit packages beside it with their own
`src/modules.txt`. A copied `std` directory alone no longer provides the whole
standard library. Alternatively, add a path entry like the one above for each
package you override; unspecified packages retain their release source.

## `schema T` is `T.schema`

A type's witness is its companion `T.schema`, and `schema` is no keyword
any more. In 0.1:

```flick fail T001
type alias Profile = { email : String }
  deriving Schema

profile_schema : Schema Profile
let profile_schema = schema Profile
```

Now `schema Profile` is a call of an unknown `schema`, `FLICK-T001`, and its
fix writes `Profile.schema`:

```flick
type alias Profile = { email : String }
  deriving Schema

profile_schema : Schema Profile
let profile_schema = Profile.schema
```

`flick check --fix` rewrites it.

## Blocks of `std` need no import

`cli`, `codec`, `server fn` and `sql` blocks (queries, `sql table` and
`sql migration`) are the plugin of `std` now, and every module has their
heads: a block needs no import, as in 0.1.

```flick
type alias Profile = { email : String; nickname : Option String }
  deriving Schema

profile_json : PureCodec Json Profile
let profile_json =
  codec Profile.schema {
    email = field "email_address" String.json;
    nickname = field "nickname" (option_as_null String.json);
  }
```

An import of such a head, `import Codec exposing (plugin codec)`, is
`FLICK-R012`, and `flick check --fix` removes it. Only a block without
`{`, such as `cli Main`, still needs the import. Another plugin may not give
these heads: its import of one is `FLICK-P044`.

`cli`, `codec`, `server` and `fn` are no keywords any more: they start a
block before `{` or at the start of a declaration, as `server fn` and
`sql table`, and are ordinary names elsewhere. `plugin` is a keyword only in
the exposed items of an import.

## Diagnostic codes under `std/`

A plugin reports under codes of its own, shown under its package. The rules
of the blocks and derives that moved keep their meaning under new codes:

| 0.1 | Now | What it reports |
| - | - | - |
| `FLICK-L001` … `FLICK-L007` | `std/L001` … `std/L007` | the rules of a `cli` block |
| `FLICK-S007` in a `cli` block | `std/L009` | a malformed clause |
| `FLICK-C013` of `deriving Cli.Value` | `std/L010` | a type `Cli.Value` cannot derive |
| `FLICK-D001`, `FLICK-D009`, `FLICK-D010` of `deriving` | `std/D001`, `std/D009`, `std/D010` | a type `Schema`, `Url` or `Form` cannot derive, on the class in `deriving` |
| `FLICK-D002` … `FLICK-D005`, `FLICK-D007` | `std/D002` … `std/D005`, `std/D007` | the rules of a `codec` block |
| a type mismatch in a `codec` block | `std/D012` | a field whose codec decodes another type than the record's |
| `FLICK-D011` | `std/D011` | a record that `deriving HttpApi` cannot read as endpoints |
| `FLICK-E010` | `std/E010` | the shape of a `server fn`; `server name` of a value that is no `server fn` stays `FLICK-E010` |
| `FLICK-Q001`, `FLICK-Q010` in a `sql table` | `std/Q001`, `std/Q010` | a column given twice, a SQL type or attribute the dialect does not know |
| `FLICK-Q011` | `std/Q011` | a column of another type than its SQL type's, without `via` |
| `FLICK-Q010`, `FLICK-Q013` in a `sql migration` | `std/Q010`, `std/Q013` | a statement outside the DDL the migrations hold, one that does not apply to the schema before it |
| `FLICK-Q001` … `FLICK-Q010` in a query | `std/Q001` … `std/Q010` | the rules of `sql { … }`, with the same texts |
| `FLICK-Q012` | `FLICK-C001` | a value whose type has no SQL form: no instance of `Sql.Param` for it |
| a mismatched capture beside a base column, `sum` or `avg` of a column with a codec | `FLICK-C001` | no instance of `Sql.Param` or `Sql.Numeric` for the type |
| `FLICK-E012`, `FLICK-L008` | — | retired: every build has the plugin of `std` |

`flick explain std/D001` explains a new code, and `flick explain FLICK-L001`
says the old one is retired and names `std/L001`. Update the scripts and CI
filters that match the old codes; the code itself needs no change.

## `deriving HttpApi` is stricter

The plugin of `std` derives the same endpoints, routes and documents, with
three differences:

- A value named after a type in its module, `credentials` for
  `Credentials`, is the codec of a part or a success only when it is a
  `PureCodec Json` of that type. Otherwise the JSON codec of the type's
  schema is used, and without one the part is `std/D011`.
- The check of a group of `Authed` and `MaybeAuthed` endpoints gets only the
  request's headers, `HttpApi.Request Unit Unit Credentials Unit`.
- An error without a `Problem` instance, and a path whose `:name`
  parameters are not the fields of its `path` part, are `FLICK-C001`
  (they were `FLICK-D011`).

These need a manual change.

## SQL queries are stricter

The plugin of `std` writes the same SQL text, with three differences:

- `from x in T` reads a table by its name only: a `sql table` or a table of
  migrations, qualified or not. Any other expression after `in` is
  `std/Q010`; name the table itself.
- Beside a column with a codec, a capture has the column's own type, never
  an `Option` of it (`FLICK-T003`). Test for `None` in Flick and build the
  query without the filter there.
- An `Option` of a capture reaches the row only when the capture is
  selected itself, as in `select { tag = $tag }`. Elsewhere it makes no
  field of the row an `Option`, and code that matched on one is
  `FLICK-T003`.

These need a manual change.

## What may suspend says `Async`

A function that waits for time, input or output or another fiber has the
effect `Async` in its row ([Effects](../../reference/effects/#what-may-suspend-async)).
In `std` the functions that wait have it: `Effect.sleep`, `Fiber.join`,
`Queue.take`, the operations of `Database`, `FileSystem` and `Terminal`,
`Http.Client`, the servers and clients of `Http`, `Rpc` and `HttpApi`. The
tasks of actions, events, atoms and tests take it, `Test.suite` takes a
layer that may need it, and the `main` of a runner may have it.

A `foreign` takes no `sync` or `async` word any more: without a mode word
its signature tells, and a row with `Async` is a promise.

```sh
flick check --fix --only E002,F001,T003
```

removes those words and gives the row of each `foreign async` its `Async`,
then adds `Async` to the rows that call what waits, pass after pass up to
`main`, and to the types written with such a
row, as `Cli.Command {Async, File.FileSystem} {AppError}`. It changes
nothing else. One case needs a hand: a function given rows of both kinds in
a position no subtyping reaches, as `Channel.Channel none …` given a channel
of a queue, takes a row variable instead: `Channel.Channel r e … ->{r; e} …`.

## Libraries are compiled from sources

In 0.1.0 an npm package gave its Flick modules as compiled interfaces:

```json
{ "name": "@acme/text", "flick": { "iface-dir": "iface" } }
```

Now a project compiles every Flick library from its sources, and
`iface-dir` is not read: an import of the package's modules is
`FLICK-R003`, unknown module. The package ships its sources instead:

```json
{ "name": "@acme/text", "flick": { "source-dir": "src" } }
```

or it becomes a Flick library that the project names in `[dependencies]`
by path, git tag or tarball (see
[Flick dependencies](../../reference/project/#flick-dependencies)).
`flick pack` of a library now writes a tarball of its sources and needs
`[package]` with `name` and `version` (`FLICK-P032` without them); an app
still packs an npm package with its runners. This is a change for the
library's author.

## A `tail` arm may not suspend

A `tail` arm runs on the stack of the caller, which may be Sync, so nothing it
calls may suspend. A call in it that needs `Async`, an effect with a `control`
operation or a row variable is now `FLICK-E018`:

```flick fail E018
# effect Ask =
#   ask : Unit ->{} Int
#
# pause : Unit ->{Async} Unit
# foreign pause from "./pause.mjs" "pause"
#   arity 0
#
waits : (Unit ->{Ask; none} Int) ->{Async; none} Int
let waits body =
  try body () with
  | Ask.ask () ->
    pause ()
    1
```

Declare what the arm needs in the row of the operation, as below, or make the
operation `control`. A handler inside the arm may catch such an effect too.

```flick
# pause : Unit ->{Async} Unit
# foreign pause from "./pause.mjs" "pause"
#   arity 0
#
effect Ask =
  ask : Unit ->{Async} Int

waits : (Unit ->{Ask, Async; none} Int) ->{Async; none} Int
let waits body =
  try body () with
  | Ask.ask () ->
    pause ()
    1
```

`flick check --fix` does not rewrite it: the operation and its callers change
together.

## `Scope.current` is not exposed

`Scope.current` gave the owner around under any region, so work could stay under
an owner longer than the region the type of that owner names, and a child could
use a resource after its release. It is the compiler's now, and a call is
`FLICK-T001`. Take the owner from `scope s { … }`, or as a parameter of type
`Fiber.Owner s`.

## Work a region keeps holds no `control` effect

`Scope.add_finalizer`, `Resource.acquire_release`, the listeners and the servers
now need `Detached r`, as `Fiber.spawn` does. A finalizer that performed a
`control` operation stopped there without an error once a handler let the body
go. It is `FLICK-E017` now: handle the effect inside the work. A function that
passes on a row variable names `Detached r` in its signature, and `flick check
--fix` does not add it.

## The IR has no `Try`, `Provide`, `Scope` or `Operation`

A reader of `flick build --emit-ir` meets a new version, `0.7.0`. A `try` with
arms only for errors is a `Handle`, `provide layer { body }` is a call of
`Layer.run`, `scope s { body }` is a call of `Scope.run`, and an operation is
`Perform { effect, op }`. A `let mut` variable is a `Stmt::Var`, its assignment
a `Stmt::Assign` and a read of it an `ExprKind::Var`. Sequential loops use
`ControlLoop`; `LoopExit` records the target and the optional break value.
Source code does not change.

## `mut` is a keyword

`let mut name = value` declares a variable of a function, which `name = value`
assigns (see [Variables](../../reference/bindings/#variables)). The word `mut`
is a keyword now: a parameter, a value or a record field named `mut` is
`FLICK-S007`, or `FLICK-S016` for `let mut = …`; rename it. After a dot,
`r.mut` is still a name.

`break` and `continue` are also reserved for local loop control; rename bare
bindings with these names. `loop` and `while` are contextual words, so existing
names such as `Loop.loop` and `Schedule.while` keep working.

## Children in `ui` stand one by one

Inside `ui { … }` the children of an element are no longer a list literal:
each is an argument of the call, on its line or on a line of its own under
it (see [Elements](../../reference/ui/)).

```flick
# import Ui exposing (Ui, plugin ui)
# view : Float -> Ui
# let view n = ui {
#   let shown = show n
// before: div { class_name = "counter" } [heading [text shown], spacer []]
  div { class_name = "counter" }
    heading (text shown)
    div { class_name = "spacer" }
# }
```

`flick check --fix --only T073` rewrites every list literal written the old
way. What it leaves:

- **A list among other children** (`[header] ++ rows` written as two
  arguments) is `FLICK-T003`: join the list first, or give a node for each
  item with `each rows row`.
- **A call broken over lines** inside `ui` reads each line under it as one
  argument. `View.classed "name" (text "x")` written on three lines still
  works; a line holding two arguments, `text "x"` without parentheses, is
  now one child.
- **`div props` inside `ui`** is the element with no children, not a
  function still waiting for them. Take the function outside `ui`, or write
  `fun children -> div props children`.

`ui` is no longer a reserved word: it starts a block before `{` and is a
name elsewhere. Outside `ui` nothing changes: `Ui.div props [a, b]`.

## `refined type` is a declaration of std's plugin

`refined type Port = Float where fun n -> n > 0` is written as before, and
the plugin of `std` now gives its code: the type, `Port.parse`, `Port.value`
and the predicate as `Port.check : Float -> Bool`. What changes for a
program:

- `refined` is no reserved word: a value may be named `refined`.
- `Port.check` is a name of the module. A module that declared its own
  `Port.check` beside the type has two.
- A declaration that lacks a part is `FLICK-P036` at the place it stops,
  where it was a syntax error.
- A class in the `deriving` of a refined type takes no arguments.
- A program with refined types no longer needs Effect for them: `parse`
  is code of the language, not a function of the runtime.

Built JavaScript and Go change for these declarations and nothing else;
`flick expand` shows the code.

## Braces after `then` and `else` hold statements

Braces right after `then` or `else` are a block of statements, as after `do`
and `loop`, so a branch can assign several variables:

```flick
# ordered : Int -> Int -> (Int, Int)
# let ordered a b =
#   let mut low = a
#   let mut high = b
  if low > high then {
    low = b
    high = a
  }
#   (low, high)
```

Unambiguous record spreads (`then { ...r; done = true }`) and record literals
whose labels do not name an in-scope `let mut` variable work directly without
parentheses. When a label collides with an in-scope `let mut` variable in a
record position, wrap the record in parentheses (`then ({ a = 1; b = 2 })`):
that case reports `FLICK-T074`, and `flick check --fix --only T074` adds the
parentheses.

## Instances belong to one package

A library is another package for the checker, a path dependency too. Only
the package of a class, or of the type at the head of an instance, may
declare the instance. In 0.1.0 a project could declare an instance of its
path library's class for that library's type; now that is `FLICK-C006`,
orphan instance. Move the instance into the library that owns the class or
the type, or wrap the type in one of the project's own:

```flick
# type Id = Id String
# class Label a =
#   label : a -> String
#
type LocalId = LocalId Id

instance Label LocalId =
  label : LocalId -> String
  let label = fun
    | LocalId (Id raw) -> raw
```

## Plugins reach only what is granted

Plugins are new in 0.2. A plugin of a dependency reads files, variables of
the environment and hosts over HTTP only as the project grants in
`flick.toml`:

```toml
[plugins.pairs]
fs-read = ["schema/"]
net = ["api.example.com"]
env = ["API_TOKEN"]
```

Anything else is `FLICK-P038`, naming the line to add. Answers over HTTP
are kept under `.flick/plugin-snapshots/`, which the project commits. With
`--offline`, now an option of every command, or with `CI` set, a request no
snapshot answers is `FLICK-P039`. The plugin of `std` reaches nothing
outside, so a project that uses only `std` grants nothing. See
[Reaching outside](../../reference/plugins/#reaching-outside).

## `LogLevel` is an enum

Enums are new in 0.2: `untagged type Method = Get = "GET" | Post = "POST"`
is a type whose values are their literals (see
[Code generation](../../reference/codegen/)). `LogLevel` is one, its
constructors declared from least to most severe:

| 0.1.0 | 0.2 |
| - | - |
| `LogLevel.all`, `trace`, `debug`, `info`, `warn`, `error`, `fatal` | `LogLevel.All`, `Trace`, `Debug`, `Info`, `Warn`, `Error`, `Fatal` |
| `LogLevel.none_` | `LogLevel.Off`, whose literal is `"None"` |
| `LogLevel.values` | `LogLevel.all`, in order of severity |
| `LogLevel.name level` | `LogLevel.value level` |
| `LogLevel.get_ordinal a < LogLevel.get_ordinal b` | `compare a b`, the derived `Ord` |

`show` of a level gives its constructor, `Off` where 0.1.0 printed `None`.
Each old name is `FLICK-T001`; replace it by hand.

## Plugins follow the compiler's interface

A derive of an enum gets the literals of its constructors, and a plugin's
`check` the base type of an enum; a derive knows which constructors are of
a GADT (`refined`, `constrained` of a case), and a plugin asks while it
expands whether a type is an enum (`literal-of`). Rebuild a component with
the `flick-plugin` of the compiler it runs in.

## `CallSite` replaces the `_at` writes

The core class `CallSite` gives a function the place of its use (see
[Call sites](../../reference/classes/#call-sites)). `Atom.set`, `update` and
`modify` take it themselves, so `Atom.set_at`, `update_at` and `modify_at`
are gone (`FLICK-T001`): call `Atom.set atom value`, or give your own
function `CallSite =>` to report its caller's place. A serializable atom's
key is still `Module.name`, now its `CallSite.definition`.

## Regions are checked by use

The checker asks where a value **uses** a region, not what it **holds** (see
[Regions and captures](../../reference/regions/)). A closure, a task or a
constructor may now keep a handle past the end of its `scope` while nothing it
runs uses the handle there, so programs that were `FLICK-G001` for that alone
are accepted. A closure that reads a handle after its scope is `FLICK-G002`,
where it was `FLICK-G001`. A later stage of a curried function holds nothing
of its earlier parameters; it needs live what they reach, which the checker
reads into the signature.

- **`.iface` files** of the earlier discipline are rejected: their version is
  now 12. Rebuild the libraries.
- **A component** may use its instance's region in its setup again: `Setup s`
  keeps `s` live. Work that `Ui.on_mount` and `Ui.watch` start must use only
  what outlives the instance (`FLICK-G003`); `Lifecycle` now names the
  instance's region, `Lifecycle s`.
- **A handler a program installs** for a service a region indexes needs the
  region live where it is installed (`FLICK-G002`).
- **`Option.map`** returns `(Option b)^c`: what the callback returns holds
  nothing of its input.

## Data that stores a function holds what its parameters reach

Data that stores a function or a `task`, such as `type G s a = G (s -> a)`,
written bare in a signature now has its hidden row read as `Live` is: in a
parameter any row, in the result what the parameters before it reach, and
so in the stages of a parameter that is a function (see
[Regions and captures](../../reference/regions/#qualifiers)).

- **A callback that returns such data** holds what its own parameters reach:
  `(File s -> G String) -> …` lets the callback return a closure over the
  file, and what the outer function returns then holds the file's region.

- **A function that returns fresh data** after a parameter that reaches a
  region holds that region: `make : Handle r -> G Unit Int` cannot leave the
  `scope` of `r` (`FLICK-G001`). Write `(G Unit Int)^{}` when it holds
  nothing.
- **A callback taken out of such data** uses the data's row, so passing it
  to a callback parameter written bare is `FLICK-G002`: take the data
  itself, or write the row on the callback parameter.
- **`.iface` files** of version 20 are rejected: rebuild the libraries.

## Rust 1.100 builds the compiler

A checkout of `main` builds with Rust 1.100 (0.1.0 took 1.94); its
`rust-toolchain.toml` names the version for rustup. The `server-stdlib`
Cargo feature is gone: every build has the plugin of `std`.

## No build without a runtime

`[build] effect = "none"` is gone: `flick.toml` with it is `FLICK-P005`.
Remove the key, or write `effect = "rt"`: a program that runs nothing at
runtime builds on Flick's own runtime, which bundles only the helpers the
program calls. A library no longer writes `_core/` beside its modules, and
its `.iface` files have no `abi.core`; their version is now 22, so rebuild
the libraries. `FLICK-E008` is no longer reported.

## A provided instance leaves the body no other

A handler finds a service by its name, so `provide` of a layer of `Store Int`
answered every `Store` in its body, also a `Store String` a caller passed in
through a row variable: the checker accepted that, and the program got an `Int`
where it said `String`. Such a body is now `FLICK-E019`. Take the service out of
the variable, `Eff {-Store | r} …` (`-` now takes a service with arguments out by
its name), or name the instance the body needs, `Eff {Store Int | r} …`.

## Backends find the built-in types by lang item

A reader of `flick build --emit-ir` meets a new version, `0.9.0`: the program
has `lang`, where its modules declare each lang item, as
`{ "lang": "option", "module": "Prelude", "namespace": "type", "name": "Option" }`.
A backend finds `Option`, `Some` or `Int` there and not by name, which the
library may change. A plugin with `hooks = ["ir"]` gives the table back as it
got it; a changed one is `FLICK-P047`.

The built-in types carry no `@ts`: the JS backend gives them their TypeScript
forms. A package's `@ts` has one form, the same on every runtime, and imports
from a module by its specifier: `rt "…"` after a form or an export, and
`@ts import runtime` or `ui`, are `FLICK-S014`. `.iface` files of version 23
are rejected: rebuild the libraries.

## A module of the IR names its package

A reader of `flick build --emit-ir` meets a new version, `0.10.0`: a module has
`package`, the package it belongs to (the project's own modules take the name in
its `package.json`), which the backends write into the tags of its
constructors. A built-in module and one of a project without a name have none.
A plugin with `hooks = ["ir"]` gives the packages back as it got them; a changed
one is `FLICK-P047`.

## Plugin protocol 0.3.0

Rebuild external native plugins and WASM components with this compiler's
`flick-plugin` SDK. Components using protocol 0.2.0 now report `FLICK-P035`
instead of loading against incompatible component types.

Derive inputs contain parsed types: `CaseTarget.fields` is `Vec<Written>`,
and `DeriveTarget.alias` and `wraps` contain `Written` instead of spans.
Read `Written.kind` to inspect a type and `Written.span` for its diagnostic
or hole location; do not reparse the declaration's token stream.
`Signature.ty` supplies the same parsed representation. Parameter names and
token-normalized kinds are available in `DeriveTarget.params` and `kinds`.
See [Derives](../../reference/plugins/#derives) for the input contract.

## A module of the IR lists its exports

A reader of `flick build --emit-ir` meets a new version, `0.11.0`: a module has
`exports`, what its interface exports. `values` lists the module's own exported
values, as `{ "name": "parse", "sync": 2 }`: `sync` is the number of arrows a
call supplies when the last stage is Sync, else `null`. `reexports` holds what it exports of other modules, as
`{ "module": "Http.Url", "namespace": "type", "name": "Url" }`. The JS backend
writes the module's `export … from` lines and the wrappers of its Sync exports
from them. A plugin with `hooks = ["ir"]` gives the exports back as it got
them; changed ones are `FLICK-P047`.


## The IR carries lexical owner evidence

Typed IR `0.12.0` adds `ReadOwnerEvidence` and `WithOwnerEvidence`. A read
observes inert lexical evidence at execution; it must not be hoisted across
an invocation or task. `WithOwnerEvidence` changes that evidence for an
immediate runtime application or await, and restores it on every exit. Its
invocation operands are immutable locals or literals, already evaluated
outside the node in source order. Unit means absent evidence, not a root
owner. This does not change the default owner for work or cancellation, or
the ordinary argument counts of functions and tasks.

Backends and IR plugins must preserve these nodes instead of turning them
into an ordinary `Within`: transporting evidence neither validates nor
reopens a region. Actual owner use still performs the lifetime check.
`Foreign.source_name`, when present, records the original declaration name
of a compiler-generated foreign shim; its host module/export binding remains
unchanged. Rebuild cached interfaces: the compiler now reads `.iface` schema
26 and rejects older schemas, including 24 and 25. Schema 26 stores required
non-public type definitions separately from the public export namespace; it
does not make those names importable. The separate experimental memory IR is not a new
field of the serialized typed program.

## Library acquisition regions

`RcRef.make`, `RcMap.make`, `Pool.make` and `Pool.make_with_ttl` quantify a
fresh region for each acquisition or lookup, as `ScopedRef` and `ScopedCache`
already do. The library supplies that region when the callback runs and
releases its resources after the last borrower finishes. Acquisition cannot
store a capability of its private region in an outer `Ref`; this reports
`FLICK-T007`. A separately bound polymorphic task remains a valid acquisition.
The container's owning region and the callback's ordinary service requirements
remain independent of the private acquisition region.

## `Detached` forbids `abort`; `lazy` uses `NoControl`

`Detached r` now requires that no effect in `r` has either a `control` or an
`abort` operation (`FLICK-E017`). Previously only `control` was rejected, so an
`abort` inside a child fiber (`Fiber.spawn`, `parallel`, `race_success`,
`Effect.cached`, concurrent `Effect.for_each` / `partition` / `validate` /
`filter` / `filter_map_effect`, `Effect.timeout_or_else`) or a scope finalizer
could reach a kept handler from outside its installing fiber. Handle `abort`
effects inside the child or finalizer, or use typed errors (`type error`) and
`join` / `Channel` to report outcomes back to the parent.

A `lazy` initializer still allows `abort` because it runs synchronously in the
forcing fiber; `lazy` and `lazy_make` now require the superclass `NoControl r`
(`class NoControl r => Detached r`), so every `Detached r` constraint still
satisfies `NoControl r`. Foreign declarations with `retention owner` and more
than one region must also include `Detached r` alongside `Fiber.Provided r s`
(`FLICK-F002`). Typed IR advances to `0.13.0` to include the `no_control` lang
item.

## Backend options move to `--target` and `[target.<name>]`

Target-specific CLI flags and `[build]` keys have been replaced by backend-declared
options with no compatibility aliases. Every removed flag or `[build]` key fails
with `FLICK-P057` (exit code `2`) naming its exact replacement:

### CLI flags

| Removed | Replacement |
| - | - |
| `flick build --emit js` / `flick test --emit js` | `--target js` (or omit; `js` is default) |
| `flick build --emit ts` | `flick build --target js --typescript` (or `[target.js] typescript = true`) |
| `flick build --emit go` / `flick test --emit go` | `--target go` (or `[build] target = "go"`) |
| `flick build --emit-dts` | `flick build --declarations` (or `[target.js] declarations = true`) |
| `flick build\|run\|dev\|test --rt` | `--runtime rt` (default for `flick/js`; use `--runtime effect` for Effect) |
| `flick inspect <M> --emit js` | `flick inspect <M> --emit output --target js` |
| `flick inspect <M> --emit ts` | `flick inspect <M> --emit output --target js --typescript` |

### `flick.toml` keys

| Removed `[build]` key | Replacement |
| - | - |
| `[build] emit = "js"` | `[build] target = "js"` (or omit) |
| `[build] emit = "ts"` | `[build] target = "js"` and `[target.js] typescript = true` |
| `[build] emit = "go"` | `[build] target = "go"` |
| `[build] emit-dts = true` | `[target.js] declarations = true` |
| `[build] promise-facade = true` | `[target.js] promise-facade = true` |
| `[build] schema-aot = true` | `[target.js] schema-aot = true` |
| `[build] effect = "rt"` | `[target.js] runtime = "rt"` (or omit; `"rt"` is default) |
| `[build] effect = "effect"` | `[target.js] runtime = "effect"` |
| `[build] ui = "./renderer.mjs"` | `[target.js] ui = "./renderer.mjs"` |

Run `flick <cmd> --help` (or `flick <cmd> --target <name> --help`) to inspect
the options declared by the selected backend for that command. Unknown or invalid
options report `FLICK-P058`, and unknown target names report `FLICK-P059`.
`flick inspect <M> --emit iface` no longer loads any backend.

## Target dependencies move to `[target.<name>.dependencies]` and backends own package managers

Target-ecosystem package discovery (`package.json`, `node_modules`) and
package-manager commands (`install`, `add`, `remove`, `update`, `deps`, app
`pack`) now live in each backend component rather than in the core compiler:

- Rename `[js.dependencies]` in `flick.toml` to `[target.js.dependencies]`.
  The old `[js]` and `[js.dependencies]` tables are removed with no
  compatibility alias and fail with `FLICK-P057` (exit code `2`).
- Existing JavaScript projects that run `flick install`, `add`, `remove`,
  `update`, `deps`, or app `pack` with `flick/js` must grant `pnpm` in
  `flick.toml` (`FLICK-P051` without it; projects created with `flick new`
  include this automatically):

```toml
[tools]
"flick/js" = ["pnpm"]
```

- Go projects (`[build] target = "go"`) no longer read `package.json` or
  `node_modules` and need neither Node nor pnpm to build or test with Flick
  `[dependencies]`. Running `flick add <pkg>` without `--path`, `--git`, or
  `--url` under a backend without its own package manager reports `FLICK-P063`
  (exit code `2`).

## The IR carries full layout types (`0.14.0`)

The portable IR moves from `0.13.0` to `0.14.0` to carry the full layout-relevant
types inferred by the checker (`IrType`, `Module.types` with constructor field
types and GADT existentials/constraints, binder types, and `type_args` on
polymorphic globals, constructors and methods), deduplicated into a wire `types`
pool and shared behind `Arc` in memory. Effect, service and region rows remain
omitted.

Backend components and `ir`-hook plugins must rebuild against `flick-ir` `0.14.0`
and update their descriptor `ir` range to `[0.14.0, 0.15.0)`. IR validation
(`flick_ir::validate`, also enforced for `ir` plugins under `FLICK-P047`) now
checks type well-formedness, type argument counts and annotation agreement with
the terms they describe, while keeping erased nodes valid. Ordinary Flick
programs require no source changes; `flick/js` and `flick/go` ignore the new
compound type fields beyond bare type-constructor names.

## Backends declare foreign adapter metadata (`0.15.0`)

The portable IR moves from `0.14.0` to `0.15.0`: `flick_ir::Adapter` replaces
hardcoded `receiver`/`cancel`/`variadic` booleans with backend-declared adapter
words (`words: Vec<BackendAdapter>`, each carrying its name, typed arguments,
and source span) alongside core contract fields (`nullable`, `optional`,
`retention`, `owned`, `callbacks`). Each backend component now declares its own
foreign adapter words (`foreign-adapters`) and foreign type-form attributes
(`type-form-attributes`, such as `@ts` on `flick/js` or `@go` on `flick/go`) in
its WIT `descriptor` and validates its own adapter words in `check-target`
(including during `flick check` and editor analysis with `command = "check"`).

Backend components and `ir`-hook plugins must rebuild against `flick-ir`
`0.15.0` and `flick-backend` and update their descriptor `ir` range to
`[0.15.0, 0.16.0)`. Ordinary Flick bindings on `flick/js` and `flick/go`
require no source changes.

## Fixed-width numeric types in IR `0.16.0`

The portable IR moves from `0.15.0` to `0.16.0` to add the fixed-width numeric
built-ins (`Int8`, `Int16`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64`,
`Float32`) as first-class `Lang`, `Num`, and `Lit` variants (`Int32` is an alias
for `Int`, and `Byte` is an alias for `UInt8`).

Backend components and `ir`-hook plugins must rebuild against `flick-ir` `0.16.0`
and update their descriptor `ir` range to `[0.16.0, 0.17.0)`. Ordinary Flick
programs require no source changes unless they previously defined top-level types
or modules named `Int8`, `Int16`, `Int32`, `Int64`, `UInt8`, `Byte`, `UInt16`,
`UInt32`, `UInt64`, or `Float32`.

## Inline foreign bindings and module preambles (`0.17.0`)

The portable IR moves from `0.16.0` to `0.17.0` to carry inline foreign code
with source spans: `flick_ir::Binding` is now an enum (`Module`, `Global`,
`Inline(InlineCode)`), `flick_ir::Module` gains `preambles: Vec<InlineCode>`
for `foreign module inline` declarations, and the WIT `build-request` gains
`inline-foreign: list<inline-foreign>`. Backends validate inline foreign code
and map syntax errors back to the `.fl` source span as `FLICK-F011`.

Backend components and `ir`-hook plugins must rebuild against `flick-ir`
`0.17.0` and `flick-backend` and update their descriptor `ir` range to
`[0.17.0, 0.18.0)`. Existing Flick sources require no changes.

## Versioned backend value ABI tables

The `flick:backend` WIT `descriptor` now includes an optional versioned
`value-abi` table keyed by lang item and structural type constructor (`tuple`,
`function`), recording host type, conversion (`none`, `copy`, `view`),
direction (`in`, `out`, `both`), opaque fallback type, and host `catch` error
type. `flick/js` publishes `flick.javascript-ffi@0.1.0` directly from backend
data, and English and Russian FFI and backend documentation render the official
table from that descriptor.

The type checker validates direct `foreign` declarations and selected `@native`
overrides against the active backend's `value-abi` table, reporting `FLICK-F013`
with the backend's refusal reason when a binding uses an unsupported type or
direction. Packages may declare `[package.abi]` in `flick.toml`, and
`BuildRequest.foreign` carries the active ABI identifier and version; version
mismatches report `FLICK-F014` rather than issuing a silent foreign call.
Existing JS FFI programs require no source changes; third-party backend
components should rebuild against the updated `flick-backend` WIT world.

## `FuncRef` and callback retention in IR `0.18.0`

`Prelude` declares `FuncRef (a -> b)`, a function without captures, and the
core module `FuncRef` gives `FuncRef.fun`. Where a `FuncRef` is expected, the
value must be a top-level function or a lambda that captures nothing;
anything else is `FLICK-F015` ([ffi.md](../../reference/ffi/#functions-without-captures-and-trampolines)).
A module that declares its own `FuncRef` type or module hides the built-in
one, as with any name of `Prelude`.

The portable IR moves from `0.17.0` to `0.18.0`: `flick_ir::Adapter` gains
`retention: Option<Retention>` (`call` or `owner`), so a backend that
generates callback trampolines from `callback i data j` knows how long to
keep their environment. `func_ref` is a value-ABI lang item without an
opaque fallback: a backend whose table has no `func_ref` row refuses a
`FuncRef` in a foreign signature with `FLICK-F013`; `flick/js` maps it to
the function itself. Backend components and `ir`-hook plugins must rebuild
against `flick-ir` `0.18.0` and update their descriptor `ir` range to
`[0.18.0, 0.19.0)`.

## Host exports and library build artifacts (`0.19.0`)

The portable IR moves from `0.18.0` to `0.19.0` to carry neutral `@export "name"`
host exports (`Module.exports.host`: `Vec<HostExport>`), and the `flick:backend`
WIT `build-request` gains `exports: list<host-export>` and
`headers: option<header-request>`. Backends validate exported host names,
package-wide uniqueness, and monomorphic non-dictionary exportability at the
`@export` span (`FLICK-P012`) and project library headers strictly (reporting
unexpressible exports as `FLICK-F004`). `flick/js` supports
`[target.js] kind = "library"` with `format = "esm" | "cjs" | "iife"`, optional
`global-name`, and `index.d.ts` emission.

Backend components and `ir`-hook plugins must rebuild against `flick-ir`
`0.19.0` and `flick-backend` and update their descriptor `ir` range to
`[0.19.0, 0.20.0)`. Existing Flick sources require no changes.

## Plugin protocol `0.5.0`

The `flick:plugin` component protocol moves from `0.4.0` to `0.5.0`:

- Plugins export `metadata() -> plugin-metadata` (`Plugin::metadata` in Rust,
  defaulting to empty metadata) declaring their block heads (`HeadSpec`),
  watched names (`watch`), and derived classes (`derives`). The parser reads
  both `std` and external plugin heads from a data-driven `HeadCatalog`,
  rejecting invalid specs, external `own_codes`, or head conflicts
  (`FLICK-P036`, `FLICK-P044`).
- `DeriveTarget`, `CaseTarget`, and `Written` carry deterministic declaration
  metadata: `name_span`, `param_spans`, `deriving_spans`, `visibility`,
  `attributes`, variant `docs`/`attributes`/`constraints`/`result`/`literal_value`,
  `RecordField` with `name_span`/`span`/`docs`/`source_index` (in canonical
  UTF-16 label order), and structured `WrittenKind::Forall`, `StringLit`, and
  `None`.
- WASM plugin components built for `flick:plugin@0.4.0` are rejected with
  `FLICK-P035` until rebuilt against `flick-plugin` (`0.5.0`). Existing Flick
  programs require no source changes.

## The kernel's defects

The primitive kernel `0.1.0` has two more primitives, `defect` and
`flickAssert` of `flick:rt` (see [the kernel](../../reference/kernel/#defects)).
`defect`, which the new core module `Flick.Defect` binds, stops pure code with
a message; `Int.unsafe_div`, `Int.unsafe_rem` and `todo` have Flick bodies over
it, so a backend without `@native` clauses of its own runs them through it.
`flickAssert`, a failed `let assert`, is a primitive now, as no Flick body can
render the value it missed.

A third-party backend implements both; a program that reaches one it lacks is
refused there. Flick sources need no change, unless a module of the project is
named `Flick.Defect`.

## `Math.log` in the kernel, and an exact `Float.next_pow2`

The kernel has the JS global `Math.log`, which the new `Float.log` binds:
the bits of fdlibm's `__ieee754_log`, which JS gives. Go's `math.Log`
differs from them in about one case in a thousand, so the Go runtime has a
port of fdlibm's function; a third-party backend implements it too.

`Float.next_pow2` is the least power of two at least `n`, as it says: on the
JS `rt` runtime and on Go it went through a ratio of logarithms, which made
`next_pow2 536870912.0` (2^29) `1073741824.0`. It is `536870912.0` now, as on
the `effect` runtime, and a negative `n` gives NaN everywhere.

## Hot-swap compatibility and declared state-cell migrations (formal model)

The λFlick reference model (`flick-model::hotswap`) and Lean mechanization
(`formal/Formal/HotSwap.lean`) now specify live-session hot swap and atomic
state-cell migrations:

- **Swap compatibility**: a replacement value must be closed and its scheme
  must subsume the previous scheme (`σ_new ≤ σ_old`). Generalizing a scheme or
  narrowing an effect row is accepted; narrowing a polymorphic scheme, widening
  an effect row, or narrowing a contravariant capture/region qualifier is
  rejected.
- **Two-version execution**: frames and closures already running keep their
  captured code and references to pre-migration store cells, while subsequent
  calls to the global cell enter the new code.
- **Atomic migrations**: pure `Old -> New` migration functions apply only to
  declared state cells. Committing extends the store typing with both versions;
  a failing or fuel-exhausted migration rolls back atomically with no state
  change.

Existing Flick sources require no changes. Differential `.fvm` image save/load
and migrations outside declared state cells are out of scope for this model
milestone; runtime VM hot swap builds on the exported compatibility checker and
session oracle.

## VM Tier 1 runs std and CLI intrinsics

The ownership IR (`flick-ir`) gains `Intrinsic::Cli(CliIntrinsic)` for audited
`flick:cli` builders (`command`, `description`, `flag`, `arg`, `subcommand`,
`handle`, `group`, `required`, `optional`, `many`, `run_version`), and both
in-process VM tiers (`--target vm --vm-tier 0` and `--vm-tier 1`) execute
schemas, codecs, JSON, temporal (`DateTime`, `Duration`, `TimeZone`), `Decimal`,
`BigInt`, `Arbitrary`, and `Cli` commands (argument parsing, typed `Cli.Value`
errors, help, version, and Bash/Zsh/Fish/PowerShell completions) through the
shared `flick-vm` standard library. JS and Go outputs are unchanged, and
existing Flick sources require no edits.

## `flick-vm` `native-host` feature gate and `wasm32` runtime

`flick-vm` now gates OS-bound host modules (`Host.File`, `Host.FileSystem`,
`Host.Process`, `HostBridge`, OS background job threads, and system TZif/env
reads) behind the default `native-host` feature and `not(target_arch = "wasm32")`.
Embedders targeting `wasm32-unknown-unknown` depend on `flick-vm` with
`default-features = false` or use the dedicated `flick-vm-wasm` `wasm-bindgen`
crate, supplying console, clock, random, environment, and capability-gated
`fetch` callbacks from JS and driving evaluations cooperatively with
`start_eval`, `step(fuel)`, and `abandon()`.

Existing Flick sources require no changes; programs that rely on native
filesystem, child process, or `HostBridge` APIs remain native-host-only (see
[Backends](../../reference/backends/#webassembly-vm-runtime-flick-vm-wasm)).

## Live VM hot swap and atomic typed state migrations

`flick-core` and `flick-vm` now ship live hot swap and atomic typed state-cell
migrations on `VmSession` across both tier 0 and tier 1:

- **Exact scheme compatibility**: `flick_core::types::hot_swap::check_scheme_subsumes`
  checks `σ_new ≤ σ_old` with contravariant parameters, covariant results and
  effect/service/error rows, and region/capture qualifiers. Incompatible swaps
  are refused atomically with `HotSwapError::Incompatible` listing every
  transitively dependent `(module, binding)` pair.
- **Two-version execution and invalidation**: swapping updates global cells at
  safe points while active frames, running handlers, parked fibers, and pre-swap
  closures finish on their old code (with full `CodeId` pinning including
  unboxed tier-1 static closures). Replacement bytecode is verified before
  commit, cached fused tier-1 bytecode, dictionary pools, newly introduced
  helper globals, and per-task effect-handler caches are invalidated or
  extended monotonically for all affected bindings, and pluggable
  `RegionInvalidator` hooks including `NativeRegionCache` receive the same
  invalidation set so compiled tier-2 pure regions are evicted whenever any
  transitively referenced binding changes.
- **Atomic state migrations**: `declare_state_cell`, `migrate_state_cells`, and
  `swap_with_migration` run pure `Old -> New` migration functions over declared
  `Ref` or direct-value state cells under pure capabilities, transitive purity
  checking across session globals, duplicate-cell batch rejection, and bounded
  fuel/resource limits, preserving two-version `Ref` cells on commit and rolling
  back atomically with zero heap leaks on failure.

Existing Flick sources require no changes.

## VM Tier 1 is the default for `--target vm`

`flick run --target vm` and `flick test --target vm` now execute on the tier-1
register bytecode VM by default, including pure, effectful, virtual-clock, and
seeded 100-draw property tests (with exact draw and shrink parity against JS
and Go) and native `Host.Process.spawn`. The tier-0 reference VM remains
selectable as an oracle via `--vm-tier 0`, `--vm-tier tier0`, or
`[target.vm] tier = "0"` in `flick.toml` (and remains the default for
`flick repl`). Existing Flick sources require no edits.

## Plugin protocol `0.6.0`: extensible `@attributes`

The `flick:plugin` component protocol moves from `0.5.0` to `0.6.0`:

- `PluginMetadata` adds `attributes: Vec<AttributeSpec>` (WIT `list<attribute-spec>`),
  allowing plugins to declare plain (`@rename`) or namespaced (`@pkg.prefix`)
  custom `@attributes` targeting `Declaration`, `Variant`, and/or `RecordField`.
  Malformed attribute specs fail with `FLICK-P036`, collisions with core,
  backend, `std`, or another plugin's attributes fail with `FLICK-P044`, and
  undeclared or misplaced attributes fail with `FLICK-S014` at the exact
  attribute span.
- Record type fields accept leading `@attributes` (with word, string, and
  numeric arguments such as `@default -1`), formatted one field per line, and
  `RecordField` (`written-record-field` in WIT) exposes `attributes: Vec<AttributeMeta>`
  with exact spans while preserving UTF-16 canonical order and `source_index`.
- WASM plugin components built for `flick:plugin@0.5.0` are rejected with
  `FLICK-P035` until rebuilt against `flick-plugin` (`0.6.0`). Existing Flick
  programs require no source changes.

## `String.capitalize` and `String.uncapitalize` case the first code point

`String.capitalize` and `String.uncapitalize` now case the first **Unicode code point**
on every target (JS `rt`, JS `effect`, Go, and VM), including characters outside
the Basic Multilingual Plane such as Deseret (`"\u{10428}x"` → `"\u{10400}x"`,
`"\u{10400}X"` → `"\u{10428}X"`). Previously only the JS `effect` runtime cased
astral leading letters while JS `rt`, Go, and VM operated on the first UTF-16
code unit and left them unchanged. A leading lone surrogate continues to remain
unchanged on every target. Existing Flick sources require no edits unless they
depended on leaving astral leading characters unchanged.

## REPL type-directed search (`:search`)

`flick repl` adds `:search [--all] <type|name>` for searching exported values across std, project modules, dependencies, and earlier REPL phrases without evaluating anything. Queries are parsed as Flick types with free variables generalized, matching after instantiating candidate type variables, permuting function arguments, and comparing class constraints, effect rows, and capture/region qualifiers by subsumption; results rank exact before instantiation before permutation before extra constraints, cap at 20 unless `--all` is given, and fall back to fuzzy name search for identifier queries. Existing Flick sources require no edits.

## VM Tier 2 compiles integer loops through Cranelift

`flick-vm` adds `flick_vm::tier2` behind the `native-regions` Cargo feature (enabled by default on native hosts and excluded on `wasm32-unknown-unknown`):

- Eligible pure 32-bit integer `while` loops over `let mut` variables and `Ref` cells compile once per prepared program through `wasmtime` and Cranelift as `wasmparser`-validated core WebAssembly with zero `unsafe`, preserving cell identity, writing updated cells back on exit, and peeling/unrolling periods for positive countdowns with literal divisors `2..=8`.
- Overflow, division by zero (`0`), `Int.min_value / -1` (`Int.min_value`), and `Int.min_value % -1` (`0`) follow the backend numeric policy without host traps; any non-`i32` input, cell alias, invalid cell, active scheduler/deadline state, trap, or mid-loop fuel boundary bails out cleanly to tier 1 with the loop's original unmodified inputs.
- `flick run --target vm` and `flick test --target vm` default to tier 2 (`--vm-tier 2` / `tier2`, or `[target.vm] tier = "2"`) on native builds with `native-regions` enabled and fall back to tier 1 when `native-regions` is disabled; `--vm-tier 1` and `--vm-tier 0` remain selectable (`flick repl` continues to default to tier 0). Existing Flick sources require no edits.

## Standalone VM runtime (`flick-vm`) and `--exe` executables

Releases distribute a standalone `flick-vm` binary beside `flick` containing the Tier 0/1/2 VM, shared stdlib, native HTTP/CLI/filesystem/process host primitives, and sandbox verifier without compiler, parser, checker, or backend components (`http`, `ffi`, and `native-regions` Cargo features are selectable at build time).

- `flick-vm run [--vm-tier <tier>] [--entry <Module>] <app.fvm> [-- <args>…]` runs `.fvm` images without `flick`, matching `flick run --target vm` arguments, environment, stdio streaming, and exit codes.
- `flick build --target vm --exe` appends the serialized sandbox policy, `.fvm` image, and `FLKQ` trailer onto the matching `flick-vm` runtime beside `flick` (or `FLICK_VM_BIN`), producing self-contained `flick-<entry>` executables that run with an empty `PATH` and enforce build-time `--capabilities`, `--allow-capability`, `--deny-capability`, `--fuel`, `--heap-bytes`, `--wall-time`, and `--max-stack-depth` settings (`[target.vm]` in `flick.toml`). Mismatched compiler or memory-IR hashes fail naming both digests (`FLICK-P012`); a missing runtime binary fails with `FLICK-P013` and never downloads another revision.

Existing Flick sources require no edits.

## VM Tier 2 compiles pure regions through Cranelift

`flick_vm::tier2` extends `native-regions` beyond integer loops to compile eligible higher-order pure regions into one standalone core WebAssembly module per prepared program, validated with `wasmparser` and compiled through `wasmtime` and Cranelift:

- Compiled pure entries use native WebAssembly locals, direct intra-region calls, a typed indirect closure table with compact length-headed captures, inter-procedural value facts that devirtualize curried applications and load closed-record slots directly, 1-word packing for single-field nominal wrappers, and external `Ref` cell handles that preserve `Ref.same` identity across marshaling.
- Each prepared region module imports only from `"flick_vm"`, resets its globals and linear-memory bump arena on entry, compacts surviving values across loop iterations and self-tail calls, caps linear memory at 64 MiB (`1024` pages), and serializes concurrent calls to the same prepared entry; `VmSession` wires `NativeRegionCache` as a `RegionInvalidator` hook for live hot swap, rollback, and module unload.
- Any runtime type/layout guard failure, WebAssembly trap, 64 MiB arena limit, unrepresentable value, or cell-identity failure bails out without leaking region state and replays the call on tier 1 with the original unmodified inputs. Existing Flick sources require no edits.

## Attach an authenticated REPL to a running VM process

`flick run --target vm --attach [addr]` (and the `flick_vm::attach` embedding API) optionally opens a single-session authenticated `flick-attach/0.1` REPL listener over shared `Content-Length` framing. Attach is off by default across all profiles (no release default opens a socket). The default transport is an owner-only `0600` Unix domain socket verifying peer UID; TCP requires an explicit `host:port` and a 256-bit token generated at startup into an owner-only `0600` file (`--attach-token-file <path>`). `flick repl --attach [addr]` inspects loaded modules and globals with their types, prints live values, compiles phrases locally against process-reported interfaces, sends verified bytecode executed as a safe-point task under sandbox capabilities and fuel limits (`Ctrl-C` cancels only the attach task, never the process), and hot-swaps definitions and server callbacks in place while logging connections, refusals, and swapped bindings without tokens or values. Existing Flick sources require no edits.

## The VM serves HTTP from worker threads

On `--target vm`, `Http.Server.serve` runs on listener threads the VM owns
and, for a handler the VM certifies, on worker VMs; see
[HTTP servers on the VM](../../reference/backends/#http-servers-on-the-vm).
Programs need no edits. What a VM program may notice:

- A listener holds 128 connections, waits 2 s for a request head from its
  first byte, 10 s for a body and 2 s between body bytes; past those it
  answers `503` or `408`.
- Closing the scope of a server lets running requests finish within
  `gracefulShutdownTimeout` (20 s by default), as on JS and Go, instead of
  interrupting them at once.
- `Http.ServerResponse.text` and `html` answer `text/plain` and `text/html`
  without a `charset`, as on JS and Go.
- `Http.ServerRequest.search_params`, `url_params_body` and
  `schema_body_json` and the reading functions of `Http.UrlParams` run on
  the VM.
- `flick run --target vm` exits with 130 on `SIGINT` and 143 on `SIGTERM`
  after the main fiber's scopes close, and a program with nothing left to
  run waits for such a signal instead of failing with a deadlock.

The VM's HTTP server sits behind `flick`'s `http` Cargo feature, which the
default build enables; the `vm` feature no longer turns it on. A `flick`
built with `vm` and without `http` reports `FLICK-P012` at each call of
`Http.Server.serve` before the program runs.

## Plugins extend the VM

A plugin of the VM adds intrinsics, host functions and preparation passes
to `--target vm` (see [Plugins of the VM](../../reference/plugins/#plugins-of-the-vm)).
A `foreign` declaration whose `from` is `"plugin:<id>"` now binds such a
plugin: the VM's lowering accepts it, where before it refused the binding,
and tier 1 refuses its call with `FLICK-P012` unless the plugin is linked.
`flick run`, `flick test` and the REPL do not load VM plugins yet, so a
program that calls one runs only where an embedder links it. Existing Flick
sources require no edits; a binding with another `from` is unchanged.

## Plugins of the VM pass `Bytes` as buffers

`flick:vm-plugin` 0.1.0 passes `Bytes` as buffers in the plugin's memory:
the case `bytes` of `value` carries a `buffer`, a new case `owned-bytes`
moves one, and `runtime` exports `adopt`, `take` and `release` (see
[Plugins of the VM](../../reference/plugins/#plugins-of-the-vm)). A plugin
built with `flick-plugin`'s `vm-guest` implements
`flick_plugin::vm_guest::Plugin` and exports it with
`flick_plugin::export_vm_plugin!` in place of the bindings' `Guest` and
`export_component!`; its functions take `&str` names and `Value<'_>`
arguments, whose `Bytes` is a `Cow<[u8]>`. Rebuild the component and its pin
`vm-plugin.json`. An embedder's `PluginHost` implements `adopt`, `take` and
`release`, and a JS plugin of `flick-vm-wasm` adds the methods of the same
names; `PluginValue::Bytes` carries a `Buffer`. Flick sources need no edits.

## The VM debugger stops on breakpoints and failures

Lowering to the VM's memory IR now keeps, beside the code as it keeps spans,
the source name and checked type of each parameter, `let` and pattern binder
and captured variable, and the global each function belongs to
(`Program::debug`). `flick_vm::session::VmSession` uses them to debug a
stepped evaluation on tiers 0, 1 and 2:

- Breakpoints on entry to a function (`Main.fact`), on a source line, on a
  `perform` of an effect operation, and on any raised typed error or defect
  before a scope finalizer runs for it. A line with no code stops on the
  nearest later line that has some.
- Stepping into, over and out of functions. A generated branch or match
  helper counts as part of its function, and stepping over a `perform`
  stops in the handler arm that runs the operation.
- Frames with their function, source span, values under their source names
  and types (`n = 3 : Int`), the handler around them, and the continuations
  that `perform` captured.

While a breakpoint is set, a native region runs as bytecode, with the same
result; without one, a run checks nothing per instruction. `:debug` and
`:tui` show the values of the selected frame. VM images leave the names out,
so their bytes are unchanged. `VmSession::start_debug_eval` takes the tier
to run on. Existing Flick sources require no edits.

## Breakpoints and stepping in the REPL

The REPL debugs phrases on the VM backend, in the terminal and in the
browser: `:break` (a function, a file line, an operation or `error`),
`:breaks`, `:delete`, `:continue`, `:step`, `:next`, `:finish`, `:stack
[--handlers]`, `:frame`, `:locals` and `:abort`. A stop prints the frame's
values, the prompt shows where the phrase stopped (`flick[Repl.P1.fact:1]> `),
and a phrase at a stop reads the selected frame's values. Breakpoints stay
across `:reload` while their code exists; the REPL names those it drops. The
other backends answer `debugging needs :backend vm`. While no breakpoint is
set, phrases run as before. See [Breakpoints and
stepping](../../reference/repl/#breakpoints-and-stepping). Existing Flick
sources require no edits.

## Native C libraries on the VM

On `--target vm` with the `ffi` Cargo feature on Unix, `foreign` declarations
with `from "<library>" "<symbol>"` call C shared libraries directly in-process
through the `flick.c-ffi@0.1.0` value ABI table (`libloading` and `libffi`),
across tiers 0, 1 and 2, without Node.js or wrapper generation (see
[The vm target](../../reference/ffi/#the-vm-target)):

- Scalars (`Unit`, `Bool`, signed and unsigned 8–64-bit integers, `Float32`,
  `Float`), UTF-8 `String` (`const char *` / `char *`), borrowed `Bytes`
  (`const uint8_t *`), `Option` over pointer-backed types with `optional i` and
  `nullable`, `@c "pointer"` raw pointers, `@c "struct"` by-value product types
  in written declaration field order, opaque nominal handles with optional
  `@c from "<lib>" "<free>"` finalizers and `owned i` transfer, and owning-thread
  `FuncRef` callback trampolines are supported.
- Shared libraries and symbols are resolved at program load time (`FLICK-P012` at
  the binding's span when missing), `--deny ffi` / `--deny-capability ffi` blocks
  native C FFI before `dlopen`, and `wasm32` or builds without `ffi` reject native
  C bindings during target checking (`FLICK-P012`).
- Interface version bumped to 45 and `.fvm` `memory_ir_hash` changed (container
  `IMAGE_FORMAT_VERSION` remains 1); rebuild cached interfaces and `.fvm` images
  together with the compiler. Existing Flick sources require no edits.

## VM Tier 1 runs six preparation-time bytecode optimizations

`flick_vm::tier1::prepare` now applies six bytecode preparation passes on tier 1
(each toggleable via `PrepareOpts`, and kept off in `prepare_base` so
`just model-certs` continues to certify the exact base translation):

- Closed dictionary construction evaluates once into an immutable `dict_pool`
  with interned dictionary labels (`LoadPool`).
- Closures specialize for known captures and hoist repeated dictionary entries
  across calls (`ClosureSpec`).
- Short pure applications splice onto caller scratch registers under
  `GuardInlined` and forward tail applications onto existing frames.
- Owned projections elide intermediate constructors (`UnpackOwned`) and retag
  uniquely owned cells via `Reuse`.
- Straight-line and acyclic scalar integer `OpClass::Tail` handlers fold
  immutable `Int` captures at installation and run on stack registers
  (`PerformScalar`).
- Supported integer calls fuse under `try` (`TryCall`), and pure `Unit`
  `OpClass::Tail` arms memoize scalar results across calls within the same
  handler installation (`PerformUnitMemo`).

Every pass falls back cleanly to unspecialized tier-1 instructions on runtime
guard miss, hot swap, or debugging, and has a bidirectional simulation lemma in
`formal/Formal/Bytecode/Opt/` composed with `Flick.Bytecode.translate_correct`
in `Flick.Bytecode.optimizeAll_translate_correct`. Existing Flick sources
require no edits.

## Standalone `flick-vm run --stats-json` and VM performance budgets

The standalone `flick-vm run` executable now accepts `--stats-json <PATH|->` to
emit deterministic execution and heap counters (`RunStats`: `tier`,
`instructions_dispatched`, `allocations`, `frees`, `dups`, `drops`, `reuses`,
`frames`, `native_calls`, `region_calls`, `loop_bailouts`, `region_bailouts`,
and `guard_fallbacks`) to a file or stderr (`-`) without altering stdout. When
`--stats-json` is omitted, execution remains on the uninstrumented fast path
(`run_loop::<false>()`).

`just perf` now builds and holds four VM workloads (`numeric`, `validation`,
`mtl`, and `Load.Json`) to wall-time, HTTP throughput/RSS/cold-start, and
zero-tolerance deterministic counter budgets in `tools/perf/budgets.json` (with
independent checksum verification across VM, JS release, Go, and TypeScript +
Effect comparison points, ratcheted by `just ratchet`). Existing Flick sources
require no edits.

## Embed `flick-vm` in Rust and C applications

Native host applications can now embed `flick-vm` directly without spawning a
CLI process or using native C FFI `dlopen`:

- **`"host"` / `"host:<ns>"` foreign bindings.** On `--target vm`, `foreign`
  declarations targeting `from "host" "<name>"` or `from "host:<ns>" "<name>"`
  bypass C-ABI scalar restrictions and pass arbitrary Flick data (scalars,
  strings, bytes, lists, tuples, records, and variants) between guest code and
  host callbacks. Host callbacks run without requiring `Capability::Ffi`, while
  unregistered host bindings and signature mismatches are rejected before
  execution.
- **Safe Rust API (`flick_vm::embed`).** `EmbeddedVm` wraps a sandboxed
  `VmSession` with checked `EmbedValue` marshalling, `lookup_export`,
  `register_host_fn` (supporting synchronous returns, typed Flick errors, and
  suspending `HostTaskId` callbacks), and a host-owned non-blocking scheduler
  (`start_call`, `step(fuel)`, `run_until_idle`, `wake_host_task`,
  `fail_host_task`, `abandon_call`, `shutdown`). `flick_vm::embed` is gated to
  non-`wasm32` targets so `flick_vm_wasm.wasm` stays unchanged.
- **Thin C99 ABI (`flick-vm-c`).** The sibling crate `flick-vm-c` exports a
  checked-in C99 header (`vm/c/include/flick_vm.h`) with opaque handles,
  stable `flick_status_t` error codes, value constructors and inspectors,
  sync and suspending host callbacks, cooperative stepping, and atomic
  live-handle counters (`flick_vm_global_live_handles`, `flick_vm_live_handles`)
  for zero-leak verification.
- **Examples.** Runnable Rust (`examples/embed-rust` +
  `vm/flick-vm/examples/embed_rust.rs`) and two-turn C (`examples/embed-c`)
  embedding examples are verified by `just vm-embed`. Existing Flick sources
  require no edits.

## Browser VM instantiates Tier-2 native regions via WebAssembly

`flick-vm` splits core WebAssembly region emission (`wasm-region-emit`, pulling
only pure-Rust `wasm-encoder` with `default-features = false`) from native
`wasmtime` + `wasmparser` instantiation (`native-regions`) behind a pluggable
`flick_vm::tier2::backend::RegionBackend` and `ArenaHost` trait seam:

- `flick-vm-wasm` registers a browser WebAssembly backend that compiles and
  instantiates emitted integer-loop and pure-region modules synchronously via
  `WebAssembly.Module` + `WebAssembly.Instance` behind a lazy compile-cost
  threshold, with zero `wasmtime`, `wasmparser`, or OS-crate dependencies on
  `wasm32-unknown-unknown`.
- Cooperative `VmSession` and `ReplVmSession` evaluations execute on Tier 1 +
  Tier 2 with `regions: true` enabled by default (`set_regions_enabled(bool)`
  toggles between Tier 2 and Tier 1, `region_stats()` and
  `active_region_handles()` report live counters and handles, and
  `swap_definitions_from_image(...)` performs live IR hot swaps with region
  cache invalidation).
- All JS module handles are released deterministically from Rust `Drop` impls
  on hot swap, module unload, session reset, and shutdown, and any guard
  failure, trap, 64 MiB arena limit, or deep recursion bails out cleanly to
  Tier 1 bytecode with unmodified inputs. Existing Flick sources require no
  edits.

## Warm `.fvm` images on VM tiers 1 and 2 and `:image save` over `--attach`

Warm `.fvm` images with pre-initialized globals and heap objects now execute
directly on VM Tier 1 and Tier 2 (`flick run --target vm <image.fvm>` and
`flick-vm run <image.fvm>`) without requiring `--vm-tier 0`. Warm runs disable
compile-time closed-dictionary folding of pre-initialized globals and keep warm
HTTP callbacks on the owner VM so restored `Ref` state is always observed.

`flick-attach/0.1` adds the `saveImage` method so `:image save <file.fvm>`
works from `flick repl --attach`, omitting live OS host resources (such as
`Http.Server.listener`) and listing them in the save summary (`:image load`
remains unavailable on an attached REPL). `:redef type ... with <fn>` also
scans project-loaded modules' `Ref` globals (including private bindings in the
active `:module`) alongside REPL phrases and deduplicates `:redef` targets when
a type signature accompanies `let`. See [Hot-reloading an HTTP server on the VM](../hot-reload-http/). Existing Flick
sources require no edits.

## Explicit `std` dependencies and imports

Projects no longer depend on `std` or the other official packages (`stream`, `process`, `ui`, `http`, `rpc`, `observability`, `cli`, `js`) implicitly. Without `[dependencies]` entries, a project sees only the language's built-in `Prelude` (`Int`, `Float`, `Bool`, `String`, `Bytes`, `Char`, `Option`, `Result`, `List` type and constructors, `Array`, `Eq`, `Ord`, `Show`, `Num`, core effects) and builds offline with zero package dependencies.

Declaring `std` directly in `[dependencies]` brings `Std.Prelude` (`List`, `String`, `Option`, `Result`, `Int`, `Float`, `Layer`, `Fail`, `identity`, `Semigroup`, `Monoid`, `Foldable`, `Traversable`, `Into`, `TimeoutError`, and `codec` helpers) into scope unless you opt out with `prelude = false`. Every other official module (`Host`, `Platform`, `Duration`, `HashMap`, `Test`, `Http.*`, `Ui`, `Cli`, `Server`, …) requires an explicit `import`.

> `flick upgrade` remains the compiler self-update command (it updates the `flick` and `flick-vm` binaries). To migrate a project's manifests and imports, use `flick migrate explicit-std`.

### Automated migration with `flick migrate explicit-std`

Preview the planned manifest and source edits without changing files (default, or explicit `--dry-run`; pass `--json` for structured output):

```sh
flick migrate explicit-std
flick migrate explicit-std --dry-run --json
```

Apply the migration, refresh `flick.lock` (pass `--offline` when installing from a local store or release seed), and verify:

```sh
flick migrate explicit-std --write
flick check
flick install --locked --offline
```

`flick migrate explicit-std` runs in two passes (and runs on every member from a workspace root):

1. **Manifest dependencies & lockfile:** Scans `source-dir`, `test-dir`, `proof-dir`, and `*.test.fl` companions to add only the minimal direct official dependencies pinned to the default `std` release. Prelude-only projects receive no `std` entry, and existing entries (such as `{ path = ... }` or `{ version = ..., prelude = false }`) are preserved untouched. With `--write`, `flick.lock` is refreshed and the compiler reloads the updated package world before Pass 2.
2. **Missing imports:** Re-checks all project modules in the updated world and inserts sorted, deduplicated `import` lines for every `FLICK-R022` module (and `import Std.Base exposing (...)` for moved Prelude names when `std` sets `prelude = false`). Running `flick migrate explicit-std --write` a second time makes zero edits.

### Before and after

Before (`flick.toml` without `std`, and a module relying on implicit imports):

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"
source-dir = "src"

[build]
target = "vm"
```

```flick fail R022
module App.Main exposing (main)

main : Unit ->{Host.Console} Unit
let main () =
  let label = if Duration.is_zero Duration.zero then "ok" else "no"
  Platform.stdout_line (label ++ ":" ++ show (List.map (* 2) [1, 2]))
```

After `flick migrate explicit-std --write`:

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"
source-dir = "src"

[dependencies]
std = "0.5.0"

[build]
target = "vm"
```

```flick
module App.Main exposing (main)

import Duration
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let label = if Duration.is_zero Duration.zero then "ok" else "no"
  Platform.stdout_line (label ++ ":" ++ show (List.map (* 2) [1, 2]))
```

Commit the updated `flick.toml`, `flick.lock`, and `.fl` files. Subsequent offline and CI builds can verify the lockfile with `flick install --locked --offline`.

### Diagnostic codes

| Code | Meaning | How to resolve |
| - | - | - |
| `FLICK-R021` | Module, moved Prelude name (`identity`, `Monoid`, …), plugin block, or derive belongs to an official package not declared in `[dependencies]` | Run `flick migrate explicit-std --write` or add the suggested package version to `[dependencies]` |
| `FLICK-R022` | Module of a declared official package outside `Std.Prelude` is used without an explicit `import` | Run `flick migrate explicit-std --write` or `flick check --fix` to insert `import <Module>` |
| `FLICK-R016` | Official package comes from an untrusted source (cannot provide `@lang` or runtime bindings) | Declare the package from an official release, `FLICK_STD_PATH`, or the compiler checkout |
| `FLICK-P033` | Package `[package] flick` constraint requires another compiler version | Align the pinned official package version with the installed compiler |
| `FLICK-P068` | Official package declares a different `[package] roles` ABI version | Update the pinned official package version to match the compiler's roles version |
| `FLICK-P043` | Official package (`std`) does not check against this compiler or its roles do not fit | Update the pinned official package (or local checkout path) to match the compiler |

### Ambiguous cases and safety

`flick migrate explicit-std` refuses unsafe automatic rewrites rather than silently corrupting files:

- **Homonymous local modules (`FLICK-R002`):** If your project defines a local module with the same name as an official module in a package it also needs (for example `src/List.fl`, `src/Duration.fl`, `src/Monoids.fl`, or `src/Server.fl`), the migration reports the colliding module and file path and makes no edits. Rename the local module (for example `src/App/List.fl`) and re-run. Prelude-only projects that do not need `std` may keep local modules of any name.
- **Qualifier shadowing (`FLICK-R010`):** If a file defines a local `type`, `service`, or `import Other as Foo` alias with the same name as an official module `Foo` it also references, the migration reports the exact location and skips inserting `import Foo`. Rename the local binding/alias or add an aliased import such as `import Duration as StdDuration`.
- **Parse errors (`FLICK-S*`) and untrusted sources (`FLICK-R016`):** Any syntax error or untrusted official-package override aborts the migration before modifying files.

### Project templates

Official `plugin` and new `prelude` templates (`flick new demo --template prelude`, available for both JS and Go) declare zero `[dependencies]` and check and build offline without `std`. The `app`, `cli`, `lib`, and `fullstack` templates pin the default `std` release version (decoupled from the compiler version) alongside any extra official packages they use.

## The VM tiers are Reference and the Engine

The tiers of `--target vm` are named for their job. **Reference**, tier 0
before, is the executable specification: its rules are one to one with the
Lean memory machine, and it is the oracle of every differential test. **The
Engine**, tiers 1 and 2 before, runs verified register bytecode; `--native`
decides whether it also compiles eligible loops and pure regions to native
code, which is what tier 2 added. Each value from before the rename fails
with `FLICK-P058` naming its replacement:

| Before | After |
| - | - |
| `--vm-tier 0`, `--vm-tier tier0` | `--vm-tier reference` |
| `--vm-tier 1`, `--vm-tier tier1` | `--vm-tier engine --native off` |
| `--vm-tier 2`, `--vm-tier tier2` | `--vm-tier engine` (native code is on by default where `native-regions` is built) |
| `flick build --target vm --tier 0\|1\|2` | `--tier reference`, `--tier engine --native off`, `--tier engine` |
| `[target.vm] tier = "0"` or `"tier0"` | `tier = "reference"` |
| `[target.vm] tier = "1"` or `"tier1"` | `tier = "engine"` and `native = false` |
| `[target.vm] tier = "2"` or `"tier2"` | `tier = "engine"` (`native = true` is the default) |
| `flick-vm run --vm-tier 0\|1\|2` | `flick-vm run --vm-tier reference\|engine [--native on\|off]` |
| `--stats-json`: `"tier": "tier0"`, `"tier1"` or `"tier2"` | `"tier": "reference"` or `"engine"`, and `"native": true` or `false` |

`flick run`, `flick test` and `flick build --target vm` default to the
Engine, with native code where `native-regions` is built and without it
elsewhere; `flick repl` still runs on Reference only. Quickbin headers and
`.fvm` images keep their encoding.

Rust embedders rename modules and types: `flick_vm::tier0` is
`flick_vm::reference`, `flick_vm::tier1` is `flick_vm::engine` and
`flick_vm::tier2` is `flick_vm::engine::native`. Types named `Tier0…`,
`Tier1…` and `Tier2…` are `Reference…`, `Engine…` and `Native…` (such as
`Tier1Metrics` → `EngineMetrics` and `Tier2ExecutionReport` →
`NativeExecutionReport`), and
functions with `tier0_`, `tier1_` and `tier2_` in their names take
`reference_`, `engine_` and `native_` (such as
`execute_image_main_tier1_with_sink` → `execute_image_main_engine_with_sink`).
`ExecutionTier` and `VmExecTier` have the variants `Reference`, `Engine` and
`EngineNative`. In `flick-vm-wasm` the session option `regions` is `native`,
and `set_regions_enabled` and `regions_enabled` are `set_native_enabled` and
`native_enabled`. Flick sources need no edits.

## Plugin protocol `0.7.0`: full AST arena nodes and `TargetFacts` projection

The `flick:plugin` component protocol moves from `0.6.0` to `0.7.0`:

- The core AST arena adds `Decl::Service` (`service` and `effect` declarations
  with optional `tail` / `abort` / `control` operation modifiers), `Decl::Error`
  (`type error` with `deriving` support), `Decl::Class` (with optional context
  and functional dependencies), effectful `Ty::Function` rows (`->{s; e}`), open
  `Ty::Row` tails (`{A | r}` / `{r}`), `Ty::Captured` (`T^c`), `Expr::Provide`
  (`provide l1, l2 { body }`), and `Expr::RecordSpread` (`{ ...base; f = v }`).
  `Builder` adds matching ergonomic helpers (`arrow`, `effect_arrow`, `row`,
  `open_row`, `captured`, `provide`, `record_spread`, `service`, `effect`,
  `error_decl`, `class_decl`).
- `PluginMetadata` adds `projections: Vec<String>` (WIT `list<string>`), and
  the `plugin` world adds `export project-facts: func(facts: module-facts) ->
  list<projection-fact>;` (`Plugin::project_facts`, defaulting to an empty
  list). Plugins can declare non-reserved dotted schema names and project
  per-module `TargetFacts` after typechecking; whenever a backend's
  `descriptor.projections` requests a matching `(schema, version)`, the host
  automatically attaches content-addressed `InputKind::TargetFacts` inputs
  (`projection/<schema>/<version>/<sha256>`) to `BuildRequest.projections`.
- WASM plugin components built for `flick:plugin@0.6.0` are rejected with
  `FLICK-P035` until rebuilt against `flick-plugin` (`0.7.0`). Existing Flick
  programs require no source changes.
