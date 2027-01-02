---
title: "Plugins"
---

A plugin owns blocks of the modules that import it, expressions such as
`head { … }`, `head "x" (e) { … }` and `head Shape`, and declarations such
as `head table Name "t" { … }` and `head fn ping x = …`, and gives back the
code each block stands for: an expression, or declarations of the module. The compiler checks, compiles and
shows that code in place of the block, while the user's code inside the
block keeps its own place in the file: errors, hovers and renames land on
it.

## Using a plugin

A library provides the plugin; the project depends on the library as on
any other (see [project.md](../project/)). A module imports a module of the
library and exposes the plugin's heads with `plugin`, beside the module's
own names:

```flick
module App.Main exposing (point)

import Pairs exposing (Pair, plugin pairs)

point : { x : Float; label : String; blocks : Float }
let point = pairs { x = 1.0 + 2.0; label : String = "a" }
```

A head is a plugin block only in a file that imports it: elsewhere
`pairs { x = 1 }` is still a call with a record, and every file still parses
on its own. A head is no value, so what follows it on its line is its
arguments, words, names, numbers, strings, paths such as `App.Api.place` and
`( … )`, then maybe a body `{ … }`:

| Form | Where | Example |
| - | - | - |
| `head args { body }` | an expression | `pairs "a" (1.0 + 2.0) { x = 1.0 }`, `sql p { … }` |
| `head args` | an expression | `named Shape`, `server App.Api.place` |
| `head args { body }` | the start of a declaration | `sql table Users "users" { … }` |
| `head args rest` | the start of a declaration | `server fn ping (n : Int) = n + 1` |

The arguments, the body and the rest are kept as tokens, brackets balanced,
for the plugin to read. The rest of a declaration runs to the next
declaration, a line at column 1 that is not a closing bracket. Raw text, such
as SQL with `'quotes'` and `-- comments`, is a raw or multi-line string
argument, `head migration 1 "init" r#"…"#`, which `flick_plugin::string_value`
gives the value of.

The compiler comes with the plugin of `std`, whose heads are `cli` (see
[command-line applications](../cli-dsl/)), `server` (see
[server functions](../server-fn/)) and `codec` (see
[the codec DSL](../schema/#the-codec-dsl)), `sql`, and `suite` and `test` (see
[testing](../testing/)), which are heads only at the start of a top-level
declaration. A module has these
heads without an import: `cli "x" { … }`, with its body, and `server fn f x =
…` or `server f` are blocks of `std`'s plugin, and the words stay ordinary
names elsewhere. Each head belongs to the official package of its module,
`cli` to `cli`, `server` to `rpc`, `ui` and `component` to `ui` and the others
to `std`, and works where the project declares that package; elsewhere its
block is `FLICK-R021` with the fix that declares it. Only a block without `{`, such as `cli Main`, needs `import
Cli exposing (plugin cli)`; elsewhere such an import is `FLICK-R012`, which
`flick check --fix` removes. Another plugin may not give these heads:
`FLICK-P044`.

The plugin is the one of the package the imported module belongs to; a
module of the project or a built-in one has none. The code a plugin gives
is resolved in the file's scope: its imports, the imported module among
them, the Prelude and the module's own declarations. A plugin should name
what it uses with qualified names, such as `Pairs.make`; another module it
needs is imported by the user. Its names are its own:

- a local of the code, as `x` in `fun x -> …`, is seen only by that code,
  and a local of the user's, around the block or in it, only by the user's
  code: neither captures the other;
- `Pairs.make` names the module `Pairs` by its path, even in a file that
  imports it as `import Pairs as P`, and a module the file renames to
  `Pairs` does not take its place;
- a name the module declares too is still `FLICK-R008` on the block: what
  a block declares is the module's.

## What a plugin gives

A plugin is a WebAssembly component of the world `flick:plugin` (`0.7.0`) in
[`flick-plugin/wit/plugin.wit`](https://github.com/bondiano/flick-lang/blob/main/flick-plugin/wit/plugin.wit),
or a Rust value of the `Plugin` trait of the `flick-plugin` crate linked
into the compiler. It declares static metadata and expands blocks through pure calls:

- `metadata()` returns `PluginMetadata`:
  - `heads`: syntactic classification (`HeadSpec`) for each block head the plugin owns — its `module`, whether it may appear `bare` in expression position without `{ … }`, second-word `declarations` keywords (such as `fn` in `route fn`), `named` declarations (`widget banner = …`), `top`-level-only heads, and `bracket_args` (`[ … ]`). External heads still require `import M exposing (plugin head)`; once imported, the parser uses the declared `HeadSpec` identically across CLI, formatter, and LSP;
  - `watch`: module values, services, or tags (`Module.name`, `*.name`, `Module.Service`, `@maker`, `@cell`) whose call sites are passed to `check-calls`, merged with any `[package] watch` entries in `flick.toml`;
  - `derives`: qualified class names the plugin derives (such as `Meta.Codec`);
  - `attributes`: custom `@attributes` (`AttributeSpec { name, targets, doc }`) accepted on `AttributeTarget::Declaration`, `Variant`, and/or `RecordField` — either plain (`@rename`) or namespaced (`@pkg.prefix`). Unknown or misplaced attributes fail with `FLICK-S014` at the exact attribute span, and collisions with core/backend/`std`/other-plugin attributes fail with `FLICK-P044` (malformed specs with `FLICK-P036`). Hovering a plugin attribute in the editor displays its `doc`, owning package, and allowed targets;
  - `projections`: dotted non-reserved target-fact schema names (`namespace.name`, such as `ui.components`) that `project-facts` may emit after typechecking. Malformed or reserved compiler schemas (`flick.javascript`, `flick.typescript`, `flick.go`, `flick.interface`) fail with `FLICK-P036`, and collisions with another plugin fail with `FLICK-P044`;
  - `own_codes`: reserved for `std`'s compiler-owned diagnostic codes; external plugins declaring `own_codes`, colliding with `result` or `std` heads, conflicting with another plugin's syntax for the same head, or supplying malformed specs are rejected (`FLICK-P036` / `FLICK-P044`);
- `collect(blocks)` learns from all its blocks of a group (the project's
  sources, its tests, or a package), in the order of their modules' names
  and places, and gives a state of bytes;
- `publish(state)` gives what the blocks of other modules and groups may
  ask of a group's state: names of modules, each with bytes, as a table's
  columns. Every group publishes before any block expands, so a module of
  the tests sees what the sources published;
- `expand(block, state)` gives the code of one block, or what it finds
  wrong at spans of the block.

A block inside the user's code of another, as `subcommand cli "x" { … }`
in a `cli` block, is expanded after it, in a round of its own: `collect`
learns from the blocks of a round together, and a block nested in more than
eight is `FLICK-P036`.

Editors also ask a plugin about its blocks, even ones that do not expand:
`complete(block, state, offset, member)` gives what to insert at an offset
(an empty list leaves the user's code to the usual completion; `member`
says the user typed `name.` there, the `.` not in the block, and the
compiler answers `published` as while the block expands; there
`in-scope(ns, fits)` gives the values or types in scope of the block's
module, by the names it writes them with, and with `fits`, a type written as
the module writes it or with names qualified in full (`Prelude.PureCodec
Prelude.BigInt UserId`), only the values whose type instantiates to it;
while a block expands it gives none), `hover(block,
state, offset)` what a span means, and `highlight(block, state)` the spans
of the plugin's own words, as keywords or parameters.

The formatter asks `format(block, state)` for the layout of a block: pieces
of the plugin's words, new lines, a level in or out, and holes, the user's
code, which the formatter lays out as any other. The compiler writes the head
before them, `{` before a layout that starts in the body, and `}` after it,
and keeps the layout only when the declaration parses back to the same code.
Without one, or for a block with comments other than `///` lines, the block
stays as written, its lines moving with its head. `flick fmt` asks the plugins
of the project's packages, an editor those its analysis loaded.

A block shows its head; its `place`, an expression or a declaration; its
text, from its first argument (or from the body, without arguments) to the
closing `}` or its end; `body`, where the body starts in that text (its
length without one); and the tokens of the arguments, the body and the rest,
`{` left out. All spans count from the start of the text. The user's code in
it, the holes, is parsed by the compiler: `parse-expr(start, end)`,
`parse-type`, `parse-pat` and `parse-decl` give the longest expression, type
or pattern from `start` on, or the declaration there, with the layout of
where it stands in the file; `parse-body` gives a body as after the `=` of a
`let`, the lines of a block when it starts a line of its own; `parse-lines`
gives the same body with the lines under a call as its arguments, one
whole expression each, and the arena stands for its hole with `lines`. A block also
shows `module`, the module it is in, and for a declaration right below a
signature, `signature`: its text and tokens, spans counting from its start.
Code with a type of the signature, `signed(span)`, takes it from the module;
without one, the signature stays where it is, above what the code declares.
An expression that is the whole body of a `let` of the module sees the
signature of that `let` too, but its code takes no type of it.
`literal-of(name)` says whether the type `name`, as the module writes it
(`Role`, `Roles.Role`), is an enum the module declares or imports, and gives
its base type, `String` or `Int`: the types are not checked yet, so a
plugin asks before it writes code for one. `published(name)` gives what the
same plugin published of `name` as the module writes it (`Users`,
`Schema.Users`): a name of the module itself or of one it imports, and
`published-names()` every name it answers. A kept expansion that asked holds
only while the answer stays the same.

The code of a block that is an expression is an expression; that of a
declaration is declarations, which take the block's place among the module's
and are the module's like any other: exported with `exposing`, seen by its
importers, a signature above the block for the first of them with its name.
A `let` or a signature may declare a companion `Users.table` of a type
`Users` of the module, exported with the type and named `Users.table` by
importers; the `///` lines above a declaration's block are the block's
`docs`, which the plugin gives to what it declares. Going to the definition
of a generated name goes to the span the plugin gave its declaration, the
user's name in the block or the whole block, and renaming one is renaming
it in its block.
The code is an arena of core syntax, each node after the nodes it refers to
and with the span of the block it stands for:

| Kind | Nodes |
| - | - |
| expression | name, number, text, boolean, unit, application, lambda, record, record spread (`{ ...base; f = v }`), field, list, tuple, annotation, hole, concatenation (`a ++ b`), `match` with guards, `if`, `task { … }`, `provide l1, l2 { … }`, a block of statements and its value, a body with a module open |
| type | name, application, record, function (pure or effectful `a ->{s; e} b`), tuple, type-level text (`"name"`), `_`, `forall`, row (closed `{A, B}` or open `{A, B \| r}` / `{r}`), captured (`T^c`), hole, a type of the signature |
| pattern | variable, wildcard, constructor, record, tuple, hole |
| declaration | `let`, signature, `type alias`, `type` with constructors and `deriving` (maybe `unboxed`), `type error` with constructor fields and `deriving`, `service` / `effect` with operations (`tail` / `abort` / `control`), `class` with optional context and functional dependencies, `instance` with members, a group of several or none, documentation of one, a function with the value that reads a constant given to it, hole |

The compiler checks the arena before it uses it: names must lex as names,
numbers be finite, holes lie in the body and not overlap (except that a
pattern hole may be one word of an expression hole, which it binds there), an
expression or a declaration be used once (a type may stand in several places,
as in a signature and an annotation, and a pattern too, as the props of a
component its setup and its render bind), and its size and depth are bounded. A block
is only the body of a `fun` or a `let`; its statements are `let`s,
signatures, holes of them or expressions, and a hole of a declaration there is
a `let` or a signature of the user's. A body with a module open names the
module by its path: in the body, a name the module exports is that one,
before the names of the file, unless a local hides it; no source writes
this form, which is how a block brings the names of its library into
sight. With the type of a child, a call in that body gives a last parameter
that is a list of the type element by element: each argument from that
parameter on is one, none is the empty list, one argument that is a list is
the list itself, and a list literal is refused (`FLICK-T073`). With a
function to apply values through, matching values are passed to it. With a function of a list of the
child, a body of lines with more than one expression line is that function
applied to the list of them, after the statements, and a statement after
the first of them is refused (`FLICK-T085`): a `ui` of the lines `a` and
`b` is `Ui.fragment [a, b]`. A whole number is
an integer literal, of any numeric type its use asks for; a declaration
block whose group is empty declares nothing. A function in a
plugin's code needs no signature: its type is inferred. The arena version is the version of the interface:
`flick_plugin::VERSION`, the version of the package `flick:plugin` that
`flick-plugin/wit/plugin.wit` declares. Build
a component with the `flick-plugin` of the compiler it runs in. A component
built for another version does not load: the import that exposes its heads
is `FLICK-P035`, naming the version it was built for and the one the
compiler speaks, until it is rebuilt.

## Checks with types

A plugin's code is checked like the user's, so a mistake there is reported
on what it stands for. What only the types show, such as a field a record
lacks, the plugin says itself after checking: each `_` of its code, a type
the checker infers, is a fact with the span the plugin gave it, and `check`
gets them, the type as written (`shown`), qualified with aliases expanded
(`exact`, none while it has errors or unknowns), the exact base type of an
enum (`literal-of`, `String` or `Int`) and, for a closed record, its fields. `check` only adds errors; a block whose code has no `_` is not
asked. An editor's `hover` gets the same facts, so a plugin can show the type
of what its block names, as `codec` shows a field's over its label.

```rust
fn check(&self, block: &Block, _: &[u8], facts: &[Fact]) -> Vec<Diagnostic> {
    facts.iter().map(|f| Diagnostic::error(format!("`_` is `{}`", f.ty.shown), f.span)).collect()
}
```

## Checks of calls

A package may watch calls of names, not only its own blocks. `watch` of its
`[package]`, beside `plugin`, names them, each `Module.name`,
`Module.Sub.name` or `*.name` for the name in any module. It may also name a
service, `Module.Service`, and a tag, `@maker` or `@cell`; what the plugin
is told of those is below.

```toml
[package]
name = "limit"
version = "1.0.0"
plugin = "limit.wasm"
watch = ["Limit.positive", "*.parse"]
```

`check-calls` then gets every place of a checked module that applies one of
them, with what the checker found there: the module and name applied, the
span of the application, whether it stands in code a plugin wrote, and for
each argument where it is written, its type as `check` sees it, the constant
it folds to, if any, and whether it is written as a `fun`. A call that
gives a constant also carries how the constant is read: for the `parse` of
an enum, its literals; for a function the code of a block declared with the
value that reads its constant (`Decl::Checked { by, decl }`), the syntax and
resolved references of that value, as the check of a refined type reads the
argument of its `parse`. The plugin interprets those facts. Every span is of the
module's own file, inside a block as well as outside one, so a diagnostic
comes back at the code the user wrote.

Each place that names a watched value, applied or not, is a place too, with
read-only `binding` facts and no arguments: the module and the name of the
top-level value it stands in (none for a function), the span of that
declaration, whether its scheme takes a dictionary, whether the reference is
inside a function, and the count of arguments it is applied to. An applied
name is so two places: the application, with its arguments, and the name,
with its `binding`. These facts do not change type inference.

A watched service that the signature of a top-level function names is a place
too: at the function's name, with no arguments and with `binding` saying
which function it is and, in `gives`, the type it gives when all its arrows
are applied.

A plugin may also watch a tag, the attribute that marks values of a kind, as
`@maker` might mark a resource factory. Each place inside a
function that names a value the tag reaches, itself or through the functions
it calls, is then a place with `tagged`: the tag, the name as written, the
marked value it ends at, and in `inside` the functions around the place from
the nearest outwards, each with the services of its arrow and whether its
row is open. The task of a handler runs later, so the functions around a
`task` are not around what is inside it. A function that needs a service
marked `@owner` reaches nothing to those that name it: what is made under
such a service belongs to its handler.

A watched service is also a place where the function expected names it and
the code given there asks for more: a service or an error its row does not
allow. The place carries `lacking`: the function expected, what is not
allowed as the compiler words it, the services as shown and by qualified
name, and the errors. The compiler refuses such code itself (`FLICK-E002`);
an error the plugin gives at the span of the place stands for the
compiler's, so the plugin can say where the code belongs.

The tag `@cell` marks a type whose values hold one value each. Where a
value that is no function would hold such a type at every type its
variables stand for, the compiler refuses it (`FLICK-T072`) and the place is
one with `tagged`: the tag, in `named` the value's type as shown, in
`reaches` the marked type, and nothing in `inside`; `binding` names the
value, if it has a name. An error the plugin gives there stands for the
compiler's.

```rust
fn check_calls(&self, calls: &[CallSite], state: &[u8]) -> Vec<Diagnostic> {
    (calls.iter())
        .filter(|c| !matches!(c.arguments.first().and_then(|a| a.constant.as_ref()),
            Some(Constant::Number(n)) if *n > 0.0))
        .map(|c| Diagnostic::error("it counts from one", c.span).with_code("L002"))
        .collect()
}
```

The plugin is asked once per module, with the calls of the names its
package watches and the state its `collect` made; a module with no such
call does not reach it, and a package without `watch` is asked nothing.
`check-calls` only adds errors: the call itself the compiler has checked
already. For example, `std` reports `FLICK-D006` for a constant that fails the check of its refined type.

## Target facts projections

A plugin that declares one or more schemas in `metadata().projections` may
export `project-facts(facts)` to emit per-module `TargetFacts` projections
after typechecking succeeds:

- `facts` (`ModuleFacts`) carries the module's name, each of the plugin's
  expanded blocks paired with its inferred `_` type `Fact`s (`BlockFacts`),
  the group's `collect` `state`, and the module's watched `CallSite`s.
- Each returned `ProjectionFact { schema, version, payload }` must name a
  schema declared in `metadata().projections` with a valid `major.minor.patch`
  version and at most one entry per schema per module; undeclared, malformed,
  reserved, or duplicate entries fail the module with `FLICK-P036`.
- Validated projections are stored on `Compiled.projections` (and persisted in
  `ModuleCache` and `ModuleStore`). When preparing a backend `BuildRequest`,
  the host automatically attaches every module projection whose `(schema,
  version)` matches an entry in the backend's `descriptor.projections` as a
  content-addressed `InputKind::TargetFacts` input
  (`projection/<schema>/<version>/<sha256>`), deduplicating identical payloads
  across modules and feeding into the backend build cache key.

## Derives

A class marked `@derive` is derived by a plugin: that of the class's
package, or of the package the attribute names, `@derive std`.

```flick
@derive
class Arbitrary a =
  arbitrary : a
```

A type that names such a class in `deriving`, maybe with arguments
`deriving Arbitrary { depth = 3 }`, and a `deriving instance Arbitrary
(Shapes.Shape)` for a type of another module of the package, call
`derive(target, class, args, module, state)` of the plugin:

- `target` is the type's declaration (`Block`, with `decl.module` and `decl.docs` skipping intervening `@attr` lines), plus deterministic declaration metadata at spans relative to `decl`:
  - `name`, `name_span`, `params`, `param_spans`, token-normalized `kinds`, `modifiers`, `deriving`, `deriving_spans`, `visibility` (`PublicConstructors`, `Opaque`, or `Private`), and leading `attributes`;
  - `cases`: each constructor's `name`, `span`, `name_span`, `docs`, `attributes`, existential/GADT `constraints`, `fields`, optional GADT `result`, `literal` span and decoded `literal_value` (`String` or `Int`), `refined`, and `constrained`;
  - `alias` (the type a `type alias` stands for) and `wraps` (for a type over another whose constructor is its declaration's alone, such as a `refined type` or `unboxed type` whose constructor only generated code can name; its values come from `T.parse` and are read by `T.value`);
- `class` is the class's full name, `Pairs.Arbitrary`;
- `args` the `{ … }` after the class;
- `module` every type the module declares, with its visibility and metadata so a derive can check whether a field references a private or opaque type;
- `state` is the plugin's collected block state for the module's group.

The protocol gives each constructor field, alias, GADT result, and wrapped type as a
`Written` tree with source spans; `Signature.ty` has the same representation.
Read `Written.kind` (`Con`, `Var`, `Record`, `Tuple`, `Unit`, `Arrow`, `Captured`,
`Forall` with `vars`/`constraints`/`body`, `StringLit`, `None`, `Other`) instead of
re-parsing `Block.tokens`. Each field of `WrittenKind::Record` is a `RecordField`
(`name`, `name_span`, `span`, `ty`, `docs`, `source_index`, `attributes`): fields
are ordered canonically by UTF-16 label for deterministic caching while
`source_index` preserves 0-based source declaration order and `attributes` carries
each field's `@name args...` metadata with exact spans relative to the declaration.
Parameter kinds are token-normalized strings, so `Type->Type` and `Type -> Type`
are both `Type -> Type`. Derive caching keys deterministically on all metadata
fields (declaration, variant, and record-field attributes, `///` docs, visibility,
field types, module summary, state, and protocol version), and module check caches
also key on the active declared plugin attributes. Spans remain relative to the
declaration or signature for diagnostics and holes. Rebuild native plugins and
WASM components with `flick:plugin@0.7.0`; a component built for another version
is rejected with `FLICK-P035`.

This deterministic metadata is sufficient for third-party derives without exposing
compiler internals (see [W5 #471](https://github.com/bondiano/flick-lang/issues/471)
for the broader plugin/reflection roadmap):

- **Configurable codec derive:** declare `@tag` / `@meta.prefix` (declarations) and
  `@rename`, `@skip`, `@default` (record fields) in `metadata().attributes`, read
  them directly from `target.attributes` and `field.attributes` (as well as optional
  `args`), emit diagnostics at exact `attr.span` / `field.ty.span` / `field.span`,
  and inspect `target.visibility` plus `module` to refuse leaking `Opaque` or
  `Private` types.
- **CLI / form derive:** declare `@alias` (variants) and `@rename` (record fields),
  read `target.decl.docs`, `case.docs`, `case.attributes`, `case.constraints`,
  `field.docs`, and `field.attributes`, sorting record fields by `field.source_index`
  so generated `--flag` help and argument parsers follow the author's declaration order.

The plugin gives declarations, an instance and what goes with it, which
follow the type's declaration, or take the place of `deriving instance`.
Their errors are on the class in `deriving`. A type of another module is
named qualified, `Shapes.Square`, and its spans are no holes; the instance
is still the module's, under the rule of orphans (`FLICK-C006`).

A type the code of a block declares names its classes in the `deriving` of
that declaration, and each class's derive is called for it as for a
declaration of the module: the block is its `target`, and the fields of the
type are the types the user wrote in the block. A field the plugin made
itself has no span to give, and a class a plugin derives is then
`FLICK-P036`. The derived code goes with the block's own.

## Writing one in Flick

The CLI plugin in `plugins/cli/flick` implements block parsing, diagnostics, formatting, editor hooks and the `Cli.Value` derive in Flick. From the repository root, build `plugins/cli/flick/dist/component.wasm` and compare it with the linked Rust implementation through the CLI's plugin host.

```sh
flick --project plugins/cli/flick --offline build
cargo test --locked -p flick --features wasm-plugins --bin flick cli_flick_matches_native
```

A plugin project is a library with a dependency on `packages/plugin-sdk`, the `wasm/component` environment and `world = "plugin"` under `[target.wasm]`. `Plugin.Bindings` provides WIT types and imports from the compiler. `Plugin.Defaults` supplies default hook implementations. Implement the hooks you need in a module, then generate the entry module. This command, run from the repository root, prints an entry that delegates `metadata` and `expand` to `Demo.Hooks`. Save the output in the plugin project's `src/Demo/Entry.fl`.

```sh
cargo run --locked -p flick-wit -- --plugin-entry flick-plugin/wit plugin Demo.Entry Demo.Hooks metadata expand
```

For a plugin with several related hooks, define an instance of `Plugin.Author.CompilerPlugin` and expose its value as `plugin`. The SDK supplies a default for each of the 24 plugin and command methods. The `Hello.Guest` example overrides `expand` and inherits `emit`. Generate its WIT entry with this command from the repository root.

```sh
cargo run --locked -p flick-wit -- --plugin-class-entry flick-plugin/wit plugin Hello.Entry Hello.Guest
```

The generator emits the exact WIT name on each `@export`, including the commands of `flick:command/command@0.1.0`. For a backend, the same binding generator reads `flick-backend/wit` and the `backend` world. The backend contract includes `describe`, `check-target` and `generate`.

The `CompilerPlugin` methods `complete`, `hover` and `derive` take the plugin instance and a record from `Plugin.Requests`. A `CompletionRequest` carries `block`, `state`, `offset` and `member`. A `HoverRequest` has `facts` in place of `member`. A `DeriveRequest` carries `target`, `class_name`, `args`, `module_types` and `state`. A standalone `derive` hook takes the same record without the instance. The generator packs the five WIT arguments into that record. Set a [per-function limit](../project/) of five on the export itself.

`Plugin.Cursor` asks the compiler to parse user code. `Plugin.Quote` builds an arena and records the originating source span for each node. A span counts UTF-8 bytes. In `a😀b`, the final letter starts at byte 5 and UTF-16 index 3. Use `Plugin.Source.slice` to read text from a span. `Plugin.Ir.decode` reads the CBOR snapshot passed to `transform`. Use `type_at`, `module_at` and `walk` to traverse its types, modules and expressions by ID.

### Permissions, installation and browsers

During compilation, Flick checks exported effects and reachable compiler imports. The **authoring project** needs a nonempty entry in its own `[plugins.<package-name>]` table for each capability it uses. `ReadFile` requires `fs-read`, `Env` requires `env`, and `Fetch` requires `net`. To generate an effectful export, pass a hook argument such as `expand=Fetch` or `collect=ReadFile+Env`. At execution time the host checks each requested path, variable or network address against the **consuming project's** grants.

The library manifest names the distributed component and the project that builds it. Set `plugin-source = "."` when the library itself contains the guest sources.

```toml
[package]
name = "demo"
version = "0.1.0"
plugin = "dist/component.wasm"
plugin-source = "."
```

On `flick install`, the CLI builds available plugin sources in release mode for the current `plugin` world, checks the component type and records its SHA-256 in `flick.lock`. When the source project is absent, installation can use the shipped component or the copy in the store matching the lockfile. A package distributing a prebuilt component can pin `plugin-sha256` under `[package]`. Run `flick install --locked --offline` to verify the locked inputs and digests. Its dependencies and compiler backend must already be available locally.

The `flick new --from` command loads a prebuilt template component and checks its declared `plugin-sha256`. To scaffold from a source package directory, first build the guest and place it at the path named by `[package] plugin`.

The browser playground runs the standard library plugins linked into its compiler. Loading arbitrary third-party plugin components in the playground is currently unsupported. The `wasm/browser` environment lets applications run generated core modules with a JavaScript loader. [WebAssembly build outputs](../backends/#webassembly-build-outputs)

## Writing one in Rust

`flick new demo --template plugin` makes a library with a plugin: the module
programs import (`src/Tagged.fl`), the crate of the plugin (`plugin/`), the
explanations of its codes (`explain/`) and the script `flick run plugin`,
which builds the component `plugin.wasm` the manifest names with
`[package] plugin`. Its plugin is `tagged "name" { value }`, which stands for
`{ tag = "name"; value = value }`:

```rust
use flick_plugin::{
    Arena, Block, Builder, Compiler, Diagnostic, HeadSpec, Plugin, PluginMetadata, TokenKind, flick,
};

pub struct Tagged;

#[cfg(feature = "guest")]
flick_plugin::export!(Tagged);

impl Plugin for Tagged {
    fn metadata(&self) -> PluginMetadata {
        PluginMetadata {
            heads: vec![HeadSpec {
                head: "tagged".into(),
                module: "Tagged".into(),
                ..HeadSpec::default()
            }],
            ..PluginMetadata::default()
        }
    }

    fn collect(&self, _: &[Block], _: &mut dyn Compiler) -> Vec<u8> {
        Vec::new()
    }

    fn expand(
        &self,
        block: &Block,
        _: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Result<Arena, Vec<Diagnostic>> {
        let tag = match block.arguments() {
            [t] if t.kind == TokenKind::String => t.span,
            _ => {
                let message = "`tagged` takes its tag: `tagged \"name\" { value }`";
                return Err(vec![Diagnostic::error(message, block.whole()).with_code("T001")]);
            }
        };
        let mut body = block.body();
        let value = body.expr(compiler).map_err(|d| vec![d])?;
        let mut b = Builder::new(block.whole());
        let record = flick!(b, { tag = #tag; value = #value });
        Ok(b.finish(record))
    }
}
```

`flick!(b, code)` builds the code it is given, written in Flick, when the
plugin is compiled; what is not Flick the arena holds is an error of
`cargo build`. `#x` and `#(expr)` put a value of the plugin in place, by
where it stands:

| Value | In an expression | In a type |
| - | - | - |
| `Span` | the user's code there, a hole | the user's type there |
| `&str`, `String` | a text | a type-level text, as in `Record.Label "x"` |
| `Name("M.f")` | a name | a name |
| `Wildcard` | — | `_` |
| a `NodeId` built before | that node | that node |

`#(..xs)` puts each item of a collection in a list, in the arguments of an
application or in the fields of a record (`(label, value)` pairs);
`flick!(b @ span, code)` gives the nodes their origin, and
`flick!(b, type T)` builds a type. Fixed names are written as they are:
`flick!(b, Cli.flag (Record.label : Record.Label #field) { aliases = [#(..&aliases)]; help = #help } #multi #spec)`.
Code that starts as a declaration builds one, its name written or
`#(expr)`: `flick!(b, let #(name) x : Float = f x)`, `flick!(b, size : Int)`,
`flick!(b, type alias #(name) = { #(..fields) })`,
`flick!(b, type Color = Red | Rgb Float Float deriving Show)` and
`flick!(b, instance Show #(Name(t)) { let show _ = #t })`; `b.group(ids)`
gives several, `b.doc(&block.docs, id)` documents one, `let #("Users.table")`
declares a companion, and a `Span` in a declaration's place is the user's.
`flick!(b @ name, let …)` declares it at the user's `name`, where editors go.
`flick!(b, unboxed type #name = #(make) Float)` declares a type of its own
whose values are its field's when the program runs. A constructor named
`Meters$Make` is one only generated code can write, and only the code of
the plugin that declared it may name it: another plugin's code that does is
`FLICK-P036`, and the type leaves its module opaque. The block's own
functions are then the only ways into the type and out of it.

A block is read with a cursor over its tokens, `block.cursor()` from the
first or `block.body()` from the body: `eat(":")`, `ident()`, `strings()`,
`rest()`, and `expr(compiler)`, `ty`, `pat` or `decl`, which ask the
compiler for the user's code from the next token on and go past it.
`block.arguments()` are the tokens of the head's arguments, and
`block.docs_above(offset, " ")` the `///` lines above what starts at
`offset`. `Plugin::format` gives `Piece::Text`, `Line`, `Indent`, `Dedent`
and `Hole(hole)`, a hole as the cursor's `expr` and `ty` find them.

The template's tests show what the plugin makes of a block, through
`flick_core::plugin::testing::expand`:

```rust
let found = expand(&Tagged, "module M exposing (x)\n\nimport Tagged exposing (plugin tagged)\n\nlet x = tagged \"a\" { 1.0 + 2.0 }\n");
assert_eq!(found, [Ok("{ tag = \"a\"; value = (1.0 + 2.0) }".to_owned())]);
```

In a program, `flick expand` prints the code each block of the project, or
of the files given, stands for, the user's code in place. Built with
`crate-type = ["cdylib"]`, the `guest` feature of `flick-plugin` and
`--target wasm32-wasip2`, as the script does, the crate is a component.

## Files of other languages

A plugin may also turn a file of another language into a module. Its package
says which extensions, beside `plugin`:

```toml
[package]
name = "protos"
version = "0.1.0"
plugin = "protos.wasm"
load = ["proto"]
```

Then `import App.User` finds `App/User.proto` when there is no `App/User.fl`,
and the plugin's `load(path, bytes)` gives the module's declarations, each at
the span of the file it stands for: the project checks and imports them as
its own, the module exposes all of them, and the editor goes from a use to
that line of the file, and sends the server the file's edits once the
server registers the extension. What the plugin finds wrong is at the file's
spans under its own codes. The code names std and the Prelude by their full
names; it cannot import another module of the project yet, the file must be
UTF-8 text, and a `.fl` file of the same module beside it is `FLICK-R002`.

## Rewriting the IR

A plugin whose package says `hooks = ["ir"]` gets the IR of the project's
modules, a `Program` of the compiler's IR as CBOR without the built-in
modules but with where they declare each lang item, after the checks of
effects pass it and before the build optimizes
it, in `flick build`, `run` and `test`, never in `flick check` or the editor.
Its `transform` gives the program the build compiles instead. The compiler
checks it for form and type consistency (`0.28.0`): the version of the IR,
every module of the build and no other, the lang items as it got them, every
local bound where it is used and with a name of letters, digits, `_` and `$`, every
global of a module there is, every span of a file the build read, well-formed IR types and type argument counts, and
agreement between layout type annotations and the terms they describe
(constructor operands, binders, calls and results; erased nodes without
annotations stay valid); anything else is `FLICK-P047`, naming the plugin. A build it rewrote says so with the note
`FLICK-P048`: what the program does is then the plugin's to answer for,
outside Flick's checks and its model of the language. Each version of the IR is a breaking change for such a plugin until
the IR is stable.

### Evidence for a rewrite

Such a plugin may also send evidence that each part it changed gives the same
value as before. Flick checks the evidence, and takes the program only if all of it
holds. The note `FLICK-P048` then names the functions, and says whether an earlier
plugin rewrote the program without evidence. If a part has no evidence that holds,
or if the program differs in a part that the plugin did not name, the build warns
with `FLICK-P047` and goes on with the program it had. The same happens when a new
part calls the function that it stands in, directly or through other functions: the
new program might never end. A new part also has to be written as the compiler writes
one: for example, it binds each name once, calls only what other modules export, and
has a type on each expression that agrees with those around it. Some forms are not
taken in a new part at all, such as a loop, a variable or a handler of operations.

The plugin cannot choose what counts as evidence: it sends a proof, the steps of a
computation with numbers, the states of a [machine](../machine/) whose step it
replaced, or asks Flick to try every case. The bytes are described in
[rewrites.md](https://github.com/bondiano/flick-lang/blob/main/docs/formal/rewrites.md#9-what-a-plugin-gives-back).

### A result in a file

A plugin that searches for better code may take long, or ask something that is not
there on every machine. A project can keep what it found:

```toml
[plugins.meta]
frozen = "optimized/meta.run"   # from the project's root
```

`flick build --freeze` runs the plugin, and writes the file if the evidence holds.
Commit it. From then on `flick build`, `run` and `test` take the result from the
file and do not run the plugin. They check all of the evidence again, so nobody has
to trust the file.

The file is for one program and for the plugin that made it. After any edit of the
project's code, with another version of Flick or with another version of the plugin,
it is old: the build warns with `FLICK-P047`, does not run the
plugin, and compiles the program as you wrote it. It does the same when there is no
file, or when it is damaged. With `frozen-required = true` the build stops instead,
which suits a release build.

`--freeze` also writes that the plugin found nothing to replace. Nobody can check such
a file, so a build that uses it says so in a note, `FLICK-P048`, with the reason that
the file gives. It also passes with `frozen-required = true`. So look at a change of
this file as you look at a change of a lock file: it cannot make the program wrong, but
it can keep it slow.

A project's tests are not a part of that program, so `flick test` uses the same file.

## Rewriting what a build writes

A plugin whose package says `hooks = ["emit"]` beside `plugin` gets the files
`flick build` writes before it writes them: each path in the output
directory and its text, the emitted files of each module with their `.map`
companions when the build writes maps, and the `.iface` that sums up its types.
Its `emit` gives the files the build writes instead; the plugins of several
packages run one after another in the order of `[dependencies]`. A plugin that
changes an emitted file it got with a `.map` gives that `.map` changed too, or
the build keeps the files as they were and reports `FLICK-P046`; a file without
a map may change alone. Only `flick build` asks: `flick run` and `flick test`
build without it, so a plugin that changes behavior tests it itself.

## Disabling a plugin

A project may refuse part of a plugin it gets, the compiler's own included, in
the same table: `disable` names heads of blocks and classes the plugin derives.

```toml
[plugins.std]
disable = ["sql", "Cli.Value"]
```

A block of a disabled head and a `deriving` of a disabled class are `FLICK-P042`,
at the block's head or the class, with the manifest's line beside it, in
`flick check` and in the editor alike.

## Reaching outside

A plugin reaches nothing but its blocks unless the project that uses it
grants more in its `flick.toml`. For example, an application may grant the SQL plugin access to these resources.

```toml
[plugins.sql]
fs-read = ["schema/", "db/extra.sql"]   # from the project's root: a directory and what it holds, or a file
net = ["db.example.com", "localhost:8080", "[::1]"]  # a host at any port, at that one, or one IPv6 address
env = ["SQL_TOKEN"]
```

`collect`, `expand` and `derive` ask through the compiler:
`compiler.read_file("schema/users.sql")`, `compiler.env("SQL_TOKEN")` and
`compiler.fetch(&Request { method, url, headers, body })`, which give the
bytes, the value (`None` when it is unset) and the `Response { status, body }`.
What the project does not grant is `ReachError::Denied`, and
`FLICK-P038` on the block, naming the line to add, whatever the plugin makes
of the error; a path with `..` or a root is never granted, nor is a URL
other than `http` or `https`, or one with `user@`. An IPv6 address is
written in brackets, `[::1]` at any port or `[::1]:8080` at that port. It
is matched in canonical form, so `[2001:0db8::1]` and `[2001:db8::1]` are
one host; that grant does not cover a different address, an IPv4 host, or
a zone such as `fe80::1%eth0`. The port is the digits as written, so
`[::1]:080` is not `[::1]:80`. A database is reached the same way, over HTTP
or through a schema the project commits; the compiler has no drivers. Blocks
of a library's modules reach nothing, and neither do `complete`, `hover`,
`highlight` and `format`.

An answer over HTTP is kept as a snapshot, the JSON file
`.flick/plugin-snapshots/<package>/<hash>.json` in the project, which is
committed: the hash is over the method, the URL and the body. Headers are
not part of it, so a token goes in a header, never in the URL; a changed
header changes no snapshot. A run asks
the network only for a request no snapshot answers, follows no redirect,
waits at most 30 seconds and takes at most 16 MiB; an answer with a status
of 500 or more is not kept. With `--offline`, or `CI` set, and in the
editor, a request no snapshot answers is `ReachError::Offline` and
`FLICK-P039`. Deleting a snapshot fetches the answer again. Files and
variables are read as they are on each run.

## Limits and caches

Each call runs in a fresh instance with a budget of fuel and 64 MiB of
memory, and every import but the compiler's traps: a plugin that spins or
takes all memory is stopped. Release builds of `flick` run components; a
build without the `wasm-plugins` feature says so.

Since calls are pure, their results are kept: in memory for an editor
session, and in the user's cache directory, keyed by the plugin (its
package and the hash of its component), the block's text and where its
body starts, and the state collected. A second build calls no plugin; a
changed block costs one `collect` and one `expand`; a new block changes
what `collect` learns, and every block of its group is expanded again.
A kept result also records the hash of each file, variable and snapshot its
call reached, and holds only while each is the same; the build cache counts
them too. `FLICK_PLUGIN_TRACE=<file>` appends a line for each call a plugin
answers.

## Diagnostics

| Problem | Diagnostic |
| - | - |
| the plugin a module imports cannot be found or loaded | `FLICK-P035` on the import |
| a plugin refuses a block, fails or gives code that does not fit | `FLICK-P036` on the block, or at the span the plugin names |
| an error the plugin gives under its own code, such as `L001` | `<package>/L001`, as `std/L001`, at the span it names |
| an import of a head of `std`'s plugin from another package | `FLICK-P044` on the import |
| an error in the user's code inside a block | the usual one, at that code |
| an error in the code a plugin gave | the usual one, on the code it stands for, with a note naming the plugin |
| what a plugin's `check` finds | `<package>/X001` at the span it names; `FLICK-P036` when `check` fails |
| what a plugin's `check-calls` finds | `<package>/X001` at the span it names; `FLICK-P036` when it fails, at the first call it was asked about |
| a plugin reaches a file, a variable or a host the project does not grant | `FLICK-P038` on the block |
| an offline run has no snapshot of the answer a plugin asks for | `FLICK-P039` on the block |

A span of the whole text of a block is the whole block, its head with it.
A plugin's code is capital letters and three digits; the compiler puts the
package before it, so a plugin cannot speak for another.
`flick explain std/L001` shows `explain/L001.md` of the package. A
diagnostic with a code may be a warning or a note,
`Diagnostic::warning(message, span).with_code("L010")`, and carry fixes,
`.with_fix("rename it", edits, safe)`, whose edits replace spans of the block;
`flick check --fix` applies the safe ones. One without a code is an error, and
`FLICK-P036`. Warnings about generated code are not reported, and fixes that
would edit it are dropped.

## Plugins of the VM

A plugin of the VM extends [`--target vm`](../vm/#vm-plugins) rather than the compiler: it adds
intrinsics, host functions and preparation passes. It is a component of one of
the `flick:vm-plugin@0.2.0` worlds
([`flick-plugin/wit/vm/vm-plugin.wit`](https://github.com/bondiano/flick-lang/blob/main/flick-plugin/wit/vm/vm-plugin.wit)):

- `vm-plugin`: imports nothing but its own types (pure / sandboxed plugins);
- `vm-async-plugin`: imports `host-clock` (`Capability::Clock`) and `host-tasks` (`Capability::Plugins`);
- `vm-desktop-plugin`: additionally imports `host-window` (`Capability::Window`), `host-input` (`Capability::Input`), and `host-graphics` (`Capability::Graphics`).

The optional `host-document` interface of the desktop world also requires
`window`, `input`, `graphics` and `process`. The loader checks these grants
before `main`. Opening a document also requires a live OS host with those
grants in the current run. The deterministic host cannot launch a renderer.
The host runs `flick-zgui` beside its executable or uses the
absolute path in the host's `FLICK_DESKTOP_BIN`. Neither the manifest nor
the guest can supply a command. No C FFI grant is needed.

`open(title)` starts one renderer and returns a fresh attachment ID.
`commit(owner, batch)` and `receive(owner)` each return a wake key.
Read its version before `poll(owner)`. If there is no reply, park on that
version and retry on wake or a stale version. Only one request may await a
reply. A successful commit returns the byte `+`. Input carries a copied
event. An empty reply signals window close. The renderer protocol frames
each request and reply with a little-endian 32-bit byte length. An empty
request waits for input. A frame may contain at most 1 MiB and a reply
at most 16 KiB. A reply starting with `-` reports an error.

`close(owner)` revokes the attachment and wakes a pending wait. A repeated
close returns false. Plugin failures initiate bounded LIFO scope cleanup.
The VM releases the renderer when it detaches the session bridge even if
the component trapped. For plugin images, `FLICK_MEMORY=run.json` records
the VM heap and host table counts in `teardown.heap_objects` and
`teardown.native_handles`. The latter counts entries in the native service
table. Check renderer process exit separately.

Every world exports `describe`, `invoke-intrinsic`, `invoke-host-function`
(returning `call-outcome::{ready, suspend}`), `poll-task`, `cancel-task`,
`run-pass`, `hot-intrinsic-wasm`, and `adopt`, `take` and `release` for its
buffers. Host functions that return `suspend(task-id)` park the calling Flick
fiber on the VM's `HostWakeHub` without polling or spending fuel until the
registered wake fires (or `cancel-task` runs on fiber interruption). A Rust
crate builds one with `flick-plugin` (`vm-guest`, plus `vm-guest-async` or
`vm-guest-desktop` for host-importing worlds): it implements
`flick_plugin::vm_guest::Plugin` and exports it with
`flick_plugin::export_vm_plugin!`, `export_vm_async_plugin!`, or
`export_vm_desktop_plugin!`, as the fixture
[`vm/tests/plugin-fixture`](https://github.com/bondiano/flick-lang/tree/main/vm/tests/plugin-fixture)
does.

A program binds its functions with `foreign`, `from "plugin:<id>"` and the
function's name: `foreign pure` binds an intrinsic, a `foreign` without a
mode a host function. The binding has the function's name, and its type is
the signature the plugin declares, as the compiler shows it:

```flick
module VmFixture exposing (hot_mix, host_greet)

hot_mix : Int -> Int -> Int
foreign pure hot_mix from "plugin:vm_fixture" "hot_mix"
  arity 2

host_greet : String ->{IO} String
foreign host_greet from "plugin:vm_fixture" "host_greet"
  arity 1
```

The VM links the plugins to a program before anything runs. A binding of a
plugin that is not loaded, of a function the plugin does not declare, or of
another type than the plugin declares fails to link, naming the binding and
the plugin. A `.fvm` image keeps the interfaces of exported names only, so a
binding an image calls is exported. Values cross the boundary in the value ABI `flick.vm-plugin`
0.1.0, a table of the form a backend's `descriptor.value-abi` has: `Unit`,
`Bool`, the integers and floats and `String`, copied in and out, and
`Bytes`, as buffers in the plugin's memory. A record whose fields are
`Unit`, `Bool`, integers or floats crosses as a parameter: the plugin
declares it as the compiler shows it, its fields sorted by label, and gets
its fields one by one in that order. The sample
[`vm/tests/plugin-bytes`](https://github.com/bondiano/flick-lang/tree/main/vm/tests/plugin-bytes)
binds `mix : Mix -> Bytes -> Bytes`, which its plugin declares as
`{ offset : Int; scale : Int; stride : Int } -> Bytes -> Bytes` and gets as
three `Int`s and a buffer. Lists, tuples, variants, functions, records of
other fields and records as results do not cross; a plugin whose signature
names one is refused when it loads.

A buffer, `{ handle, len }`, names bytes the plugin keeps. A call gets
`bytes(buffer)` when the VM lends it bytes the program still holds: the
plugin reads them in place and must not change them. It gets
`owned-bytes(buffer)` when the VM moves bytes nothing else in the program
holds: the plugin may change them in place and return them. A result's
bytes always move to the VM. The glue of `vm-guest` gives a call lent bytes
as a borrowed `Cow` and moved ones as an owned one, so a plugin that changes
lent bytes copies them first, and the program never sees bytes change after
it passed them. The Engine keeps a view of a buffer as the program's
`Bytes`: bytes the program made are copied into the plugin (`adopt`) the
first time they cross, a buffer the plugin made is copied out (`take`) the
first time the program reads its bytes, and a call copies none. Reference
copies each argument's bytes into a buffer moved to the call and a result's
out of it. The buffers of bytes the program dropped end at the plugin's next
call (`release`).

`Plugins::boundary_calls` and `Plugins::copies` of a run's `Linked` count
the calls that crossed and the copies of `Bytes` and `String` payloads. On
the Engine, a run of the sample copies its buffer into the plugin once
however many calls it makes, and a buffer the plugin made with `filled` and
the program only passes back is never copied; on Reference each call copies
its bytes in and a result's out. A `String` is copied into a call and out of
it on both tiers.

| Tier | Intrinsics and host functions | Passes | Hot intrinsics |
| - | - | - | - |
| Reference | called through the component | not run: Reference prepares no bytecode | — |
| Engine, `--native off` | called through the component | run on the prepared bytecode | — |
| Engine, `--native on` | called through the component | run before regions compile | called inside a native region |

A pass gets the prepared bytecode as the VM's CBOR of it and returns the
same encoding; its form follows the VM's revision. The VM runs each pass
twice on the same input, refuses it when the two outputs differ, and checks
what it returns with the bytecode verifier; either refusal names the plugin
and the pass. Passes run in the order the plugins were loaded.

An intrinsic over `Int`s and records of `Int`s may also ship as a core wasm
module that exports it, which a native region of the Engine takes in as one
of its own functions instead of crossing into the component. Its `i32`
parameters are the `Int`s and each record's fields, in the order of their
labels: the fixture's `hot_area : { height : Int; width : Int } -> Int`
exports `hot_area (param i32 i32) (result i32)`, height first. The module may
define types, functions and exports only, so it computes and does nothing
else; each call has a budget, and a call that spends it bails out to the
interpreted Engine, which calls the component. Byte buffers do not reach a
hot intrinsic yet (#2182).

A component is pinned as an official backend is: `component.wasm` beside
`vm-plugin.json`, which records its id, version, sha256 and the range of
`flick:vm-plugin` it speaks. `just update-component vm-fixture` rebuilds the
fixture reproducibly, and `just check-component vm-fixture` checks that a
rebuild gives the same bytes. The VM refuses a component whose bytes,
identity or interface differ from its pin. Each component gets one instance
with 64 MiB of memory, keeping its state between calls, and a budget of fuel
for each call. Without the capability `plugins`, the sandbox loads no plugin
and a linked program calls none.

The wasm32 build of the VM takes plugins as JS objects over components jco
transpiled (`run_image_with_plugins` of `flick-vm-wasm`, built with the
feature `vm-plugins`; `just vm-wasm-plugins` runs the fixture and the bytes
sample through it). A buffer crosses that bridge as its handle in JSON.
It runs Reference and the interpreted Engine, so it runs no hot intrinsic.

### A package that ships one

A library ships a plugin of the VM beside the Flick modules that bind its
functions: `vm-plugin` in its `[package]` names a directory inside it that
holds `component.wasm` and its pin `vm-plugin.json`. It is apart from
`plugin`, a plugin of the compiler, and a package may have both.

```toml
[package]
name = "vm-fixture"
version = "0.1.0"
vm-plugin = "package"

[project]
kind = "lib"
source-dir = "flick"
```

`flick run --target vm`, `flick test --target vm`, `flick build --target vm`,
`flick repl`, and `--attach` take the plugin of each dependency that ships one,
in the order of the dependencies (when the selected VM runtime includes
`vm-plugins`, such as `dev`). Before anything runs it checks each against
its pin (sha256, identity and range of `flick:vm-plugin`), checks that the
component exports `flick:vm-plugin/runtime@0.2.0` with its types and imports
only permitted host interfaces granted by the sandbox's capabilities, and links its functions to the program's
bindings. A failed check is `FLICK-P035`, naming the package and the check,
and nothing of the program runs. A git or url dependency is pinned with the
rest of its files by its `[[package]]` checksum in `flick.lock`; a path
dependency is guarded by its own `vm-plugin.json` SHA-256 pin at build, run,
test, and REPL load time, so a rebuilt component with its new pin changes the
next launch (and an unpinned rebuild fails until `vm-plugin.json` is updated).
`flick install` also records the hash of a path dependency's component under
`[[vm-plugin]]` in `flick.lock`, apart from the `[[plugin]]` of a compiler
plugin of the same package, and `flick install --locked` fails when the
component is another build. `flick run` and `flick test`
each link one instance of each plugin for the whole run; `flick repl` and
`--attach` keep one live instance per session across hot-swap `:reload`s; and
`flick build --target vm` embeds verified plugins and their pins into the
`.fvm` image (and `--exe` Quickbin), where `flick run app.fvm` re-verifies the
pin and applies `--capabilities`, `--allow-capability`, and
`--deny-capability` (see [the VM target](../vm/#manifest-options-targetvm)).
Without the `plugins` capability, no VM plugin loads.

The fixture is such a project, ready to run:
[`vm/tests/plugin-fixture`](https://github.com/bondiano/flick-lang/tree/main/vm/tests/plugin-fixture)
holds the app, and its `plugin/` directory the package `vm-fixture`: the
`flick.toml` above, the bindings in `flick/VmFixture.fl`, the pinned component
in `package/` and the Rust crate that builds it.

```sh
cd vm/tests/plugin-fixture
flick run --target vm --deny-capability ffi
# prepared: hello, vm, 159, calls 1 2
flick run --target vm --tier reference
# unprepared: hello, vm, 159, calls 1 2
flick build --target vm --out-dir dist
flick run --target vm dist/main.fvm --deny-capability ffi
# prepared: hello, vm, 159, calls 1 2
```

An embedder loads and links plugins with `flick_vm::plugins` (or
`flick_vm::image::link_image_plugins` for `.fvm` images carrying bundled
plugins); a runtime without `vm-plugins` refuses a plugin's call with
`FLICK-P012`.

## Commands

A plugin may also add commands to `flick`, which return plans the host
checks and carries out: see [Contributed commands](../commands/).

## Not yet

A plugin warns only from `check` or beside a refusal: `expand` gives code or
errors, not code and warnings. A
built-in module the file hides by an alias, as `import Other as List`, is
hidden from generated code too. `collect` sees the modules the run loads, so `flick check one.fl` gives it
fewer blocks than a whole build. A package is checked again in each build when
a plugin keeps a state of its blocks or publishes names from it, or when a
plugin loads some of its files: other blocks may ask about them. Any other
package with plugin blocks is checked once, until its sources or the component
of a plugin change.

### Source checks and refined predicates

`check-structure` receives the structure of a block's original expression and declaration holes, together with the project's lint thresholds. It can report warnings without type wildcards. Generated wrappers do not contribute to these facts. The UI plugin uses it for T036–T038 on `component`.

A refined call carries enum literals or an expression arena with resolved references. The refined plugin recognizes `Checks.*` and evaluates supported local predicates; an unknown result remains a runtime check. The host supplies no predicate verdict. Signature and derive inputs are parsed types, and a new version of the interface invalidates expansion caches; rebuild external plugins with the matching SDK.
