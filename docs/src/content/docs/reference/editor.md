---
title: "Editors"
---

## Language server

`flick lsp --stdio` is the language server. Its stdout carries only the
protocol; logs go to stderr. It runs the same analysis as `flick check` and
`flick build` over the project the document belongs to (the nearest
`flick.toml`), with the open buffers in place of the files. In a
[workspace](../project/#workspaces) a library's files are reported by the
library itself, and saving one checks the open members that depend on it
again; navigation into a path dependency opens its own files.

Hover and navigation follow unsaved edits in imported open modules, including
standalone files without `flick.toml`. Closing an imported buffer restores its
on-disk version for dependent requests.

| Request | Answer |
| - | - |
| diagnostics | exactly those of `flick check`, with their `FLICK-` codes, at UTF-16 positions, published when a document is opened, changed or saved; help lines follow the message, related spans (where an expected type came from) are `relatedInformation`, unused code is tagged `Unnecessary` |
| `textDocument/hover` | source signatures and `///` documentation for public and private values, at declarations and uses; module documentation on qualifiers such as `Sql`; inferred locals and values, SQL aliases, columns and parameters, on a keyword that opens an expression (`task`, `scope`, `match`, `fun` …) the type of the whole expression, on `await` and `ignore` the type of the operand (see [keywords in the editor](../syntax/#in-the-editor)); on `\|>` and `<\|` the value after the step, on `>>` and `<<` the function the composition makes, each with what the operator does; on the `.?` of an optional step the `Option` it takes off and what a `None` there does; declarations distinguish `type error` from `service`; on a placeholder `_` or `_1` of a section or an application, its type, which parameter of its owner it is, the owner's function type and the `fun` it stands for (`(_2 - _1) : Int -> Int -> Int` is `fun a b -> b - a`); the locals a section captures and the instance its operator uses (`uses the instance Eq Color`); on the operator of an operator section, its type, the `fun` and which operand it gives (`(10 /)` gives `/` its left operand); on the `fun` or the `(` of a function `FLICK-T097` shortens, the shorter form, its rule, its safety and the tokens before and after; on the `fun` of a function it leaves long, why: a comment inside, a pattern parameter, an unread parameter, one read inside another function, more than two parameters, numbered placeholders staying opt-in, or control flow, a record, or a compound expression |
| `textDocument/definition` | across modules; module qualifiers lead to their module header, members to their declaration; built-ins open as real read-only `.fl` files; installed packages use their published `.fl`, else `.iface`; companions lead to their type, class methods at a known instance to that instance; a field label leads to the field of the record type alias its record is, a label of a record no alias is shown to be to each record type with its fields |
| `textDocument/references` | every occurrence in the project and, for a name of a workspace member, in the members that depend on it by path; of a field, its declaration and each label of a record shown to be its alias (see [fields](#record-fields)); on a placeholder, the uses of its parameter in its owner, those of a nested section's own `_1` aside, which document highlights also show |
| `textDocument/rename` | the project's own values, types, constructors, class methods, locals and fields of record type aliases ([fields](#record-fields)), in `.fl` sources only, and in the members of the workspace that depend on the project; names of built-in modules and packages and service operations have no exact mapping and are refused; a placeholder is no name and is refused, with the hint to write its section as a function first and rename the parameter |
| `textDocument/completion` | items carry their `///` documentation and a snippet of a function's parameters, sorted locals first and, where the place expects something, [what fits it](#completion-order) before the rest; a value of a module the file does not import is offered as `Module.name` (built-ins need no import, a project module gets its `import` added); record fields after `x.` and after each `.` of an accessor `.a.b`, its label written or not, of the record its place gives (a later argument, as in `List.map .address. users`, a pipeline or an annotation), and after the `.?` of an optional step (`.address.?`, `user.?`, a bare `.?` in a pipeline) the fields of the record inside the `Option`, `?` triggering completion only there, module exports or service operations after `M.`, otherwise names in scope; SQL blocks offer tables, aliases, columns, parameters, clauses and functions; `sql table` columns offer the SQL types of the project's dialect, then the modifiers that are not written yet and do not conflict, after `as` Flick types and after `via` the codecs in scope whose type instantiates to the column's `PureCodec`, imported ones also as `Module.codec`; in a section, closed or not, the fields after `_.`, `_1.address.` or `_2.` of that parameter of the function the place expects (`users |> List.map (_.`, `List.map (_.) users`, `pairs (_1.id == _2.` offers the fields of parameter two), through `.?` steps; after `{ ..._1; ` the fields of the record not yet set; and, while writing a word that starts with `_`, the placeholders the section uses and the next index, so none is skipped |
| `textDocument/codeAction` | quick fixes of diagnostics that carry an edit: the closest name for a misspelt one, removing unused imports and definitions, exporting one unused top-level value, importing a missing class, `_` for an unused variable, the missing arms of a `match`, a `todo` definition of a missing function, the inferred type for a type hole; for a section whose holes name no function (`FLICK-S024`), the repairs to choose from, none preferred as each changes the meaning: number two `_` as `_1`, `_2` or make them one `_1`, give a `_` beside numbered placeholders the next index or `_1`, numbers with a gap renumbered from `_1` in their order, and `identity` for a hole alone; on `FLICK-T004` it inserts the inferred signature `name : T` right above the `let`, at its indentation, with effect rows, type variables, class constraints and names qualified as the module's imports allow; a binding the checker rejected gets none |
| `textDocument/codeAction` (refactors) | [convert a match to function clauses](#convert-a-match-to-function-clauses), add the signature of a `let` value; pattern match on a variable that is a block's result; qualify an imported name at every use, or drop a qualifier and import the name; extract the selected expression into a `let`; inline a local `let` into its uses; write `fun x -> x.a.b` as the accessor `.a.b`, when the parameter is a bare name read only as the path's root and no comment is inside, and an accessor as a function whose parameter no name in scope has, optional steps included (`fun x -> x.a.?b` and `.a.?b`); expand `.?` to `match`, the exact `match`es a rooted path with optional steps means; "read `.?label`" where the value before a step is an `Option` and "read `.label` without `.?`" where it is none, offered only as rewrites and never as fixes, since both change the type of the path; write a section or an application hole as the function it stands for, with parameters no name in scope has (`(_2 - _1)` as `fun a b -> b - a`, `(10 /)` as `fun x -> 10 / x`, `f a _ c` as `fun x -> f a x c`), the innermost one around the cursor and never unasked; shorten a `fun` not already reported by `FLICK-T097` to an anonymous or numbered section (`fun a b -> b - a` as `(_2 - _1)`, `fun m -> { ...m; a = m.a + 1 }` as `({ ..._1; a = _1.a + 1 })`) on demand, while simple canonical forms are quick fixes of `FLICK-T097`, the same edit `flick check --fix` makes; number a section's `_` as `_1`; write `fun x -> f (g x)` or `fun x -> x |> g |> f` as `g >> f` when each step is a name applied to names and literals, so making it runs nothing. The first step can also read a field path. For example, the editor can rewrite `\u -> String.trim u.email` as `.email >> String.trim`; write a composition from its other end, `f >> g` as `g << f` and back; write a section and the sections in it as functions; swap the two parameters of a numbered section bound by a `let` and of every call of it (`refactor.rewrite.signature`, offered only when each use is a call with both arguments, previewed as an edit across files); bind a selected part of a section that reads no placeholder by a `let` before its statement, `(_1 * (y + 1) + _1)` reading `captured`, so it is evaluated once when the section is made, offered only for what moves without a visible difference; for a `_` no parentheses own (`FLICK-S018`), the quick fix that wraps the operations it is an operand of in parentheses, `_ + 1` as `(_ + 1)` |
| `textDocument/formatting` | `flick fmt`: the canonical function forms the analysis of the open documents verifies, then the layout |
| `textDocument/codeAction` (`source.fixAll.flick`) | asked for with `only` `source`, `source.fixAll` or `source.fixAll.flick` (as on save with `editor.codeActionsOnSave`): every safe fix of the document, the shorter function forms of `FLICK-T097` included, made and checked again with the open documents until none is left, at most 10 passes, the text `flick check --fix` writes; one edit that names the document's version, so the editor drops it once the document has changed, and a fix checked against other text is left out; `source.fixAll.flick.canonical`, asked for by name or with `source`, makes the shorter function forms alone; `source.flick.project` makes the safe fixes of every source the project owns, its own files and no dependency's or built-in module's, as one edit whose changes name the open documents' versions and that the editor shows for confirmation first; with text selected, a `refactor.rewrite` makes the safe fixes whose edits lie inside the selection; `source.flick.workspace` makes them in every member of the workspace; `source.flick.migrate` renames the names spelled `_1`, `_2`, … as `flick migrate numbered-placeholders --write` does; each previewed |
| `textDocument/documentSymbol`, `workspace/symbol` | declarations, with constructors and methods under their type or class; workspace symbols match the letters of the query in order, over every member of the workspace |
| `textDocument/signatureHelp` | in a call `f a b`, the signature of `f` with the argument being written marked |
| `textDocument/typeDefinition` | the declaration of the type of the expression under the cursor |
| `textDocument/semanticTokens/full` | what each name is: module, type, constructor, function, variable, method, parameter or field label (`property`); the `.?` of an optional step is an `operator`; an accessor's `.` is no module path; a placeholder `_` or `_1` of an expression is a `parameter`; the operator of an operator section is an `operator` |
| `textDocument/foldingRange` | declarations, `match`, records, lists, embedded blocks and the run of imports |
| `textDocument/inlayHint` | the type of each `let` without a signature, a local function or an instance method among them, and of each stage of a pipeline written over several lines, and after a numbered section passed as an argument, its function type, as its parameters' order is not the order it reads them in |

Renaming a class method from its signature, an instance or a call updates
the class's signatures and defaults, instance implementations, explicit
imports and calls. Methods of other classes with the same spelling are
unaffected. Analysis errors, conflicting names in affected scopes and
unmapped generated implementations, explicit `C.dictionary` records, packed
module fields or static module contracts/arguments without an exact mapping
refuse the rename, including
in dependent workspace members.

### Editing patterns and calls

Place the cursor on the result of a call to start a `match` with a `todo`
for each constructor. If a match ends in `_ -> fallback`, **expand wildcard
pattern** can replace just the `_` with the remaining constructors.
For example, after a branch for `A`, a type with variants `A`, `B` and `C`
gets `B | C -> fallback`. Choose **Split match arm** to edit the two results
separately. **Merge match arms** joins adjacent unguarded branches that
have the same body and compatible bindings.

When a branch consists of a `match` on a name bound by its pattern, place
the cursor on the inner `match` and choose **Collapse nested match**.
For example, matching `x` against `true` and `false` inside `Some x` gives
the arms `Some true` and `Some false`. The action keeps inner guards in
order. It skips a guarded outer arm so the guard runs only once.

If a call expects `Int` and you pass `Option Int` or `Result e Int`,
**handle with `match`** inserts both arms and leaves a `todo` for the
failure case. **propagate with `?`** is available when the edited code
typechecks in the enclosing function or block.

When you define a missing function from its call, the signature includes
the expected return type if known. On an unbound type parameter,
**add missing type parameters** lists each missing name once in order of
first use. For example, `type Pair = Pair a b` becomes `type Pair a b = Pair a b`.
Review uses in other modules when changing a public type.

The quick fix for an unused `x` in `A x | B x` changes both bindings in
one edit. A missing-arm fix can add more than eight absent constructors.
When the search for nested cases stops early, the action title says how
many arms it will add in this step. On an unreachable pattern (`FLICK-T010`),
**remove unreachable arm** is available when the remaining code checks.

**Convert call to pipeline** turns `f a x` into `x |> f a` when moving
the input preserves evaluation order. **Convert pipeline to call** reverses
one stage. On the final callback in a block, **Convert callback to use**
moves its body into the rest of the block. **Expand use to callback**
writes the function explicitly again.

Select a single-line expression such as `x + y` to **extract function**.
The editor creates a local helper, passes the free scalar variables as
arguments and leaves the call in the same branch.

### Extract a record

In a record type alias or a constructor's record argument, select two or more
complete adjacent fields and choose **extract record** (`refactor.extract`).
For example, select `author_name : String; author_url : String` in
`type alias Post = { title : String; author_name : String; author_url : String }`.
The shared prefix gives the new field and type their names.

```flick
type alias Post = { title : String; author : Author }

type alias Author = { name : String; url : String }
```

Without a shared prefix, the editor suggests `details` and `Details` and
keeps the original field names. It avoids existing names, carries over the
type parameters the selected fields use and checks the edited module.
Comments next to the selection and attributes on the selected fields can
prevent extraction. Review callers in other modules, as the record shape
changes and the editor only edits the declaration.

### Finding unfinished code

Run **Find References** on a `todo` or `echo` expression to find uses of
the same keyword in the analyzed package. Highlights stay in the current
file. The search skips comments, strings and type annotations. To remove
a trace from `value |> echo |> show`, choose the quick fix on `echo`.
It leaves `value |> show`.

### Convert a match to function clauses

When a function’s entire body matches its arguments, place the cursor on
`match` and choose **Convert match to function clauses** from the editor’s
code actions. LSP clients can request it with the kind `refactor.rewrite`.
This function picks the first `Some` of two options.

```flick
first_some : Option a -> Option a -> Option a
let first_some left right =
  match (left, right) with
  | (Some x, _) -> Some x
  | (_, other) -> other
```

The rewrite gives each argument its own pattern column and removes the parentheses around the pair.

```flick
first_some : Option a -> Option a -> Option a
let first_some = fun
  | Some x, _ -> Some x
  | _, other -> other
```

The clauses keep their order and any pure `when` guards. Applying only the first argument still returns a function. The second application selects the clause. When a partial application needs to capture a leading parameter or keep its type in scope, the rewrite leaves that parameter before the clauses.

The same action converts the unary section `(match _ with …)` when the match inspects its argument directly. A match on a computed value such as `match find id with …` keeps the call to `find` in the function body.

### Record fields

Place the cursor on the lambda in `List.map (\u -> { id = u.id; email = u.email }) users`
and open the code actions menu. The editor offers to shorten the call to
`List.map .{ id; email } users`. This also works with `fun`. Each field must
come directly from the same parameter and keep its name. The reverse action
expands the projection into a lambda. The editor skips either rewrite if
it would discard a comment.

In `.{ id; email }`, completion suggests fields of the input record you
haven’t selected yet. Go to definition follows the input field. To rename
the field on just one side, expand the projection first.

Records are structural: equal labels relate two records in no way. A field
label belongs to the field of a record type alias where the checker typed
its record as that alias (a projection, an accessor or optional step, a literal checked
against it, an update, a pattern) or where the record is read from a field
the alias declares with another alias, as `city` of `user.address.city`.
References and rename follow only that evidence. A rename edits the
declaration and every such label in one workspace edit, or refuses with the
place that stops it and edits nothing: a label of a record not shown to be
one alias that may be this one (a row-polymorphic helper, a record passed
through a generic function as in `List.map .name users`, an alias of another
module's record), a record type written with the same fields, a foreign
declaration, `@native` override or derived `Schema` that reaches the alias,
`Record.label` of the label, a pattern `{ name }` that also binds it or a
punned record field `{ name }` that also references the binding of the same
name (renaming either the field or the variable refuses until written
`{ name = name }`), a new
name that is already a field or takes another place among the labels (which
order comparisons and shown text), and analysis errors. Hover on a label
shows the field's type, its `///` documentation and its alias (and on a punned
record field, the referenced binding as well); on an accessor, its function
type.

Hover resolves source bindings, not just the public export list. Private
helpers such as a view or an error reporter show their written signatures
and documentation without making them public. The `ignore` keyword shows its
discard type at that use (for example `Unit -> Unit` around `Ui.Browser.mount`);
discarding a result does not discard the expression's effects or errors.
The [Gleam language server reference](https://gleam.run/documentation/language-server-reference/)
is the behavior reference for symbol hover and navigation, not a claim of
complete feature parity.

Types are shown without an outer `forall` and the qualifier of a later stage when
a signature written that way gets them back: `lift : Monad m => (m a)^c -> (MaybeT
m a)^c`. A `forall` of rank 2 stays, and so does an outer one that a variable
needs, as in `forall e. (forall a. a -> e) -> Int`.

Hover on `..` in `MonadError(..)` or `ExceptT(..)` lists the methods or
constructors made visible by that import or export. Each member has its full
Flick signature, including quantifiers, class constraints and captures, plus
its `///` documentation when available. Re-exports list only the members exposed
by the named module; hidden members stay hidden.

Type-alias hover includes generic parameters and the written definition, even
for private aliases. On the declaration name, its hover range includes the
parameters (`Planner a`); navigation and semantic tokens still target `Planner`.
Hover on a parameterized data type or class (local, imported, built-in or from
an installed package) and on its declaration type parameters shows its inferred
parameter variance (such as `` `a` (`+`, covariant) ``), updating immediately on
edits; abstract types and opaque type aliases keep no fabricated variance.
Hover on a label inside `codec` shows the decoded record field's type, such as
`email : Email` or `nickname : Option String`, rather than its field codec.
These signatures use a `flick` code block for editor syntax highlighting.

Constructor names in patterns (`Home`, `User 404`, `User id`) show their
signatures and available `///` documentation even when the constructors are
private. Payload binders keep their own inferred types, such as `id : Float`.
Hover on `url` in `Page.url` shows `Page.url : Url Page` and explains the
generated URL codec and its use with `Route.print` and `Route.parse`.
Definition still leads to the declaration of `Page`.

Hover on `table` of `sql table` shows the row type and the type of
`Name.table` in column order; on the name, the row type and the SQL table; on the table
name string, the table it names; on a column's SQL type, the Flick type the
dialect gives it; on a modifier, `as` and `via`, what they mean.

SQL column hover and completion preserve nullability: a column from a
`left_join` reads as `Option`, without adding a second `Option` to an already
nullable column. Nested queries have their own table aliases.

Built-in definitions use ordinary `file://` URIs in both Zed and VS Code.
The server materializes its embedded sources under `flick-lsp` in the system
temporary directory, keyed by content and read-only. Opening them checks
them as library sources, without adding them to the application's project.
Both `textDocument/prepareRename` and `textDocument/rename` reject these
read-only documents rather than returning edits to the cached source.

### Proof hover and navigation

Hover over a `proof` or `law` declaration to see its statement and any `///`
documentation. A proof shows its verification status and a law names its
class. Both appear in the document outline and workspace symbols.

Inside a proof, hover explains the goal form and shows the obligation at the
cursor. For `trans`, the two proof arguments show the equalities on either
side of the middle term. A `match` branch shows the substitution for its
scrutinee. The hover also describes `refl`, `symm`, `cong`, `funext`, local
facts introduced by `let`, and premises. An unfinished body can still show
the goal and facts available at the cursor.

Hover over a lemma application to see the original statement, instantiated
premises and the obligation at the use. Go to Definition and Find References
use the lemma's declaration, including when the application uses an import alias. In a
`lawful` bundle, hover shows the selected instance and the law obligations
under their superclass paths.

The browser playground shows the written proof statement, goal form and
types of the goal's operands.

### Completion order

Completion lists the names that fit their place first and the others after
them, in the same order; it leaves none out. A place expects a type at an
argument of a call, also after the space before an argument is written, in
the body of a `let` with an annotation or a signature, at a statement before
the last of a block, whose value is dropped and so is a `Unit`, and in an arm
of `match` or `try`.
A value fits as it is or applied to some of its arguments. In a pattern the
constructors of the matched type fit; in an arm of `try`, those of the
errors its body may raise.

The services and errors a call needs count too, which is Flick's own: in a
function with a signature a call fits only when they are in the rows of the
stage its body runs at, and in the body of a pure function or of a module's
value no runtime call fits. Inside `fun`, `task`, `provide`, a handler or
the body of a `try` these rows are not known, and nothing is moved for them.
Members after `x.` and `M.` keep their order. The order only helps to
choose: the checker accepts and rejects the same programs whatever
completion offers.

### Logging

LSP logs use `tracing-subscriber` on stderr, with UTC timestamps and no ANSI
escapes. The default `info` level reports startup, shutdown and failures.
Enable request and analysis details with:

```sh
RUST_LOG=flick::lsp=debug flick lsp --stdio
```

Debug events include the method, request ID, document URI and position,
elapsed time, snapshot reuse, and module, diagnostic and completion counts.
Request failures include their JSON-RPC error code. Panics include the active
request context and a captured backtrace without requiring `RUST_BACKTRACE`.
`RUST_LOG=off` disables ordinary logs; panics still use Rust's default report.

In Zed, set `lsp.flick.binary.env` to
`{ "RUST_LOG": "flick::lsp=debug" }`. Logs never go to protocol stdout.
Normal events omit document bodies and raw RPC payloads, but a panic message
can contain a source excerpt: check logs before sharing them.

## VS Code

The VS Code extension is a `.vsix` attached to each compiler release; it is
not published to a marketplace. Install the one of the release you use:

```sh
code --install-extension flick-<version>.vsix
```

It starts `flick lsp --stdio`, taking `flick` from `PATH`; the `flick.path`
setting names another binary. The extension carries the language client it
needs, so nothing is installed beside it. It also registers light and dark
file icons for `.fl` and `.fln` files with VS Code's active file icon theme.

### Statechart

**Flick: Show Statechart** opens a panel beside the editor with the
[state machines](../machine/#the-chart-of-a-machine) of the file. Pick a rule
in the panel to select it in the source; the cursor in the source picks it in
the panel. The panel follows the active Flick file and marks the rules that have
an error. **Simulate** runs a machine
[by hand](../machine/#leading-a-machine-by-hand) and opens
[a counterexample or a recorded run](../machine/#going-through-a-result-or-a-recorded-run).
**Flick: Open Result in Statechart**, also in the menu of an `evidence.json`, goes
[from such a file to the chart](../machine-spec/#opening-what-was-found-on-the-chart)
and opens the source of its machine.
It also [follows a program](../machine/#following-a-running-program) that runs,
and **Debug** [stops one](../machine/#stopping-a-program-at-a-step) at the steps
of its machine. The panel needs no network but for these two.

### Proof goals

Expand **Proof Goals** in the Explorer and place the cursor inside a `proof`,
including just after the `=` of an empty body. The view shows the current goal,
which can differ from the declared goal inside a rule argument or `match` arm.
It lists the binders, premises, branch substitutions and checked lemmas
available there. For a `lawful` bundle it shows the selected instance and the
obligations for its laws, including inherited laws.

**Verification pending** means the server is checking the current project.
**Open obligation** means the current proof still needs work. The view also
reports checked proofs, blocked verification and exhausted proof budgets. When
the checker locates a failing step, the view shows its line and column. It
refreshes after unsaved edits to the proof and the definitions it uses.
**Verification steps** counts normalization during certificate checking. For a
`lawful` bundle it totals the checks of the individual fields.

Proof completion marks a term **Closes the goal** when the proof checker has
verified it at the cursor. For example, with `h : x = y` and goal `y = x`,
it can insert `symm h`. Structural completions such as `funext` leave
obligations for you to fill. Signature help identifies value arguments and
proof arguments. In a `lawful` bundle, completion offers law names and checked
lemmas for the selected instance. **Add missing law fields** adds placeholders
for missing laws and superclass records while preserving written entries.

### Find a proof

Place the cursor in the proof term you want to fill or replace, then run
**Flick: Find Proof** from the Command Palette. The command searches the
current goal and previews ordinary Flick terms that passed the checker.
Select a term to insert it. The search is cancellable and reports when it
finds no checked term or reaches its limit. Edits to the proof or its
dependencies invalidate the preview.

## Zed

The extension first uses `lsp.flick.binary.path`, if set, then `flick` on
the worktree's `PATH`. Otherwise it downloads the GitHub release tagged
`v<extension version>` for the current platform into its work directory.
An installed copy is reused; if the release cannot be reached, the newest
previously downloaded version is used.

To use a local checkout, run `cargo build -p flick` there and add this to
Zed's settings, replacing the path with your absolute checkout path:

```json
{
  "lsp": {
    "flick": {
      "binary": {
        "path": "/absolute/path/to/flick-lang/target/debug/flick",
        "arguments": ["lsp", "--stdio"]
      }
    }
  }
}
```

An explicit path bypasses release lookup and download, including when the
repository is private or no matching release exists. An invalid explicit
path fails to start rather than silently falling back to another binary.
`binary.arguments` replaces the default `["lsp", "--stdio"]`;
`binary.env` overrides variables from the worktree's shell environment.

The extension also provides the `Flick (Dark)` and `Flick (Light)` icon themes
for `.fl`, `.fln`, `flick.toml`, `flick.lock`, and `.fvm` files while keeping
`Zed (Default)` icons for every other file and folder. Choose them with
`icon theme selector: toggle` or in `settings.json`:

```json
{
  "icon_theme": {
    "mode": "system",
    "light": "Flick (Light)",
    "dark": "Flick (Dark)"
  }
}
```

## TypeScript projection

For editors of TypeScript the compiler projects each module to a virtual
`App/Main.flick.ts`: a declaration per export, in the same TypeScript form
as `--declarations` (a type without one becomes `unknown` with the reason), and
span maps between the projection and the `.fl` source. A name maps exactly
(the same text on both sides), a type does not; only an exact mapping can
carry a rename across languages. The first line names the fingerprint of
the analysis the projection comes from, which is also the analysis the
executable build compiles. `flick inspect <module> --emit mapping` prints
the projection with its maps as JSON (format version 1).

## Content Mapper

TypeScript 7.1 checks a `.ts` or `.tsx` file that imports a Flick module
against the module's types through a Content Mapper: `@flick-lang/content-mapper`
(`tools/content-mapper`) starts `flick content-mapper` (`FLICK_BIN`, else
`flick` on the PATH), which answers each `.fl` file TypeScript reaches with
its projection, made from the editor's unsaved text. `content-mapper` is a
session command of the JavaScript backend (`flick js:content-mapper`); it
also runs outside a project, from the directory TypeScript starts it in.

The package is private to the repository and is not published to npm yet, so
take it from a checkout of the repository and link it into the project:

```sh
pnpm add --save-dev @flick-lang/content-mapper@file:/path/to/flick-lang/tools/content-mapper
```

Then name it in `tsconfig.json`:

```json
{
  "compilerOptions": { "module": "esnext", "moduleResolution": "bundler", "strict": true },
  "contentMappers": [{ "package": "@flick-lang/content-mapper", "extensions": [".fl"] }]
}
```

```ts
import { greet } from "./src/App/Greeting.fl";
greet(1); // error TS2345, as the Flick signature says
```

A mapper is a program of its own, so `tsc` runs it only with
`--runExternalCode`, and VS Code (with TypeScript 7.1) only in a trusted
workspace; `js/ts.contentMappers.enabled` turns it off. Hover, go to
definition and references cross from TypeScript into the `.fl` source
through the span maps; rename and code actions only through exact ones, so a
fix never rewrites Flick text through a type. Modules of the project import
each other's `.fl` files, which the mapper projects in turn; built-in and
package modules have no `.fl` file, so their projections are written under
`.flick/projections` of the project. The mapper is optional: `flick
doctor` reports the installed TypeScript against the release it is
verified with (7.1.0-beta), and the Flick checker never depends on it.

## Interactive REPL

VS Code, Zed, and Emacs all connect to the per-project REPL over the
`flick-repl/0.1` Content-Length JSON-RPC protocol (`flick repl --listen` /
`--connect`). Each client locates the project root by the nearest `flick.toml`,
attaches to an existing project socket (`<cache>/flick/repl/session-<key>.sock`
on Unix or `<cache>/flick/repl/session-<key>.json` TCP discovery with bearer
token authentication), or starts a project session automatically. See the
[REPL reference](../repl/) for the full command list, `reedline` keybindings,
`:paste`, `:fix`, and multi-backend `:compare` sessions, or try the
[browser REPL](../../repl/).

To check an unsaved project file without running it, a client sends
`checkBuffer` (advertised by `describe` in `capabilities.checkBuffer`) with
`{ "file": <path>, "version": <integer>, "text": <buffer> }`. The REPL checks
the text as the module at that path, reading every other module as the last
accepted reload left it, and changes neither the session, the files nor the
VM. The reply holds `ok`, the same `file` and `version`, the accepted project
`revision`, and `diagnostics` with 0-based lines and UTF-16 columns in
`range`. A diagnostic of another module the edit breaks names that module in
its `file`. Replies come in request order, so a client drops one whose
`version` is older than the newest it sent. The `file` path is resolved
against the REPL's working directory, as `--project` is.

`describe` sets `capabilities.watch` when the REPL serves project watches, and
`capabilities.watchFiles` when it was started as `flick repl --listen --watch`,
so that saved project files reload the session. The watches belong to the
session, not to a connection: every client sees and can remove all of them,
they stay when a client disconnects, and `restart` clears them. These are the
only methods spelled with a slash:

| Method | Params | Result |
| - | - | - |
| `watch/add` | `{ "expr": <expression> }` | `{ "ok": true, "seq", "watch" }`, or `{ "ok": false, "message", "diagnostics" }` when the expression does not check |
| `watch/list` | `{}` | the current snapshot |
| `watch/remove` | `{ "id": <integer> }` | `{ "ok": true, "seq", "removed": <id> }`, or `{ "ok": false, "message" }` |

A snapshot is `{ "seq", "revision", "watches", "rejected" }`, where
`rejected` appears only after a save `--watch` did not accept and holds its
`message` and the `code`, `severity` and `message` of each diagnostic, until
a later revision is accepted. Each watch has `id`, `expr`, `status`
(`current`, `carried`, `failed`, `interrupted` or `kept`), `attempted`, the
newest revision a result was recorded for, and, once it has a value, `value`,
`type` and `valueRevision`, the revision that value came from. A `failed` or
`kept` watch keeps its last value and says why in `message`; a `failed` one
whose expression no longer checks also has `diagnostics`, with 0-based lines
and UTF-16 columns inside `expr`.

A connection that has called `watch/add` or `watch/list` receives a
`watch/changed` notification with the whole snapshot each time the watches,
the revision or `rejected` change; a client that never calls them receives
none. All clients get the same snapshot from one calculation. `seq` grows
with every snapshot of the session, so a client applies a snapshot or a reply
only when its `seq` is greater than the last one it applied, and a client
that reconnects calls `watch/list` to catch up.

### VS Code REPL

The VS Code extension manages one REPL session per project root (attaching to a
running project socket or spawning `flick repl --listen stdio`) with a dedicated
status bar item showing the active backend and busy/idle state, a **Flick REPL**
output channel, inline ` => <value> : <type>` decorations at the end of sent
phrases (cleared on edit or restart), and a `flick-repl` diagnostic collection
mapped to exact buffer lines (cleared on successful re-evaluation or restart).

| Command | Keybinding | Action |
| - | - | - |
| **Flick: Start REPL** (`flick.repl.start`) | — | Attach to or start the project REPL and open the **Flick REPL** output channel. |
| **Flick: Send Phrase** (`flick.repl.sendPhrase`) | `Shift+Enter` | Send the enclosing top-level declaration or expression at the cursor (grouping leading `///` docs, `@attributes`, and signatures with `let`/`foreign`). |
| **Flick: Send Selection** (`flick.repl.sendSelection`) | — | Evaluate the selected text (or the phrase at cursor when empty). |
| **Flick: Send File** (`flick.repl.sendFile`) | — | Evaluate all top-level declarations and bare expressions in the buffer. |
| **Flick: Interrupt** (`flick.repl.interrupt`) | — | Send a non-blocking `interrupt` RPC to stop a running expression such as `loop ()`. |
| **Flick: Restart** (`flick.repl.restart`) | — | Restart the session, restoring declarations and clearing stale decorations and diagnostics. |

### Zed REPL

The Zed extension registers the `/flick-repl` slash command (`eval <expr>`,
`status`, `interrupt`, `restart`, `backend <name>`) and ships ready-to-copy
tasks in `editors/zed/tasks.json` backed by `flick repl --connect`:

- **Flick: Open REPL Terminal** runs
  `flick --project "$ZED_WORKTREE_ROOT" repl --connect --start`, opening a
  streaming terminal that auto-starts the project server if needed, displays
  all broadcast `output`, `=> <value> : <type>` results, `file:line:col`
  diagnostics, and `[<backend>] busy/idle/restarted` state transitions, and
  forwards `Ctrl-C` (`SIGINT`) as a non-blocking `interrupt` RPC without
  closing the terminal.
- **Flick: Send Phrase to REPL** (`--file "$ZED_FILE" --line "$ZED_ROW"`),
  **Flick: Send Selection to REPL** (`--eval "$ZED_SELECTED_TEXT"`),
  **Flick: Send File to REPL** (`--eval-file "$ZED_FILE"`),
  **Flick: Interrupt REPL** (`--interrupt`), and
  **Flick: Restart REPL** (`--restart`) run against the same shared project
  session and stream results into the open REPL terminal.

### Emacs REPL

`editors/emacs/flick-repl.el` (GNU Emacs 29.1+ built-ins only: `comint`,
`json`, `project`, optional `treesit`) opens a comint buffer named
`*Flick: <project>*` speaking `flick-repl/0.1` over an existing project socket,
TCP discovery endpoint, or spawned `flick repl --listen stdio` process.

Enable `flick-repl-mode` in `.fl` buffers for the mode-line backend/busy
indicator (`Flick[vm]` / `Flick[vm:busy]`), inline ` => <value> : <type>`
overlays (cleared on edit or restart), exact UTF-16 buffer diagnostic overlays
(cleared on success or restart), and keybindings:

| Key | Command | Action |
| - | - | - |
| `C-c C-z` | `flick-repl-switch-to-repl` | Switch to `*Flick: <project>*`, starting or attaching if needed. |
| `C-c C-e` | `flick-repl-send-phrase` | Send the top-level phrase at point. |
| `C-c C-n` | `flick-repl-send-phrase-and-next` | Send the top-level phrase at point and move to the next phrase. |
| `C-c C-r` | `flick-repl-send-region` | Send the active region. |
| `C-c C-b` | `flick-repl-send-buffer` | Send the entire buffer via `evalBuffer`. |
| `C-c C-c` | `flick-repl-interrupt` | Interrupt the active evaluation without killing the session. |
| `C-c C-k` | `flick-repl-restart` | Restart the session, restoring declarations and clearing stale overlays. |
