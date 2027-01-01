---
title: "Syntax"
---

This is the surface syntax accepted by `flick check` and `flick fmt`; the
language itself is described in the [specification](../../spec/). Every ```` ```flick ```` block
in this file and in the specification is parsed by the test suite
(`flick-core/tests/corpus.rs`); a block that stops parsing fails the build.

## Core syntax freeze

The core grammar is frozen at revision `79d14d09f` (`main`, 2026-12-07).

- **Scope.** Core syntax covers everything `flick-syntax` parses without a
  plugin: declarations, expressions, patterns, types, core attributes
  (`flick-syntax/src/syntax/validate_attrs.rs`) and core foreign contract
  words (`flick-core/src/types/ffi/spec.rs`). Plugin block syntax
  (`plugins/*`) and backend-declared adapter words or type-form attributes are
  out of scope and versioned by their plugins or backends.
- **Rule for later changes.** After the freeze, a core syntax change must be
  strictly additive, or it is an explicit contract change. A contextual word
  that takes over a parse valid at the freeze revision is a contract change,
  not an addition. New syntax words stay contextual: the freeze reserves no
  new keywords.
- **Settled additive extensions.** Contextual `linear` / `affine` before
  `type` and binder relaxations `(linear a)` / `(affine a)` (`#565`), as well
  as local-state blocks `mut { … }` / `mut s { … }` and region-indexed arrows
  `->{mut s}` (`#1263`), were settled against this boundary as additive forms.
  `mut s` became an element of any row of services (`#1297`), so
  `->{mut s; E}` and `->{mut s, Async; E}` parse; at the freeze `mut` in a
  row was a parse error everywhere but `->{mut s}`, whose meaning is kept.

## Lexical structure

A source file is UTF-8 (`FLICK-S001` otherwise). Positions in diagnostics are
UTF-8 byte ranges; layout columns count characters.

### Whitespace and comments

- Spaces separate tokens. Tabs are rejected anywhere outside strings and
  comments (`FLICK-S009`), because layout depends on columns.
- Line breaks are `\n` or `\r\n`.
- `// …` is a line comment, `/// …` a doc comment (used by `flick doc`),
  `/* … */` a block comment; block comments nest.

### Names

| Token | Form | Used for |
| - | - | - |
| name | `[a-z_][A-Za-z0-9_]*`, except a placeholder | values, functions, fields, type variables |
| capitalized name | `[A-Z][A-Za-z0-9_]*` | types, constructors, modules, classes, services, errors |
| label | `'[a-z_][A-Za-z0-9_]*` | loop labels (`'outer: loop { … }`, `break 'outer`) |
| char | `'` one Unicode scalar or one escape `'` | type-level `Char` indices: `'a'`, `'🦌'`, `'\n'`, `'\u{1F98C}'` |
| `_` | alone | wildcard pattern, type hole, or application argument hole |
| placeholder | `_[1-9][0-9]*`, at most `_255` | a numbered parameter of an expression section; never a name (`FLICK-S021`), and outside a section an error (`FLICK-S022`); `_0`, `_01` and `_256` are errors (`FLICK-S020`); `_1_value` stays a name |

Qualified names are written without spaces around `.`: `Users.get`,
`Ui.Core.stay`, `Sql.Template`. `user.name` is field access.

### Float literals

The grammar of JavaScript `NumericLiteral`, so a literal means exactly the JS
number (see [Schema and standard data types](../../spec/07-schema/)):

- decimal `0`, `42`, `1.5`, exponents `1e-3`, `2E+10`;
- `0x1F`, `0o17`, `0b1010` (prefix letters in either case);
- `_` separates two digits: `1_000_000`, `0xFF_FF`. It cannot start or end a
  digit run, repeat, or touch `.`, `e` or a prefix;
- a BigInt is an integer with suffix `n`: `10n`, `0x1Fn`, no fraction or
  exponent;
- a decimal number has no leading zero: `010` (legacy octal) and `09` are
  errors; write `0o10`;
- unlike JavaScript, `.5` and `5.` are errors: `.` is field access. Write
  `0.5` and `5.0`.

A malformed literal is one `FLICK-S006` diagnostic; it never splits into more
tokens.

### String literals

- `"…"` on one line, with escapes `\n \t \r \\ \" \0` and `\u{…}` with 1 to 6
  hex digits naming a Unicode scalar value (no surrogates, at most `10FFFF`).
  `\0` cannot be followed by a digit. Any other escape is `FLICK-S005`.
- Raw strings `r"…"`, `r#"…"#`, `r##"…"##`… contain no escapes, may span lines
  and end at `"` followed by the same number of `#`.
- Multi-line strings open with `"""` followed by a line break and end at the
  next `"""`; escapes work as in `"…"`. The value drops the first line break,
  drops the last line if it holds only spaces before the closing `"""`, and
  removes the common indentation of the non-blank lines (the closing line
  counts). Escapes are decoded after that, so `\u{20}` is content, not
  indentation.
- A hole `\{e}` in a one-line string `"…"` puts `display e` there:
  `"n = \{n + 1}"` is `"n = " ++ display (n + 1)`. `display` is the method of
  the Prelude class `Display`: a `String` is itself, without the quotes `show`
  adds, and `Int`, `Float` and `Bool` are spelled as `show` spells them. A
  type without an instance is `FLICK-C001`. The expression of a hole ends on
  the line of its string (`FLICK-S004` otherwise) and may hold braces and
  strings with holes of their own. Raw strings have no holes, `\{` in a
  multi-line string is `FLICK-S005`, and neither a string pattern nor the
  message of `todo` has them (`FLICK-S007`, `FLICK-S005`). The
  release optimizer joins the constant parts: `"\{2 + 3} of \{"x"}"` compiles
  to `"5 of x"`.

Line breaks inside any string value are `\n`, also in `\r\n` sources.
Expressions made only of literals are evaluated at compile time with JS
semantics (see [Evaluating literal expressions](../../spec/06-typescript-and-ffi/#evaluating-literal-expressions)): `60 * 60 * 24`,
`"a" ++ "b"`, `not false`.

```flick
let examples =
  [
    "tab\t and \u{1F600}",
    r"C:\temp",
    r#"say "hi""#,
    "sum: \{2 + 3}",
    """
    first line
      indented line
    """,
  ]
```

### Operators and punctuation

```text
( ) [ ] { } , ; : . .. ..< = += -= *= /= %= ++= -> <- => \ | ^ _ ? @
|> <| orelse >> << || && == != < <= > >= ++ + - * / % ** not
```

## Keywords

Every reserved word of Flick is listed below with what it introduces and
where it is described in full. A keyword cannot be used as a name.

```text
module exposing import as let mut rec assert fun match with try catch if then
else task await lazy scope provide ignore todo echo type opaque where kind
error service class instance deriving foreign from forall not orelse none true
false in when for yield do break continue
```

Contextual words are ordinary names everywhere except in one position:

- `loop` before `{`, `result` before `{`, and `while` before a condition followed by `do`;
- `defer` and `errdefer` before `{` in statement position (see
  [resources](../resources/#scope-owned-defer-and-errdefer));
- `private` before `module` in a file's header (see [modules](../modules/)),
  and `plugin` before a head in an `exposing` list (see
  [plugins](../plugins/#using-a-plugin));
- `alias` right after `type`, and `unboxed` and `untagged` right before it
  (see [code generation](../codegen/));
- `pack` and `unpack` before a module and `as`, and `exists` before a name
  and `:` in a type (see [packed modules](../modules/#packed-modules-and-existential-results));
- foreign modes `pure`, `effect`, `blocked`, the sources `global` and `inline`
  after `from`, and `inline` after `foreign module`;
- `always` and `never` after `@inline` (see [inline hints](#inline-hints)),
  `pure` and `sync` after `@specialize`, `pure` after `@native`, and `when` after `@no_alloc`;
- foreign metadata: core contract words (`arity`, `catch`, `retention`,
  `nullable`, `optional`, `reviewed`, `owned`) plus adapter words declared by
  the active backend (such as `this`, `cancel`, `variadic` on `flick/js` and
  `flick/go`, and `pointer`, `keep`, `release` on `flick/vm`; unknown metadata
  is `FLICK-S011`);
- `sql` before a body, a name and a body, `table` or `migration`: a block of
  the plugin of `std`, which reads its clauses, its columns and its DDL (see
  [sql.md](../sql/));
- `cli` before a string and `{`: a block of the plugin of `std`, which reads
  its clauses (see [command-line applications](../cli-dsl/));
- `codec` before a schema and `{`, and `server` before `fn` or a name introduce the [codec DSL](../schema/#the-codec-dsl) and [server functions](../server-fn/);
- `and` between the bindings of a `do` group, `x <- a and y <- b`;
- `use` at the start of a block statement that has `<-` before its end,
  `use c <- ScopedRef.use r` (see [Expressions](#expressions));
- `effect` before the name of an effect declaration, `tail`, `abort` and
  `control` before an operation of a service or an effect, and `return`
  before the pattern of an arm of `try` (see
  [effects.md](../effects/#effects-and-handlers));
- `proof` before a name at the start of a declaration, and `law` before a
  name at the start of a member of a class (see
  [Declarations](#declarations));
- `require` and `ensure` at the head of an entry of a function's contract,
  after the `where` of a `let` (see [Declarations](#declarations));
- `erased` before a witness type argument followed by `->` in a function
  signature, `erased (NonEmptyEvidence s) -> ...` (see
  [Erased witnesses](../types/#erased-witnesses)).

### In modules

| Keyword | Meaning | Example |
| - | - | - |
| `module` | names the module of the file | `module App.Main exposing (run)` |
| `private` | limits a file module to its own package when placed before `module`; a name elsewhere | `private module App.Internal exposing (helper)` |
| `exposing` | the names a module exports, or an import brings in unqualified | `import App.Domain exposing (User, greet)` |
| `import` | uses another module | `import Effect.Log as Log` |
| `as` | a local name for an imported module; the Flick type of a `sql table` column | `import Effect.Log as Log` |
| `pack` | contextual: a module as a value of `Module Sig` | `pack Argument as Source` |
| `unpack` | contextual: opens a packed module in a scope of its own | `unpack packed as K in K.value` |

See [modules.md](../modules/).

### In declarations

| Keyword | Meaning | Example |
| - | - | - |
| `let` | binds a value or a function, at the top level or in a block | `let total = a + b` |
| `mut` | marks a rebindable local variable or a mutable record slot. `mut { … }` opens a local storage region; in foreign metadata it is a word (`pointer mut 0`) | `let mut total = 0` |
| `atomic` | contextual before a field label in a record type. Declares an atomic slot | `{ atomic requests : Int }` |
| `rec` | `let rec` binds the function in its own body even when it shadows another name. `rec { … }` explicitly groups top-level functions. Type-level recursion on a smaller part of a parameter still requires `type let rec` | `let rec go n = …` |
| `assert` | With `no-let-assert = false`, a failed pattern in `let assert` raises a defect | `let assert [x, ..._] = xs as "no items"` |
| `type` | declares an ADT, `type alias` a transparent alias | `type Shape = Circle Float \| Empty` |
| `opaque` | hides a type's representation outside its module | `opaque type alias UserId = String` |
| `where` | the predicate of a `refined` type; the goal of a `proof` or a `law`; a filter in `sql { … }` | `where user.id == params.id` |
| `proof` | contextual: before a name at the start of a declaration, states a property of the module's definitions and proves it; the compiler checks the proof and erases the declaration; a name elsewhere | `proof same where same_type a a = refl` |
| `law` | contextual: before a name at the start of a member of a class, states what every instance satisfies; the compiler erases it, and a `lawful` goal proves it of an instance; a name elsewhere | `law identity (v : f a) where equal (map (fun x -> x) v) v` |
| `require` | contextual: at the head of an entry of a function's contract, a precondition of its parameters | `require (0 <= used)` |
| `ensure` | contextual: at the head of an entry of a function's contract, a postcondition, a function of the result | `ensure (fun r -> r >= 0)` |
| `kind` | declares a kind with its type-level constructors | `kind Nullability = NonNull \| Nullable` |
| `error` | `type error` declares an expected error with a nominal identity | `type error NotFound = NotFound UserId` |
| `service` | declares the operations of a service, looked up at run time | `service Clock = now : Unit ->{} Float` |
| `class` | declares a type class | `class Named a = name : a -> String` |
| `instance` | implements a class for a type | `instance Named User = let name u = u.name` |
| `deriving` | asks the compiler for instances | `deriving Eq, Show, Schema` |
| `foreign` | binds a JavaScript value with a Flick signature | `foreign read_text from "./fs.js" "readText"` |
| `from` | the source of a `foreign`; a table in `sql { … }` | `from user in Users` |
| `forall` | quantifies type variables explicitly | `keep : forall s. Path ->{Scope s} File s` |

See [types.md](../types/), [classes.md](../classes/), [effects.md](../effects/), [services.md](../services/)
and [ffi.md](../ffi/).

### In expressions

| Keyword | Meaning | Example |
| - | - | - |
| `fun` | an anonymous function | `fun x -> x + 1`, `\x -> x + 1` |
| `if` `then` `else` | a conditional expression; without `else` it is `Unit` | `if n == 0 then 1 else n` |
| `match` `with` | pattern matching | `match shape with \| Circle r -> r` |
| `when` | a guard on a match arm | `\| Rect w h when w == h -> "square"` |
| `with` | introduces the handlers of `try` | `try find id with \| NotFound _ -> None` |
| `try` | handles the expected errors and effect operations of its body | `try find id with \| NotFound _ -> None` |
| `catch` | postfix handler for typed errors only (reserved in expressions and binders; still allowed as record field label, `.catch`, renamed record pattern `{ catch = f }` and foreign metadata) | `find id catch \| NotFound _ -> None` |
| `result` | contextual: before `{`, runs its block eagerly and catches its typed errors as `Result (Errors e) a`; a name elsewhere | `result { find id }` |
| `not` | boolean negation; `not null` on a `sql table` column | `not done` |
| `orelse` | lazy `Option` fallback: evaluates the right side only on `None`; usable as a record field label (`{ orelse = … }`, `r.orelse`, `.orelse`, `{ orelse = x }`) but not as a variable name or record pun `{ orelse }` | `host orelse "localhost"` |
| `true` `false` | the two `Bool` values | `if ok then true else false` |
| `none` | the empty row in a type | `a ->{none; NotFound} b` |
| `in` | binds a row in a SQL `from` or `join` clause; starts the body of `unpack … as K in` | `join account in Accounts` |
| `do` | statements sequenced through `Monad`: `x <- e` binds, `if c` guards | `do { x <- left; y <- right; pure (x, y) }` |
| `for` `yield` | a lazy `Seq` of the elements `yield` gives, one generator; `[for …]` is a strict `List`; `for … do body` runs the body for each element | `[for x <- xs if x > 0 yield x * 2]` |
| `loop` | contextual: repeats a block until `break value` returns its result | `loop { break 42 }` |
| `while` | contextual: repeats a `Unit` body while its condition is true | `while i < n do i = i + 1` |
| `break` | exits the nearest loop, or the enclosing one its label names; only `loop` takes a value | `break 42`, `break 'outer` |
| `continue` | skips the rest of the current iteration of the nearest loop, or of the labeled one | `continue 'outer` |
| `use` | contextual: at the start of a statement with `<-`, passes the rest of its block to the expression as a function of its patterns; a name elsewhere | `use c <- ScopedRef.use r` |

A loop may carry a label, `'outer: for x <- xs do …`, which `break` and
`continue` name to leave or continue an enclosing loop (see
[local loops](../bindings/#local-loops)).

### Effects and resources

| Keyword | Meaning | Example |
| - | - | - |
| `task` | builds an `Eff r e a` from its block without running it | `task { Users.get id }` |
| `await` | calls the operand's `Awaitable.await` method | `await request` |
| `lazy` | builds a `Lazy r e a`, which runs its block at most once, at its first `await`; `let lazy x = e` binds one of its function | `lazy { Config.load () }` |
| `scope` | runs its block in a fresh region and releases what the block acquired when it ends | `scope { File.read_all (File.open_scoped path) }` |
| `defer` | contextual: registers cleanup on the nearest explicit enclosing `scope` to run on every close | `defer { close handle }` |
| `errdefer` | contextual: registers cleanup on the nearest explicit enclosing `scope` to run only if the scope body fails | `errdefer { rollback tx }` |
| `provide` | runs a block with the listed services | `provide users, log { run user }` |
| `ignore` | discards the value of an intermediate statement | `ignore (Store.save user)` |

`ignore` evaluates its operand and throws the value away. An `Eff` it
discards is not run: write `ignore (await t)` to run `t` and drop its result.

See [effects.md](../effects/#task-and-await), [`lazy`](../effects/#lazy) and [regions.md](../regions/).

### Debugging

| Keyword | Meaning | Example |
| - | - | - |
| `todo` | code not written yet: any type, fails when it runs | `todo "parse the header"` |
| `echo` | writes a value and its place to stderr, and returns it | `echo (total rows)`, `rows \|> echo` |

Both check anywhere and leave a warning (`FLICK-T022`, `FLICK-T023`);
`flick pack` refuses a package that still has them (`FLICK-P024`). `echo`
is not an effect: it is for debugging, like a breakpoint. Both stay usable
as record labels: `{ echo = … }`.

### Embedded languages

| Block | Meaning | Example |
| - | - | - |
| `ui` | a UI block: its code with the names of `Ui` in sight | `ui { … }` |
| `refined` | a type whose values pass a check, with `parse`, `value` and `check` | `refined type Port = Float where fun n -> n > 0` |

See [schema.md](../schema/) and [ui.md](../ui/). The `ui { … }` block,
a command-line interface, `cli "deploy" { … }`, and a typed SQL query,
`sql { from u in Users; select u }`, are plugin blocks. Each name starts a block where a block
may start, and is a name elsewhere. See
[cli-dsl.md](../cli-dsl/) and [sql.md](../sql/). So are `suite "name" { … }`
and `test "name" { … }`, only at the start of a top-level declaration, and
inside them `timeout` after a case's name, `test.each` before a test's
rows, `parallel` before a suite's name, the
hooks `before_all`, `before_each`, `after_each` and `after_all { … }` of a
suite and its `fixture name = …`, maybe `fixture shared` and `fixture
shared concurrent` (see [testing.md](../testing/)).

### In the editor

Hovering a keyword that opens an expression shows the type of the whole
expression, the type an ML language server shows for an expression, together
with what the keyword does:

| Hover on | Shows |
| - | - |
| `task` | `task { … } : Eff {Store} {StoreError} Float`: the computation the block builds |
| `lazy` | `lazy { … } : Lazy {Store} {StoreError} Float`: the lazy the block builds |
| `scope` | `scope { … } : Float`: the value the block returns once its resources are released |
| `defer`, `errdefer` | `defer { … } : Unit`: cleanup mode and the location of the owning explicit `scope` |
| `provide`, `try`, `catch` | the value of the block or expression, with the services or errors it removes |
| `match`, `if` | `match … with : String`: the value of the arm or branch taken |
| `let`, `else` | `let … = … else … : Result InputError User`: in `let ... else`, the result of the current block, explaining that mismatch finishes the current block and bindings are monomorphic |
| `fun` | `fun … -> … : Float -> Float`: the function |
| `sql`, `ui` | the value the block builds, such as `sql { … } : Template Pg {} { label : String }` |
| `await` | `await … : Float`: the result and the type of the operand |
| `ignore` | `ignore : Eff {Store} {StoreError} Float -> Unit`: the type of what is discarded, with a warning when it is an `Eff` that is not run |
| `orelse` | `option orelse fallback : String`: the unwrapped result type, lazy evaluation note, and explicit grouping when chained or mixed with `\|>` or `<\|` |

Other keywords show nothing on hover; the names around them show their types.
Hovering on the brackets of tight indexing (`xs[i]`, `arr[i] = v`) shows the
result or slot type (`v` for proved reads on concrete proof-capable
collections, `Option v` otherwise) and the resolved `proven …get`, `Index`, or
`IndexMut` instance.

## Operator table

There are no user-defined operators. From weakest to strongest:

| Level | Operators | Associativity |
| - | - | - |
| −1 | postfix `catch \| …` | none: chaining outer `catch` needs parentheses `(a catch \| E -> b) catch \| F -> c` |
| 0 | `<\|` | right; does not mix with `\|>`: `x \|> f <\| y` is an error |
| 0½ | `orelse` | right: `a orelse b orelse c` is `a orelse (b orelse c)` |
| 1 | `\|>` | left |
| 2 | `\|\|` | right |
| 3 | `&&` | right |
| 4 | `==` `!=` `<` `<=` `>` `>=` | none: `a < b < c` is an error |
| 4½ | `a..b`, `a..<b`, `a..` | none: `a..b..c` is an error |
| 5 | `++` | right |
| 6 | `+` `-` | left |
| 7 | `*` `/` `%` (`%` is the JS remainder) | left |
| 8 | `**` | right |
| 9 | prefix `-`, `not`, `await`, `ignore`, `echo` | — |
| 9½ | `>>`, `<<` | `>>` left, `<<` right; they do not mix: `f >> g << h` is an error |
| 10 | function application `f x y` | left |
| 11 | `.field`, `.?field`, tight `[index]`, `Module.name`, postfix `?`; each of `.a.b`, `.a.?b` and `.{ a; b }` is one atom | left |

`-x ** 2` is `-(x ** 2)`; `-a * b` is `(-a) * b`; `await f x` is
`await (f x)`; `0..n - 1` is `0..(n - 1)`, and `i < 0..n` compares with the range.
`f <| g <| x + 1` is `f (g (x + 1))`, and `f a <| x` is the call `f a x`;
`x |> find orelse default` is `(x |> find) orelse default`, and
`f <| opt orelse default` is `f <| (opt orelse default)` (which `flick fmt`
parenthesizes explicitly for readability);
`List.map f >> List.filter p` composes two applications, and `await f >> g`
is `await (f >> g)`. What the operators mean is in [Numbers and
operators](../numbers/#operators).
A range is a `Seq Int`: `a..b` counts from `a` up to `b` inclusive
(`Seq.range_to`), `a..<b` stops before `b` (`Seq.range`), and `a..` never
ends (`Seq.from`). Alone in brackets, `[a..b]` is the `List` of the same
numbers; `[a..]` is an error. The number before `..` ends there: `1..5` is
a range, `1.5` a number. Bitwise operations are the functions `Int.bit_*` and
`Int.shift_*`.

## Layout

Function bodies, match arms and the members of `class`, `instance` and
`service` are delimited by indentation; there is no `in` and the last
expression of a block is its value (see [Direct effectful calls](../../spec/01-direct-calls/)). Braces delimit records and the
blocks of `task`, `scope`, `provide`, `sql`, `ui`, `rec` and plugins.

1. Top-level declarations start at column 1. A line indented further continues
   the current declaration.
2. A *block* opens after `=`, `->`, `then`, `else` and `try`:
   - if the block starts on the next line, its column is the column of its
     first token. A line at that column starts the next statement, a deeper
     line continues the current statement, a shallower line ends the block;
   - if the block starts on the same line, it holds one statement; it
     continues on lines indented deeper than the line it started on (and
     deeper than any enclosing brace block), and ends at any other line;
   - after `then` and `else`, `{` opens a brace block of statements when it
     updates `let mut` variables or runs statements, as after `do` and `loop`.
     Unambiguous record spreads (`{ ...item; done = true }`) and record
     literals whose labels do not name an in-scope `let mut` variable work
     directly without parentheses; when a label collides with an in-scope
     `let mut` variable in a record position, wrap the record in parentheses
     (`FLICK-T074`).
3. A line that starts at the block column with an infix operator other than
   `-`, with `|`, `then`, `else`, `with`, `catch`, `where`, or with a closing delimiter
   continues the statement instead of starting a new one. This is what lets
   `|>` and `<|` pipelines, `match` and `catch` arms, `else` branches and the goal of a
   `proof` line up with their expression or declaration.
4. Inside `{ … }` of a record, record type or brace block the items align on
   the first item, which may follow `{` on the same line; items are separated
   by line breaks or `;`. `;` separates statements only inside braces.
5. Inside `( … )`, `[ … ]` and row braces line breaks do not matter, but a
   line starting left of the enclosing block's column ends the bracket (so a
   missing `)` does not swallow later declarations).
6. A closing delimiter may be dedented below the block it closes.
7. `else if` on one line continues the chain without opening a block.
8. In the body of a block that asks for it, as `ui { … }` does, the lines
   that continue a call are its arguments, one whole expression each, and
   the deeper lines under one of those are that line's own: `div props`,
   then a line for each child. A line that rule 3 or 5 makes a continuation
   stays one. Elsewhere such lines are the arguments token by token, as
   rule 2 has them.

```flick
# type UserId = UserId String
# type alias User = { name : String }
# type alias UserView = { title : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} User
# service Log =
#   info : String ->{} Unit
# to_view : User -> UserView
# let to_view user = { title = user.name }
#
load_view : UserId ->{Users, Log; NotFound} UserView
let load_view id =
  let user = Users.get id
  let view = to_view user
  Log.info view.title
  view

classify : Float -> String
let classify n =
  if n < 0 then
    "negative"
  else if n == 0 then
    "zero"
  else
    "positive"

total : List Float -> Float
let total xs =
  xs
  |> List.filter (> 0)
  |> List.sum
```

A line whose column matches no enclosing block, or a body expected on the next
line that is not indented, is one `FLICK-S009` diagnostic at that line:

```text
let between x =
  match x with
  | A ->
      foo
     bar        // FLICK-S009: column 6 continues nothing here
```

## Declarations

```text
file        = [module_header] { import } { decl | module_application }
module_header = ["private"] "module" ModulePath { module_params } [":" contract] ["exposing" exposing]
module_params = "(" Con ":" contract { "," Con ":" contract } ")"   // a parameterized module
contract    = ModulePath | module_params "->" contract ["with" "type" …]
import      = "import" ModulePath (import_group | ["as" Con] ["exposing" exposing])
import_group = "." "{" import_item { "," import_item } [","] "}"
import_item = ModulePath ["as" Con] ["exposing" exposing]
exposing    = "(" item { "," item } [","] ")"
item        = name | Con | Con "(..)" | ".." | "plugin" name   // see plugins.md
            | "module" ModulePath   // in a module header only, see modules.md
ModulePath  = Con { "." Con }

decl        = signature | let | rec_group | type_decl | kind_decl | error_decl
            | kind_sig | type_let
            | service | class | instance | foreign | module_contract | inline_module | proof
            | head { head_arg } ("{" { token } "}" | { token })   // a plugin's, to the next decl
attribute   = "@" name { name | String } | "@optimize" "(" ("speed" | "size" | "none") ")"   // before a declaration, a member or a variant
inline_module = "module" Con ["exposing" exposing] "=" indented { import | decl }
module_contract = "type" "module" Con "=" indented { module_member }
module_application = "module" Con "=" ModulePath "(" ModulePath { "," ModulePath } ")"
signature   = name ":" type
let         = "let" ["rec"] (name { atom_pattern } | pattern) [":" type] ["where" contract] "=" block
            | "let" "assert" pattern [":" type] "=" block ["as" String]
            | "let" "mut" name [":" type] "=" block            (in a block only)
rec_group   = "rec" "{" { signature | let } "}"
type_decl   = ["opaque"] "type" Con { param } ["=" variants] [deriving]
            | ["opaque"] "type" "alias" Con { param } "=" type [deriving]
            | "refined" "type" Con { param } "=" type "where" expr [deriving]    (a declaration of std's plugin)
            | ["opaque"] ("unboxed" | "untagged") "type" Con { param } "=" variants [deriving]
variants    = ["|"] variant { "|" variant }
variant     = Con { capture } ["=" literal] [":" type]
            // fields are atomic types; a literal only in an enum; `: type`, what a
            // constructor of a GADT builds, only in a `type` and without a literal
literal     = string | ["-"] number
param       = name | "(" name ":" kind ")"
deriving    = "deriving" Con { "," Con }
kind_decl   = "kind" Con { name } "=" ["|"] member { "|" member }
member      = Con { kind_atom }          // Fork (Tree k) (Tree k)
kind_atom   = name | Con { "." Con } | "(" kind { "," kind } ")"
kind_sig    = "type" Con ":" ["forall" name { name } "."] kind
            // the kind of this module's `type`, `type alias` or `type let` Con
type_let    = "type" "let" ["rec"] Con { atom_pattern } "=" index_block
index_block = block of: "let" (name { atom_pattern } | pattern) "=" index_block | type
            // local `let`s, then the result
error_decl  = "type" "error" Con { param } ["=" variant] [deriving]
service     = ("service" | "effect") Con { param } [ "=" operations ]
operations  = block of: [ "tail" | "abort" | "control" ] signature | let | type_decl
class       = "class" [super_ctx "=>"] Con { param } ["|" fundep { "," fundep }] ["=" class_members]
super_ctx   = super_item | "(" super_item { "," super_item } ")"
super_item  = type | "(" "forall" { binder } "." context "=>" type ")"
fundep      = { name } "->" { name }
instance    = "instance" [context "=>"] type ["=" members]
members     = block of: signature | let | type_decl
class_members = block of: signature | let | type_decl | law
law         = "law" name { atom_pattern | premise } "where" goal
contract    = block of: "require" expr | "ensure" expr   // one entry inline
foreign     = "foreign" [mode] name "from" ("global" String | "inline" String | String String) [metadata]
            | "foreign" [mode] "from" ("global" String | String) [metadata] "{" { foreign_entry } "}"
            | "foreign" "module" "inline" String
            | "foreign" "blocked" name String
foreign_entry = { attribute } [mode] name ":" type [String] [metadata]
native      = "@native" (String | "global" String | "inline" String | String String) "when" when_cond [metadata]
mode        = "pure" | "effect"
metadata    = indented lines: (meta_name | "no" meta_name) { atom | "mut" }
proof       = "proof" name { atom_pattern | premise } "where" goal "=" block
premise     = "(" name ":" goal ")"
goal        = "same_type" atom atom | "lawful" type ["from" expr] | expr
```

A `proof` states a property of the module's definitions, its goal after
`where`, and proves it after `=`: `proof same where same_type a a = refl`.
The compiler checks the proof and erases the declaration, which has no value
at run time. `equal`, `holds`, `same_type`, `lawful` and `refl` are names,
not keywords.

A `law` in a class states, as a goal does, what every instance satisfies,
and has no proof; the compiler erases it. A `proof` whose goal is
`lawful C T` proves the laws of `C` and of its superclasses of the instance
`C T` resolves to: its body is a record that names a proof for each law, and
holds the record of each superclass in the field of that superclass, as a
dictionary does.

A function's contract follows `where` between its parameters and its `=`:
`require e`, a `Bool` of the parameters, and `ensure e`, a function of the
result to a `Bool`, one entry a line or one inline. The compiler types a
contract against the function's signature, in a context of its own, so it
adds nothing to the function's type or its dictionaries. Neither clause
runs at runtime. Ordinary compilation rejects calls that demonstrably
violate `require` ([FLICK-T148](../errors/flick-t148/)). Use `flick prove`
to [verify the contract](../proofs/#function-contracts).

If checking the certificate rules out every input before reaching the body,
`flick prove` reports `FLICK-T146`. The implication holds, but its `ensure`
clauses give no guarantee for actual calls. A single reachable branch is
enough to avoid this warning. Use `--warnings-as-errors` to make it fail CI.

```flick
consume : Int -> Int -> Int
let consume available used
where
  require (0 <= used && used <= available)
  ensure (fun remaining -> 0 <= remaining && remaining + used == available)
=
  available - used
```

`module_application` is a file-level declaration. Writing it inside an
`inline_module` reports `FLICK-R019`; a `module_contract` is allowed there.

The right-hand side of `type` is always a list of variants, so
`type Wrapper = Wrap Float` is an ADT with one constructor; a transparent
alias, a record type included, is written `type alias`. `alias` is a keyword
only right after `type`. A field of a variant is an atomic type, as in a
constructor pattern: `Some (List a)`, `Handler (a -> b)`, and
`Circle (Point, Float)` has one tuple field where `Circle Point Float` has
two. Writing `of` before the fields is `FLICK-S010`.

`type error E` declares an error; its one constructor is named `E` too, and an
error with fields is `type error E = E T …`. A constructor named otherwise is
`FLICK-S007`.
Every named function has its full signature right above its `let` (see [Direct effectful calls](../../spec/01-direct-calls/)),
except that an instance method may take its signature from its class and
a [specialization](#effect-specialization) from the general declaration.
The parser accepts a signature without a definition. Later phases check the pairing.

```flick
module App.Shapes exposing (Shape(..), area)

import App.Geometry exposing (Point)
import Effect.Log as Log
# import File exposing (Path)
# import JsError as FsError

type Shape =
  | Circle Point Float
  | Rect { origin : Point; size : Point }
  | Empty
  deriving Eq
# type alias FsError = FsError.JsError
# area : Shape -> Float
# let area _ = 0.0

opaque type alias UserId = String

refined type Port = Float where fun n -> n > 0 && n < 65536
  deriving Eq, Ord

kind Nullability = NonNull | Nullable

type error NotFound = NotFound UserId

service Clock =
  now : Unit ->{} Float

class Eq a => Hash a =
  hash : a -> Int

class Collection c a | c -> a =
  empty : c

class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall m a. Monad m => m a -> t m a

instance Show Shape =
  let show = fun
    | Circle _ _ -> "circle"
    | _ -> "other"

read_text : Path ->{Async; FsError} String
foreign read_text from "./fs.js" "readText"
  arity 1
  catch FsError.from_js
  cancel signal

is_even : Float -> Bool
let is_even n = if n == 0 then true else is_odd (n - 1)

is_odd : Float -> Bool
let is_odd n = if n == 0 then false else is_even (n - 1)
```

## Attributes

An attribute is `@name` or namespaced `@ns.name`, optionally followed by word,
string, or numeric arguments (including negative numbers such as `-1`), which
commas may separate, before
a declaration, a member, a constructor variant, or a record type field. It is
metadata for the compiler, active backend, or an active plugin, not a resolved
name: plugins declare their accepted custom attributes and allowed targets via
`PluginMetadata.attributes`.

```flick
@label gauge
type Gauge = Gauge Float
```

| Attribute | Before | Says | See |
| - | - | - | - |
| `@implicit` | an instance | the instance converts between two types where the expected type is known | [implicit conversions](../classes/#implicit-conversions) |
| `@derive` | a class | a plugin derives it: that of the class's package, or of the package named, `@derive std` | [deriving](../classes/#deriving) |
| `@ts` (and backend type-form attributes such as `@go`) | a type or a service | backend-declared foreign type form, `none`, or `import` of a type of a package | [the form of a type](../codegen/#the-form-of-a-type) |
| `@native`, `@native pure` | indented after a top-level `let` body | environment-conditional native binding override over the Flick fallback body | [native overrides](../ffi/#native-overrides) |
| `@export "name"` | a top-level `let` function | exports the function to host callers under `"name"`; validated by the target backend | [host exports and libraries](../codegen/#host-exports-and-libraries) |
| `@inline`, `@inline always`, `@inline never` | the signature or `let` of a top-level function | a hint for the release optimizer, one per function | [inline hints](#inline-hints) |
| `@specialize pure`, `@specialize sync` | a top-level signature, `let` or `foreign`, a grouped foreign entry, or a metadata line on a foreign binding | an alternative implementation of the same function for a narrower callback type | [effect specialization](#effect-specialization) |
| `@optimize(speed)`, `@optimize(size)`, `@optimize(none)` | the signature or `let` of a top-level function | favors speed, compact code or minimal optimization in release | [optimization goals](#optimization-goals) |
| `@no_alloc`, `@no_alloc when wasm` | the signature or `let` of a top-level function | the target confirms that the function allocates no memory while it runs, or the build fails | [functions that do not allocate](#functions-that-do-not-allocate) |
| `@stores` | a type without constructors or a body, or a native type | its values keep the functions they are given | [qualifiers](../regions/#qualifiers) |
| `@capability Class`, `@capability Class when Class a, …` | a type without constructors or a body, or a native type | it has a storage capability, `Send`, `Share` or `DeepImmutable`, when each listed parameter has the class listed with it | [claimed contracts](../ownership/#storage-capabilities-send-share-deepimmutable) |
| `@reviewed "pkg@1.2.0 sha256:…"` | a type with `@capability` claims | the package and version whose representation someone reviewed for the claims; needed outside the built-in modules | [claimed contracts](../ownership/#storage-capabilities-send-share-deepimmutable) |
| `@label` | a type | its top-level values carry their names where the program runs; the kind, `@label gauge`, says which builds keep them | [observability](../observability/#labels) |
| `@cell`, `@maker`, `@owner` | a type; a value; a service | each value of the type holds one value; the value makes an atom, an action or a view; the service's handler owns what is made under it | [checks of calls](../plugins/#checks-of-calls) |
| `@lang`, `@sync` | a declaration; a service | built-in modules only: a lang item the compiler knows by its role; a service whose operations run at once | [direct calls](../../spec/01-direct-calls/) |
| `@name` / `@ns.name` (plugin-declared) | a declaration, variant, or record type field | plugin-defined metadata exposed to derives and editor hover | [plugins](../plugins/#what-a-plugin-gives) |

An unknown attribute, a misplaced one, or one with arguments it does not take
usually gives `FLICK-S014`. [Inline hints](#inline-hints),
[optimization goals](#optimization-goals) and
[allocation checks](#functions-that-do-not-allocate) have dedicated codes.
Hovering an attribute in the editor shows what it says.

### Effect specialization

A higher-order function needs only one public signature. The compiler can
check the same Flick body with both the general and the pure callback type.
This is how `Option.map` works. Here `bump` calls `apply` with empty service
and error rows (`r = none`, `e = none`).

```flick
apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

bump : Int -> Int
let bump = apply (+ 1)
```

A pure callback leaves the operation's own effects in place. For example,
the row `{Async | r; e}` of `SynchronizedRef.update` becomes `{Async}`.
In the result of `Stream.map`, the sums `r + r2` and `e + e2` simplify
to the source stream's `r` and `e` when the callback is pure.

For a different algorithm, put `@specialize pure` before another `let` of
the same name in the same module, outside any `rec` group. The compiler
derives the variant's type from the general signature. For `apply` it gets
`(a -> b) -> a -> b`. Callers see only the general signature.

```flick
# apply : (a ->{r; e} b) -> a ->{r; e} b
# let apply f x = f x
#
@specialize pure
let apply f x = x |> f
```

If a variant needs stricter ownership bounds, you can write its signature
between `@specialize pure` and `let`. The compiler checks it against the
general signature and checks each body. The author must ensure
that both implementations give the same result and preserve callback order
and error handling. For `List.map`, the pure implementation requires elements
that can be copied. A list of linear values uses the general implementation
even when the callback is pure.

`@specialize sync` can cover a callback that needs no services but can still
fail. For example, `Codec.transform` handles a decoder of type
`a ->{; SchemaError} b` this way. It uses the pure variant for `a -> b`
and the general one when the decoder needs services.

A [foreign binding](../ffi/#specializing-foreign-functions) can name just the
second host symbol. To share the Flick body and override only its pure
variant on some targets, use [`@native pure`](../ffi/#native-overrides).

### Inline hints

`@inline`, `@inline always` and `@inline never` stand before the signature or
the `let` of a top-level Flick function, including a `let rec`, a function of a
`rec { … }` group and a function written as clauses. A function takes one hint.

```flick
/// Squares a number.
@inline always
square : Int -> Int
let square x = x * x

@inline never
describe : Int -> String
let describe = fun
  | 0 -> "none"
  | _ -> "some"
```

| Hint | In release builds, by the contract of [#2088](https://github.com/bondiano/flick-lang/issues/2088) |
| - | - |
| `@inline` | the body is considered across module boundaries, and profitable expansion is favoured |
| `@inline always` | expansion is preferred even where the size heuristic declines; safety, visibility, recursion and resource limits still apply |
| `@inline never` | calls of the body stay calls; a closed call can still fold |

The compiler checks the hint and carries it with the function: on its value in
the IR, on every copy specialization makes of it and in the summary of an
exported function in its published `.iface`. The release inliner uses this
hint when deciding whether to expand a call. A selected `@native` override
still takes precedence over the Flick body, and the hint
promises nothing about purity, termination, allocation or a host compiler. A
malformed or misplaced hint is `FLICK-S032`, a second hint of one function
`FLICK-T112`, and a hint before a declaration that is no Flick function with a
body, such as a value, a type, a record field or a `foreign` declaration,
`FLICK-T113`.

### Optimization goals

Use `@optimize` once before the signature or the `let` of a top-level
function, including a member of a `rec` group. The goal applies to the
body, its nested lambdas and copies made by specialization. You can also
write the mode without parentheses, as in `@optimize speed`.

```flick
@optimize(speed)
score : Int -> Int
let score x = x * 3 + x * 5

@optimize(size)
report : Int -> String
let report x = show (score x)

@optimize(none)
trace : Int -> String
let trace x = report (x + 1)
```

| Goal | What the release optimizer does |
| - | - |
| `speed` | Tries additional safe inlining opportunities within the compiler's work and growth limits. |
| `size` | Keeps a call when expanding it would grow the simplified IR. An explicit `@inline always` on the callee can override this size preference. |
| `none` | Skips optional body rewrites and prevents inlining into or out of this function. |

An unannotated function uses the target's default policy. Debug builds
ignore the goal. The compiler still checks types and ownership, lowers
calls to the target's calling convention and checks `@no_alloc`. A selected
`@native` implementation replaces the Flick body as usual. These hints
cannot guarantee a particular running time or binary size, or prevent a
host compiler or JIT from optimizing the generated code.

A missing or invalid mode gives `FLICK-S034`. Using the attribute twice,
putting it on a non-function or combining `@optimize(none)` with `@inline`
or `@inline always` gives `FLICK-T147`. You can combine it with `@inline never`.

### Functions that do not allocate

`@no_alloc` stands before the signature or the `let` of a top-level Flick
function. It demands that the function allocates no memory from entry to return,
also when it fails with a typed error. The build proves this for the chosen
target and profile or stops with `FLICK-T145`: nothing is assumed, and a
measured count of zero is not a proof.

```flick
import Bytes

/// How many bytes from `i` on are at least 128.
@no_alloc when wasm
count_high : Bytes.Bytes -> Int -> Int -> Int
let count_high bytes i total =
  if i >= 0 && i < Bytes.length bytes then
    let found = if Bytes.get i bytes >= 128 then 1 else 0
    count_high bytes (i + 1) (total + found)
  else
    total
```

Direct WebAssembly, the native backend and the Engine of the VM confirm the
demand: each follows every call of the code that will run, in debug and in
release builds apart, and names the calls that lead to an allocation. The native
backend, also for `native/wasm32`, has a list of the functions of its runtime
that take no memory; a call of any other one is an allocation. The VM keeps more
values in objects, so it confirms fewer functions: see
[what the VM confirms](../vm/#functions-that-do-not-allocate). JavaScript and Go
refuse a program that runs such a function, since the JavaScript engine and the
Go compiler decide about memory on their own. `@no_alloc when wasm` limits the
demand to the targets the condition holds for, with the condition of
[native overrides](../ffi/#native-overrides). The other targets build the function as usual, without the
guarantee.

| In the function or in what it calls | Counts as an allocation |
| - | - |
| a request to the target's allocator, also one served from a freed block | yes |
| growing memory, or storage that grows on demand | yes |
| a list, record, tuple, closure, `Some x` or an error with a payload | yes, unless the target keeps it out of memory |
| a call of a function value, or of a host function without evidence | yes: its code is unknown |
| storage made on first use, such as a lazy static | yes, at that use |
| the arguments, and buffers the caller made | no: they exist before the entry |
| writing into, or copying into, memory that already exists | no |
| taking and returning a ready slot of a reserved pool, or a bump inside a reserved arena | no, but a wrapper around the result is one |
| the adapter a component puts around an export to convert its arguments and result | no: it runs outside the function, and it does allocate; [`--memory-report`](../cli/#memory-profile-and-report) lists these adapters |
| stack space | no: `@no_alloc` does not bound the stack |
| what leads only to a defect, such as building its message | not on the VM and not in the runtime of the native backend, since the function never returns; direct WebAssembly counts it |

So `Bytes.get` reads the byte alone, and `Buffer.Local.set` writes in place,
where `Bytes.at` allocates its `Some`. Direct WebAssembly builds none when a
`match` takes the result of `Bytes.at` apart at once, with arms such as
`Some byte`, `Some 10 | Some 13`, `None` and `_`; a result that has a name, also by
`as`, or goes to another function is built. The demand says nothing about
running time, suspension or copying. The optimizer never expands such a function
at its calls, so the checked code is the code that runs. Every copy
specialization makes is checked, and a function the program never reaches
demands nothing.

A function takes one `@no_alloc`, not together with `@inline`. A malformed or
misplaced one is `FLICK-S033`; a second one, one beside `@inline`, and one
before a declaration that is no Flick function with a body are `FLICK-T144`.

## Types, rows and kinds

```text
type        = "forall" name { name } "." type
            | "exists" Con ":" contract "." type    // the witness of an `unpack`
            | union "=>" type                  // constraint(s): `Show a =>`, `(Show a, Eq a) =>`
            | ["~" | "erased"] (named_param | union) ["->" [effects] type] // right associative; `~` marks a suspended parameter, `erased` an erased witness parameter
            | lambda_head atom_pattern { atom_pattern } "->" index_block
            | "if" type "then" index_block "else" index_block
            | "match" type "with" { "|" pattern "->" index_block }
named_param = "(" name ":" type ")"            // optional parameter name left of `->`
effects     = "{" [services] [";" [row]] "}"   // written `->{` with no space
            | Con { "." Con }                  // `->Orders`, `->Sets.Orders`
services    = element { "," element } ["|" union]  // a row of services
element     = "mut" name | union               // `mut s`: the local state of region `s`
row         = union { "," union } ["|" union]  // `none`, `r`, `Users, Log | r`
union       = app { op app }                   // `+`: row or capture union, or a sum
            // other operators of the operator table except `orelse`, on indices,
            // at the binding powers of terms
app         = capture { capture }
capture     = atom { "^" (name | "(" type ")" | "{" … "}") }
atom        = name | Con { "." Con } | "none" | "(" ")" | "(" type ")"
            | "(" type "," type { "," type } ")"
            | ["-"] number | char | "[" [type { "," type }] "]"   // indices
            | "{" slot { (";" | line break) slot } ["|" union] "}"
            | "{" [services] [";" [row]] "}"       // a row of services, and its errors
slot        = { attr } (["mut" | "atomic"] field | field "?") ":" type
```

- An arrow parameter may optionally carry a documentation name: `(needle : String) -> (haystack : String) -> Bool`, `~(action : Eff {Log} {} Int) ->{Log} Int`, or `erased (proof : Eq a b) -> a -> b`. The name does not bind a type variable and is ignored by type equality.
- `a -> b` and `a ->{} b` (`a ->{none; none} b`) are the same pure function type
  (`flick fmt` canonicalizes empty rows to `->`); `a ->{r; e} b` with non-empty
  services `r` or errors `e` (including the sealed built-in hierarchy
  `Alloc ⊆ State ⊆ IO`) is an effectful call (see [Specification](../../spec/),
  [Values of computations and their execution](../../spec/02-computations/)).
  `-> {` with a space is an arrow to a record
  type. A record touching its arrow, `->{ x : Int }`, is `FLICK-S007` and a
  spaced row applied to the result, `-> {r; e} b`, is `FLICK-T002`; the fix of
  each adds or removes the space.
- When a single [set of services and errors](../services/#sets-of-services-and-errors)
  without arguments supplies the whole row, `A ->Orders B` means `A ->{...Orders} B`.
  With a space after the arrow, `A -> List B` is a pure function returning `List B`.
- `none` is the empty row literal. An arrow side left out is empty too:
  `->{; E}` is `->{none; E}`, `->{R}` is `->{R; none}` (see
  [effects.md](../effects/#empty-rows-none)). `{Users, Log}` is a closed row, a
  trailing `| r` opens it.
- `T^c`, `T^{s}`, `T^(c + d)` qualify a type with the captures it holds; `^`
  binds tighter than application, so `List a^c` is `List (a^c)`.
- Kinds use the same grammar: `Type`, `Type -> Type`, `ServiceRow`, the index
  kinds `Nat`, `Int`, `Char`, `Symbol`, `List k` and `(k, l)`, and the kinds
  `kind` declares, applied to their arguments: `Tree Nat`. `List Nat` is a
  list of indices; `List Int` in a type is the type of lists of values.
  `forall k l.` binds kind variables only at the start of a kind signature;
  each use of the declaration chooses them again.
- A `kind` with parameters gives each member a kind for every argument:
  `Leaf : k -> Tree k`. A kind that uses itself does so only in strictly
  positive positions (`FLICK-T098`), and a member may share its kind's name.
- Index expressions stand wherever a type does: literals, lists, operators,
  `fun`, `if`, `match`, and local `let`s in the block of a `type let`. A
  keyword form owns the `->` after its parameters or pattern; elsewhere `->`
  is an arrow type. `type F : K` gives the kind of a declaration of the same
  module, before or after it.
- The body of a `type let` has the kind its signature gives. A number takes
  the kind expected of it, `Nat` when nothing says and `Int` when it is
  negative; a list has one kind of element; `if`, `&&` and comparisons use
  `Truth`; a `fun` parameter has one kind. The arms of a `match` cover the
  kind (`FLICK-T099`): `0` and `Succ n` cover `Nat`, `[]` and `[x, ...rest]` a
  list.
- Type-level numbers are exact, unlike the numbers of a running program
  ([Numbers](../numbers/)): `18446744073709551615 + 1` is
  `18446744073709551616`, and a number has at most 128 bits. A result past
  them is the resource limit `FLICK-T100`, never a wrapped value. `/` and
  `%` are Euclidean, so `(-7) % 4` is `1`, and a zero divisor is outside
  their domain (`FLICK-T096`). A `Nat` subtraction below `0` is outside its
  domain too: an `Int` index is signed. A `Char` is one Unicode scalar,
  and an escape that is not one is `FLICK-S005`. A `Symbol` is a sequence
  of scalars, kept as written without normalization: `Symbol.Uncons "🙂ё"`
  is `Some ('🙂', "ё")`, `Symbol.Uncons ""` is `None`, and `Symbol.Cons`
  puts a scalar in front. `Option k` is the kind of `Some x` and `None`,
  which `import Row exposing (Some, None)` names at the type level.
- Where a type is written, an application of a `type let` reduces to its
  value: `Compose Not Not Yes` is `Yes`, and `Twice = Compose Not Not` is a
  function that keeps both. An argument is computed only when the body uses
  it, so `If Yes 3 (Count 1000000)` is `3`. A `match` tries its arms in
  order and waits when its subject is not known: `ElemOrSelf t` stays as it
  is until `t` is, and equals another type only once it reduces
  (`FLICK-T101`): a call is never taken apart, so `F a ~ F b` says nothing
  of `a` and `b`. Two calls of one function that wait are equal when
  their arguments reduce to the same: `F (1 + 1)` is `F 2`. A function
  whose own type waits on a call, such as `pick : ElemOrSelf t -> t ->
  ElemOrSelf t`, compiles: each use passes what the call reduces to
  there. A declared type whose field, or whose opaque body, waits on such
  a call compiles the same way: `type Holder t = Holder (ElemOrSelf t)`
  takes the call's answer as one more parameter, and `Holder (List Int)`
  passes `Int`. A call over the index of a GADT constructor is not
  compiled yet (`FLICK-P012`).
  A type-level function goes where a function is expected, not where a
  declared type matches its parameter (`FLICK-T102`). The same reduction
  computes the record types in [Row primitives](../classes/#row-primitives),
  and a `type let` of another module reduces from the body its interface
  carries. An exposed `type let` may name, in its kind and in what it
  reduces to, only what its module exposes, and may not see through an
  opaque alias of its module (`FLICK-T105`). A reduction has a budget of
  steps, nesting and size, and the error names the limit that ran out and
  the calls that spent it (`FLICK-T100`); a primitive
  outside its domain, such as a division by zero, or an operation that
  rejects its input is `FLICK-T096`.
- `type let rec F …` may call itself, and the checker keeps its body only
  when every such call passes, at one parameter chosen for all the calls, a
  part that a `match` takes apart from that parameter: the tail `rest` of
  `[x, ...rest]`, the `m` of `Succ m`, a field of a member of a kind, or the
  rest of a symbol that `Symbol.Uncons` gives. The other parameters may
  grow, as the accumulator of a fold does, so each reduction ends. A call
  on any other argument is `FLICK-T103`. The function passed on, kept or
  partly applied in its own body, and a cycle through several `type let`s,
  are `FLICK-T104`; a cycle without `rec` is `FLICK-T096`. A refused body
  keeps its calls, which wait. Once checked, the function goes wherever a
  function does, as in `Map (Map Not)`.

```flick
kind Truth = Yes | No

type Not : Truth -> Truth
type let Not x =
  match x with
  | Yes -> No
  | No -> Yes

type Xor : Truth -> Truth -> Truth
type let Xor x y = if x then Not y else y
```

```flick
import Row exposing (Some, None)

type Rebuild : Symbol -> Symbol
type let Rebuild s =
  match Symbol.Uncons s with
  | None -> ""
  | Some (c, rest) -> Symbol.Cons c rest

type NextSeat : Int -> Int
type let NextSeat n = (n + 1) % 4
```

```flick
kind Tree k = Leaf k | Fork (Tree k) (Tree k)

type Leftmost : forall k. Tree k -> k
type let rec Leftmost t =
  match t with
  | Leaf x -> x
  | Fork l _ -> Leftmost l
```

```flick
# type alias User = { name : String }
#   deriving Schema
# type alias Settings = { theme : String }
#   deriving Schema
# type error NotFound = NotFound
# type error SaveError = SaveError
# service Users =
#   get : String ->{; NotFound} User
# service Log =
#   info : String ->{} Unit
# import App.Ui exposing (SaveProps)
#
decode_pair :
  (forall a. Schema a -> Unknown ->{r; SchemaError} a) ->
  Unknown -> Unknown ->{r; SchemaError} (User, Settings)
# let decode_pair decode user settings = (decode User.schema user, decode Settings.schema settings)

open_rows : a ->{Users, Log | r; NotFound | e} b
# let open_rows _ = todo

fields : forall fields. { name : String | fields } -> { name : String }
# let fields record = { name = record.name }

save_with :
  SaveProps c -> (Eff {Users} {SaveError} Unit)^c
# let save_with _ = task { () }
```

### Local state blocks

`mut { … }` opens a fresh storage region. In `mut heap { … }`, the name
`heap` refers to that region in type annotations inside the block. Each
nested block introduces its own region. A helper can name its caller’s
region in its signature.

| Signature | What the call can do |
| --- | --- |
| `answer : Unit -> Int` | Return a pure result, including one computed inside a private `mut` block. |
| `tick : Unit ->{} Unit` | Run an effectful operation with empty service and error rows. |
| `increment : Local s Counter ->{mut s} Unit` | Update a counter in the region `s` supplied by its caller. |
| `bump : Local s Counter ->{mut s; Full} Unit` | Update it, or fail with `Full`, which a `try` handles. |
| `log : Local s Counter ->{mut s, Log; Full} Unit` | A runtime call that also needs the region `s`. |

## Expressions

```text
block       = statement { line break statement }
statement   = "let" pattern "=" block "else" block
            | "let" ["lazy"] ["mut"] … | signature | (name | expr "." name | expr "[" expr "]") assign_op block
            | "defer" "{" block "}" | "errdefer" "{" block "}" | expr
            | "use" { atom_pattern } "<-" expr      // the statements after it are its body
assign_op   = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "++="
lambda_head = "fun" | "\"
expr        = lambda_head atom_pattern { atom_pattern } "->" block
            | lambda_head fun_clause { fun_clause }
            | [label [":"]] "loop" "{" block "}"
            | [label [":"]] "while" expr "do" block
            | "break" [label] [expr] | "continue" [label]
            | "match" expr "with" arm { arm }
            | "try" block "with" handler_arm { handler_arm }
            | "if" expr "then" block [ "else" (if_expr | block) ]
            | "pack" ModulePath "as" contract | "unpack" expr "as" Con ["," name] "in" block
            | "lazy" expr                    // binds as `await`: `lazy f x` is `lazy (f x)`
            | operator expression over application [ "catch" arm { arm } ] (see the operator table)
arm         = "|" or_pattern ["when" expr] "->" block
fun_clause  = "|" or_pattern { "," or_pattern } ["when" expr] "->" block
handler_arm = arm | "|" "return" or_pattern "->" block
            // an operation's arm is `| E.op p… -> …`, a pattern whose path ends in a name
application = postfix { argument }
argument    = "_" | postfix                     // at most one `_` per application
postfix     = atom { step | "[" expr "]" | "?" } // no space before any of them
step        = "." name | ".?" name              // no space inside
atom        = name | Con { "." Con } ["." name] | Float | BigInt | String
            | accessor | projection
            | "true" | "false" | "()" | "(" expr ")" | "(" expr ":" type ")"
            | "(" section_op ")" | "(" section_op operand ")" | "(" operand section_op ")"
                                            // `-` has no right section: `(- x)` negates; `FLICK-S023`
            | "(" expr "," expr { "," expr } ")" | "[" [expr { "," expr } [","]] "]"
            | "_" | placeholder                // a `_` or `_1` inside makes it a section
            | "{" [record_entry { (";" | line break) record_entry } [";"]] "}"
            | "task" "{" block "}" | "lazy" "{" block "}" | "ui" "{" block "}"
            | "do" "{" do_stmt { ";" | line break … } "}"
            | [label [":"]] "for" ("{" clause_list "}" | clause_list) ("yield" expr | "do" block)
            | "scope" [name] "{" block "}"
            | "provide" expr { "," expr } [","] "{" block "}"
            | "mut" [name] "{" block "}"
            | head { head_arg } ["{" { token } "}"]
                                            // a head an import exposes as `plugin head`, with an
                                            // argument or a body; `cli` with its body
section_op  = "+" | "-" | "*" | "/" | "%" | "**" | "++" | "==" | "!=" | "<" | "<=" | ">" | ">="
operand     = expr                              // binds tighter than its section_op, which is the root of the expression the missing operand completes
head_arg    = name | Con | Number | String | "." | "(" { token } ")"   // on the head's line
record_entry = field "=" block | name | "..." expr
accessor    = step { step }                     // no space inside
projection  = ".{" field { (";" | line break) field } [";"] "}"
do_stmt     = bind { "and" bind } | "if" expr | statement
bind        = or_pattern "<-" expr
clause_list = for_clause { ";" | line break | before "if" … for_clause }
for_clause  = or_pattern "<-" expr | "if" expr | let_decl
clause      = ("from" | "join" | "left_join") name "in" expr
            | clause_word expr { "," expr }
```

You can write `\` in place of `fun`. The same parameter and pattern rules
apply. For example, `\x y -> x + y` takes two arguments and `\(x, y) -> x + y`
takes one pair. This also works for functions with clauses
(`\ | Some x -> x | None -> 0`) and for type-level functions.
`flick fmt --layout-only` keeps the spelling you chose and puts the first
parameter right after `\`.

```flick
sum_of_squares : List Int -> Int
let sum_of_squares = List.fold_left (\sum x -> sum + x * x) 0
```

For a lambda that just reads a field, the default [`short-functions` rule](../project/)
requires an accessor. In the example below, `flick check --fix` rewrites the
call to `List.map .email users` whether you start the lambda with `fun` or `\`.

```flick keep
type alias User = { email : String }

users : List User
let users = [{ email = "ada@example.org" }]

emails : List String
let emails = List.map (\user -> user.email) users
```

`do { … }` sequences its statements through the Prelude's `Monad`:
`p <- e` is `flat_map (fun p -> rest) e`, a bare expression is bound to
nothing, `if c` without `then` is `if c then rest else nothing` of
`Alternative`, `let` scopes over the rest, and the last statement is an
expression of the block's monad. The pattern after `<-` must be irrefutable,
and the rest of the block is a pure function: a runtime call there is
`FLICK-E001` (see [`do`, `for` and comprehensions](../../spec/04-higher-order/#do-for-and-comprehensions)).
`p <- a and q <- b` binds both independently through `map2` of
`Applicative`: neither value sees `p` or `q`, and a group followed only by
`pure e` needs no `Monad`. `and` is a word only there; elsewhere it is a name.
`for { x <- xs; if p x } yield e` is a lazy `Seq`: one generator runs
the clauses on each iteration. `x <- source` takes the elements of an
`Iterable` source (`List`, `Seq`) and skips those the pattern does not match,
`if c` skips the element unless `c`, and `let` scopes over the rest; the
clauses make Sync calls at most, reading the services of the
stage that builds the sequence. `[for … yield e]`, a `for` alone in brackets, is the strict
`List` of the same elements, built with a loop. Without braces the clauses
are separated by `;`, and a guard's `if` starts a new one. `do body` in place
of `yield e` runs the body, a `Unit` block, for each element right there:
the clauses and the body may make runtime calls, which join the rows of the
function, and the loop is a `for…of` inside its computation.
`<-` outside a `do` or `for` block is `FLICK-S013`; a comparison with a negative number
is written `a < -1`.

`use p … <- e` is a statement whose body is the rest of its block: the
statements after it are a function of its patterns, atoms separated by
spaces as the parameters of `fun` are, and `e` is applied to that function.
It means `e (fun p … -> rest)`, and `use <- e` means `e (fun () -> rest)`, so
a function that takes a callback, as `ScopedRef.use r` does, reads as a line
of the block. The types, effects, captures and regions are those of the
written-out `fun`, and so are its limits: the rest of the block cannot assign
a `let mut` around the `use`, `break` out of a loop around it or `defer` into
its `scope`, and the error then points at the `use`. `use` is the head of this
statement only where `<-` follows it before the statement ends; elsewhere it
is a name. Nothing after it in its block is `FLICK-S030`, and a `use` in a
`do` block or the clauses of `for`, where `<-` binds through `Monad`, is
`FLICK-S031`.

```flick
bracket : String -> (String -> a) -> a
let bracket name f = f ("<" ++ name ++ ">")

pair : Unit -> String
let pair () =
  use a <- bracket "a"
  use b <- bracket "b"
  show (a, b)

pair_written_out : Unit -> String
let pair_written_out () = bracket "a" (fun a -> bracket "b" (fun b -> show (a, b)))
```

Postfix `e?` evaluates `e` once. Write `(f x)?` to unwrap the result of a
call. In `f x?`, only `x` is unwrapped.

- On an `Option`, `Some x` gives `x` and `None` returns `None` from the
  nearest function, which must return an `Option`.
- In a runtime stage, a `Result (Errors e) a` (including a single declared
  error) keeps the meaning of `from_result`. A failure joins the stage's
  error row, even when the function returns a `Result`. A `result { … }`
  block catches these failures as usual.
- Otherwise, if the nearest function is known to return `Result target b`,
  `Ok x` gives `x` unchanged. The first `Err e` skips the rest of the
  function and returns `Err e` for the same error type, even without `std`.
  For a different error type `source`, `?` calls `from_value` once through
  the unique `From target source` instance. The `From` class comes from
  `std`, and you can define the instance yourself. `?` never chains
  conversions or uses `Into` or `TryInto` to convert the error.

An early return cannot cross a `task`, `scope`, `provide`, `try`, `catch` or
a separately executed `for` clause. It must leave no live linear value behind.
Returning an `Err` is ordinary completion for cleanup purposes. In this example,
`increment (Ok 41)` gives `Ok 42` and `increment (Err Offline)` gives
`Err (Database Offline)`.

```flick
type DbError = Offline
type AppError = Database DbError

instance From AppError DbError =
  let from_value = Database

increment : Result DbError Int -> Result AppError Int
let increment r = Ok (r? + 1)
```

Here the expected `Int` fixes the destination of `try_into`. Together with
`String` this determines `Int.ParseError`. Only then does `?` select
`From InputError Int.ParseError`. Calling `read_next "12"` gives `Ok 13`.

```flick
type InputError = BadNumber Int.ParseError

instance From InputError Int.ParseError =
  let from_value = BadNumber

read_next : String -> Result InputError Int
let read_next s = Ok ((try_into s)? + 1)
```

`todo` (optionally followed by a string) is an expression of any type, and
`echo` without an operand is a function, as in `x |> echo`. So is `not`,
the function `Bool -> Bool`: `List.map not flags`, `Option.map not flag`. As
an argument of an application `not` is always that function, so `f not x`
passes it and `f (not x)` negates `x`. `_` is a type
only in a signature or annotation. As a direct argument of an application, `_`
is an expression hole capturing one argument: `f a _ c` means `fun h -> f a h c`.
Because application binds tighter than `|>` and `<|`, `x |> f a _ c` and
`f a _ c <| x` pass `x` into that argument position. Evaluation follows the
desugared `fun`: `x |> f y _` evaluates `x` before the closure runs `f`, `y` and
the parameter, and regions and captures follow ordinary `fun` rules. A nested
application is separate (`f (g _) _` is `fun h -> f (fun k -> g k) h`). At most
one `_` is allowed per application (`FLICK-S017`).

Any other `_`, and every numbered placeholder `_1`, `_2`, …, belongs to the
innermost parentheses or tuple around it, which are then an expression
section: `(_.price * 0.9)`, `(_2 - _1)`, `(_, 0)`. A section has one `_` or
placeholders numbered from `_1` without gaps; it has no hole alone, `(_)`,
and holes never cross into an enclosing section, so `(_1 + (_2 * 2))` is two
sections (`FLICK-S024`). A `fun`, a `let`, `task`, `lazy`, `scope`, `provide`
and a plugin block are barriers: a hole inside them needs its own
parentheses. Parenthesizing a direct application hole keeps its owner:
`(f _)` is `f _`. A `_` outside both is `FLICK-S018`, a placeholder outside a
section `FLICK-S022`. A section is checked, evaluated and lowered as the
`fun` it stands for: `(_2 - _1)` is `fun a b -> b - a`, `(+ 10)` is
`fun x -> x + 10`, a repeated placeholder is one parameter, and making a
section runs nothing. Hover on `_` shows its inferred parameter type, and rename refuses
`_`.

```flick
label : String -> String -> String -> String
let label open mid close = open ++ mid ++ close

wrapped : String -> String
let wrapped name = name |> label "[" _ "]"

wrapped_right : String -> String
let wrapped_right name = label "[" _ "]" <| name
```

A `.` right before a name, where no value stands before it to have that
field, starts an accessor: `.name` is the function `fun r -> r.name`, and
`.address.city` reads the fields in turn, `fun r -> r.address.city`. The dots
and names of a path are written without spaces. An accessor is a value like
any function: an argument (`List.map .address.city users`), the end of a
pipeline (`user |> .name`), applied at once (`.name user`), bound to a name or
kept in a list. `f .name` applies `f` to the accessor, while `f.name` reads a
field of `f`; `user .name` applies `user` to it, and the error on that offers
to glue them into `user.name`. A path holds field reads only: `.age + 1` adds
a number to a function, so write `fun u -> u.age + 1`, and `.email?` applies
`?` to the accessor, so write `user.email?` or `fun u -> u.email?`. A step
without its name, as in `.address. users`, is `FLICK-S007` at its dot. Its
parameter has no name of its own: no hover, completion or rename shows one.
How an accessor is typed is in [Records](../types/#records).

```flick
type alias Address = { city : String }
type alias User = { name : String; address : Address }

cities : List User -> List String
let cities = List.map .address.city _

name_of : User -> String
let name_of user = user |> .name
```

Use a projection such as `.{ id; email }` to select several fields from the
same record. For each user, `contacts` builds a record containing only `id`
and `email`, leaving out `active`.

```flick
type alias User = { id : Int; email : String; active : Bool }
type alias Contact = { id : Int; email : String }

contacts : List User -> List Contact
let contacts = List.map .{ id; email } _
```

A projection is a unary function. Call it directly (`.{ id; email } user`)
or pipe a record into it (`user |> .{ id; email }`). The braces determine
the result even for a single field. `.id user` returns the value while
`.{ id } user` returns the record `{ id = user.id }`.

Keep the dot and opening brace together. List at least one field, separate
labels with a semicolon or a line break and use each label only once.
To rename a field or read a nested one, use a lambda such as
`\u -> { city = u.address.city }`.

A step written `.?name` is optional: it reads a field of the `Option` right
before it. On `Some r` it reads `r.name` and the path goes on; on `None` the
whole path is `None`, and no step after it is read. Rooted or an accessor, the
path means the same: `user.address.?city`, `user |> .address.?city`,
`maybe_user |> .?address.?city`. A path with an optional step is the `Option`
of what its last step reads, wrapped once however many `.?` it has (see
[Records](../types/#records)). Each `.?` takes off one `Option`, and a plain
step after it reads inside its `Some`: `.address.?street.name`. The root is
evaluated once, and a `None` ends only the path: the next statement runs. A
path ends at the parenthesis around a value, at a binding, an application and
a new `|>`: `(maybe_user.?address).?city` and
`maybe_user |> .?address |> .?city` read `city` of an `Option Address` that
one `.?` left, and are `FLICK-T003`. Parentheses around the accessor itself,
as in `(.?address.?city)`, change nothing inside it. `value?.field` is the
postfix `?` followed by a plain field, so a `None` returns from the function;
`value.?field` returns from nothing and is an `Option`. A `?` after a path
applies to its result: `value.?field?` is `(value.?field)?`.

An adjacent `[expr]` with no intervening space indexes a collection through the
`Prelude` class `Index c k r v` and defaults to `Option v` without hidden
out-of-bounds defects: `xs[0]`, `config["port"] orelse 8080`, `users[0]?.name`,
`users[0].?name`, `matrix[i]?[j]`, `state.items[k]`, `List.map (_[0]) rows`.
On concrete proof-capable collections (`List`, `Bytes`, `Chunk`, `Buffer`,
`HashMap`), when path facts or loop invariants prove the read and context does
not expect an `Option`, `c[k]` infers `v` directly and lowers to the proven
`get` operation.
Keeping a space before `[` preserves function application to a list literal:
`f [1, 2]` calls `f` on `[1, 2]`, and `flick fmt` keeps `xs[i]` tight and
`f [1, 2]` spaced.

On mutable indexed containers implementing `IndexMut c k r e v` (such as
`Local.Array.Array s a` inside `mut s { … }`), `arr[i] = v` and compound
updates `arr[i] op= v` perform checked in-place writes in `{r; e}` (failing
with `Local.Array.IndexError` when `i` is out of bounds and leaving the array
unchanged). Compound updates evaluate receiver, index, and right-hand side once
left to right. Writing through an immutable container such as `List` or
`HashMap` fails with `FLICK-T069`; writing outside the required `{mut s}`
region fails with `FLICK-E001`.

```flick
import HashMap
import Local.Array as Array

first_item : List Int -> Option Int
let first_item xs = xs[0]

port_or_default : HashMap.HashMap w String Int -> Int
let port_or_default cfg = cfg["port"] orelse 8080

bump_first : List Int -> List Int
let bump_first xs =
  mut {
    let arr = Array.from_list xs
    ignore (result { arr[0] += 1 })
    Array.to_list arr
  }
```

```flick
type alias Address = { city : Option String }
type alias User = { name : String; address : Option Address }

city : Option User -> Option (Option String)
let city maybe_user = maybe_user |> .?address.?city

city_of : User -> Option (Option String)
let city_of user = user.address.?city
```

`if` is an expression; without `else` it is `Unit`, and so must be its `then` branch (an `else ()` gets the warning `FLICK-T028`). A branch in braces holds statements: `if a > b then { low = b; high = a }`. `ignore e` discards a non-`Unit`
result of an intermediate statement (see [Direct effectful calls](../../spec/01-direct-calls/)). `await e` calls `Awaitable.await e`.
`task { … }` builds a deferred computation (see [Values of computations and their execution](../../spec/02-computations/)).

After `provide`, list one or more [layers or service implementations](../services/#layers-and-provide)
separated by commas. You can put each item on its own indented line.
The last comma is optional. The `{` starts the body, so wrap a record
literal in parentheses, as in `provide S ({ op = … }), live { … }`.

A plugin block keeps its arguments and body as tokens for its plugin, which
reads them (see [plugins](../plugins/)). `cli "name" { … }` is the block of
the plugin of `std`: it reads the clauses, and checks aliases on an `arg` and
duplicate names, while the types of `Cli` check the options (see [CLI eDSL:
flags, arguments and subcommands](../../spec/08-type-programming-and-edsl/#cli-edsl-flags-arguments-and-subcommands)). A `///` comment right above a `flag`, `arg` or
`subcommand` clause is its help text.

```flick ignore several statements shown without the declarations around them
load_twice : UserId ->{Users; NotFound} (User, User)
let load_twice id =
  let request = task { Users.get id }
  let first = await request
  let renamed = { ...first; name = "Ada" }
  (renamed, await request)

find_optional : UserId ->{Users; DbUnavailable} Option User
let find_optional id =
  try
    Some (find_user id)
  with
  | NotFound _ -> None

read_config : Path ->{FileSystem; OpenError, ReadError} String
let read_config path =
  scope {
    let file = File.open_scoped path
    File.read_all file
  }

balances : Sql.Template Pg Sql.ReadOnly { user_id : UserId } BalanceRow
let balances =
  sql params {
    from user in Users
    left_join account in Accounts
      on account.user_id == user.id
    where user.id == params.user_id
    select { name = user.name; balance = account.balance }
  }

deploy : Cli.Command {Platform} none
let deploy =
  cli "deploy" {
    description "Deploy the current build"
    /// Print the plan without applying it
    flag dry_run "d" : Bool
    flag region : Option String
    arg targets : NonEmpty String
    handle fun { dry_run; region; targets } -> Deploy.run dry_run region targets
  }
```

## Patterns

```text
or_pattern   = as_pattern { "|" as_pattern }
as_pattern   = pattern { "as" name }
pattern      = Con { "." Con } { atom_pattern } | atom_pattern
atom_pattern = "_" | name | Con | ["-"] Float | ["-"] BigInt | String | "true" | "false"
             | "()" | "(" or_pattern ")" | "(" or_pattern ":" type ")"
             | "(" or_pattern "," or_pattern { "," or_pattern } ")"
             | "[" [list_item { "," list_item }] "]"
list_item    = or_pattern | "..." (name | "_")
             | "{" field ["=" or_pattern] { ";" | line break … } "}"
```

An as-pattern `p as x` matches `p` and also binds `x` to the whole matched
value without re-evaluating the scrutinee. `as` binds tighter than `|` and
looser than constructor application: `Some x as opt` reads as
`(Some x) as opt`, `A | B as x` reads as `A | (B as x)`, and `(A | B) as x`
binds the whole or-pattern. In `let`, `let ... else`, `let assert`, `do`, and
`for` bindings, top-level `as`-patterns work directly (`let Some x as opt = …`);
in `fun` parameters, parenthesize them like constructor patterns
(`fun (Some x as opt) -> …`).

A record pattern field without `= pattern` binds a variable named like the
field. `...rest` may only be the last item of a list pattern; it binds the
rest of the list. Or-patterns and guards follow Rust's rules (see [Variants, guards and or-patterns](../../spec/06-typescript-and-ffi/#variants-guards-and-or-patterns)): every alternative binds the same names, a name is bound at
most once per pattern or per function's parameters (`FLICK-S012`), and a
guard `when e` covers the whole arm. A `|` at the start of a line inside an
arm's pattern continues the or-pattern; after `->` it starts the next arm.
In `try … with` and `catch`, an or-pattern may also combine distinct
`type error` constructors (`| NotFound p | Forbidden p -> …`), unifying the
types of shared binders across alternatives; effect operations cannot be
combined in an or-pattern (`FLICK-E007`).

```flick
# type alias Point = { x : Float; y : Float }
# type Shape =
#   | Circle Point Float
#   | Rect Float Float
#   | Labeled { name : String }
#   | Empty
#
describe : Shape -> String
let describe shape =
  match shape with
  | Circle _ _ | Empty -> "round or nothing"
  | Rect width height when width == height -> "square"
  | Rect _ _ -> "rectangle"
  | Labeled { name = "origin" | "zero" } -> "special"
  | _ -> "other"
```

### Functions with pattern-matching clauses

A `fun` can start directly with its first `|`. Each clause has the same number of comma-separated argument patterns. For example, `| Some x, y ->` accepts two curried arguments, while `| (Some x, y) ->` accepts one tuple.

```flick
zip_results : Result e a -> Result e b -> Result e (a, b)
let zip_results = fun
  | Err e, _ -> Err e
  | _, Err e -> Err e
  | Ok a, Ok b -> Ok (a, b)
```

Applying `zip_results` to one argument returns a function. After the second argument is evaluated, the clauses are tried in order. With two errors the first row returns the left error. This has the meaning of `fun left right -> match (left, right) with …`. Evaluating an argument can itself perform effects. The effects of the selected body occur on the final application.

A guard can use all the names in its row and values captured from the surrounding scope. It must be a pure `Bool`. A false guard continues the search. Unguarded rows must cover every possible input combination (`FLICK-T009`). An unreachable row produces `FLICK-T010`.

```flick
# import Stream
#
# type alias Message = { sid : String; text : String }
# type Event = Incoming Message | Closed
#
for_sid : String -> Stream.Stream none none Event -> Stream.Stream none none Message
let for_sid sid incoming =
  incoming |> Stream.filter_map (fun
    | Incoming msg when msg.sid == sid -> Ok msg
    | Incoming _ | Closed -> Err ()
  )
```

Here `Stream.filter_map` keeps a matching message returned as `Ok msg`. Its counterpart on lists, `List.filter_map`, keeps `Some msg` and drops `None`. For one argument, `(match _ with …)` also gives a callback.

To convert an existing function whose entire body matches its arguments, use the editor action **Convert match to function clauses**. [Before and after](../editor/#convert-a-match-to-function-clauses)

The channel dispatch program applies a 24-argument function in stages and exercises all 100 clauses. [Dispatch over 24 curried arguments](https://github.com/bondiano/flick-lang/tree/main/examples/clause-dispatch)

## Constructs Flick does not have

A `do` block laid out without braces, `let*` binding operators and JSX `<…>`
each produce one `FLICK-S010` diagnostic naming the Flick replacement
(`do { … }`, direct calls with `let`, `task`/`await`, `ui { … }`), not a
generic parse error.

The REPL-only effectful binding form `let! <pattern> = <expr>` is accepted only
by REPL phrase parsing (where it evaluates `<expr>` once under the session's
handlers, awaits a `Task` result, and binds the pattern variables to pure
values). In a `.fl` source file it produces `FLICK-S019`, suggesting plain `let`
inside a function or `main`.

## Error recovery

Each lexical problem is one diagnostic and one token. After a syntax error the
parser skips the rest of the statement and resumes at the next statement or
declaration, so independent errors are all reported and one error does not
cascade into others in the same statement.

## Formatting

`flick fmt` writes the canonical layout of a file, as `gleam format` does:
the result depends on the code and the line width (100 columns) only, not on
how the source was laid out, apart from the few choices listed below. Literals,
multi-line strings and comments are copied verbatim. The formatter drops a
redundant outer `forall` from a nonrecursive `let` signature, including a method
of an `instance`, when its variables remain implicitly quantified; it keeps one
needed by recursion, type shadowing or a comment. Other rewrites are separators that change nothing: `;` between
statements becomes a line break, and so does `;` between the fields of a
broken record, a broken bracket gets a trailing `,`, a broken variant list starts with
`|`, a bare `{ x = x }` field (unqualified, not a reserved keyword, and with no
comment between `=` and the name) is shortened to `{ x }`, and empty rows of an arrow are dropped, which are the same type:
`->{none; E}` becomes `->{; E}`, `->{R; none}` becomes `->{R}`, and
`->{none; none}` / `->{}` becomes `->`. `Eff none none a` stays as written. A call
in parentheses and the same call on a line of its own under the call it is an
argument of are the same program, as rule 8 reads them. The formatter re-parses
each declaration and the whole file and refuses with `FLICK-P003` if the AST
or the comments would change.

Indentation is two spaces per level. A construct stays on one line when it
fits; otherwise it breaks, outermost construct first:

- a value after `=` (`let`, record fields, type aliases), after `->` (`fun`,
  match arms) or after `<-` goes to the next line, one level in. Records,
  lists, tuples, `fun` and blocks in braces (`task`, `ui`, `scope`,
  `provide`, `do`, `for`, `sql`, a plugin's) stay after the `=` and break
  inside instead: `let config = {` … `}`. Several statements always start on
  the next line, and so do `match`, `try` and an `if` that does not fit;
- statements go one per line; a block in braces with one expression may stay
  on one line, `task { load id }`;
- an application puts its arguments one per line, one level in. When its last
  argument is a function in parentheses, a list, a record, a tuple or a block
  in braces, and everything before that argument's first break fits, the call
  stays on its line and only the argument breaks:
  `Ref.modify counter (fun current ->`, the body, then `)` on its own line. A
  call in parentheses stays hugged by them;
- in a body whose lines under a call are its arguments (rule 8), as in
  `ui { … }`, a call keeps its arguments on its line. When it does not fit,
  the calls in parentheses that end its arguments go on lines of their own
  under it, one level in, without the parentheses: `div props (p a) (p b)`
  becomes `div props`, then `p a` and `p b`. A call in parentheses alone on
  such a line loses them where its first line fits. Only a call of a name
  moves, not `(-x)`, `if`, `match` or `fun`; calls with a comment among
  them and anything inside brackets stay as they are;
- an operator chain breaks before each operator of its weakest precedence,
  continuations one level in; a pipeline of `|>` or `<|` breaks one step per
  line, its operators under the first operand when the pipeline starts its
  line;
- `if c then a else b` stays on one line or puts every branch on lines of its
  own; `match`, `try` and postfix `catch` put each arm on its own line (and
  `catch` parenthesizes a mixed pipeline on its left so the grouping is
  explicit). Before a `,`, where the parser takes no block on lines of its own,
  the last branch or arm stays on its line;
- lists, tuples and `exposing (…)` put one item per line followed by `,`;
  records, record types, patterns and updates (`base with` on its own line)
  put one field per line with no `;`, as a block puts its statements, a row
  tail `| r` last; on one line their fields are separated by `; `;
- a signature puts its type on the next line, then `forall a.`, a context and
  each parameter of a function type on lines of their own; elsewhere a
  function type breaks after its arrows, one level in, `->{r; e}` staying
  whole;
- variants stay on one line when they fit, else one per line after `|`;
  `deriving` takes its own line, one level in, except after the `}` of a record
  that broke; members of classes, instances, services and `rec`, the metadata
  of a `foreign` binding and the columns of a `sql table` always go one per
  line; in `sql`, `on` stays after its `join` when it fits.

What the author decides, as in Gleam: a trailing `,` (`[a, b,]`), a line
break right after the `{` of a record, or a blank line between items, keeps a
bracket or a record broken one item per line; a list of constants written several per line with a trailing `,`
is filled, as many per line as fit; a pipeline written with a step on its own
line, its `|>` or `<|` at the start or at the end of a line, keeps one step
per line, each operator at the start of its line. Blank lines between declarations, statements,
members, arms, fields and items are kept, a run of them as one. A comment on
its own line stays on its own line before what follows it, a comment that
ends a line stays at the end of that line, and the construct around it
breaks. A declaration holding a line comment where the layout has no place for
one is left as written.

`flick fmt --check` exits with `1` and reports `FLICK-P002` for each file that
would change; `flick fmt --stdin --stdin-filepath <file>` reads the source
from stdin and writes the result to stdout for editors.
