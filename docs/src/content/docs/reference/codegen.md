---
title: "Code generation"
---

`flick build` compiles each module to an ES module (see [TypeScript generation and the FFI boundary](../../spec/06-typescript-and-ffi/), [Compiler architecture](../../contributing/implementation-decisions/#compiler-architecture)). This page
describes the debug profile, which is the reference lowering: every other
profile must behave the same way.

Debug output is laid out for reading: a bracket group that does not fit in
100 columns, or whose elements span lines, puts each element on a line of
its own, and a lone callback hugs its call. Both profiles leave out the
parentheses precedence does not need. Debug imports a module under its own
name, `Ui.div`, `Ui_Event.exhaust`, unless a constructor of the module or a
JS global has it, and an ignored parameter is `_`; release uses `$m_Ui` and
`$_`. Release output stays compact; read it through its source maps.

A factory that captures preceding local values may require extra physical
files such as `App/Factory$lexical$123.js`. These contain the original prefix
bindings; the normal module re-exports them. Results import the prefix directly
so an enclosing module may itself use a result without an initialization
cycle. Constructor tags, service keys and type identities still use the Flick
module path. Go orders individual initializers by their value dependencies.

## Output

| Path in the output directory | Contents |
| - | - |
| `A/B.js`, `A/B.js.map` | module `A.B` and its source map |
| `_flick/<Name>.js` | the built-in modules the program reaches (`Prelude`, `Platform`, …), each with only the bindings the program uses and the runtime modules those bindings need; with `--declarations`, all of them |
| `flick-main.js`, `flick-<name>.js` | the launcher for each app entry: imports its `main` from the defining module and starts it through the runtime, or calls a pure `main` directly; without schema AOT, a pure launcher needs no runtime import |
| `package.json` | `{ "type": "module", "sideEffects": ["./flick-main.js"] }`, listing every runner; `"sideEffects": false` without one |

Module `Main` stays `Main.js`/`Main.ts`; the hyphenated launcher `flick-main.js`/`flick-main.ts` avoids case-insensitive filename collisions, and the old launcher name is no longer emitted.

Without a project, `flick build <files> --out-dir <dir>` writes the same
layout; a root file whose module exports `main` gets the runner. Importing a
module never runs anything: modules only define values. A top-level value
that is a call, a derived instance or an immediately run arrow is marked
`/*#__PURE__*/`, so a bundler drops what the program does not use.

Code built by default or with `--runtime rt` imports individual runtime
subpaths (`@flick-lang/runtime/rt/<file>`, `@flick-lang/runtime/core/<file>`)
only for the helpers and bindings it reaches, not the `@flick-lang/runtime/rt`
barrel: a program that uses no adapter-only binding imports no adapter module,
and an emitted built-in module carries only the bindings the program uses.
An explicit `[target.js] runtime = "effect"` (or `--runtime effect`) build imports `@flick-lang/effect-ts`; the adapter provides `Effect`.
A module that has no runtime stage imports no `Effect` at all.

## Values

| Source value | JS |
| - | - |
| `Unit`, `()` | `undefined` |
| `Int`, `Int8`, `Int16`, `Int32`, `UInt8`/`Byte`, `UInt16`, `UInt32`, `Float`, `Float32` | JS `number`; a number literal is printed from its value (`0xff` and `1_000` become `255` and `1000`, a negative one is parenthesized); sub-32-bit and `UInt32` operations mask or sign-extend explicitly (`<< 24 >> 24`, `<< 16 >> 16`, `& 0xff`, `& 0xffff`, `>>> 0`, `Math.imul(...) >>> 0`) and `Float32` rounds via `Math.fround(...)` |
| `Int64`, `UInt64`, `BigInt` | JS `bigint`; `Int64` and `UInt64` wrap via `BigInt.asIntN(64, …)` / `BigInt.asUintN(64, …)` and format without an `n` suffix via `showInt64` / `showUInt64`; `BigInt` keeps arbitrary precision and appends `n` in `show` |
| `String`, `Bool` | the JS primitive |

Fixed-width integer arithmetic keeps every value within its width: `Int` (`Int32`) uses `(a + b \| 0)` and `Math.imul(a, b)`, `Int8`/`Int16`/`UInt8`/`UInt16`/`UInt32` mask or sign-extend in JS `number`, `Int64`/`UInt64` wrap with `BigInt.asIntN(64, …)` / `BigInt.asUintN(64, …)`, and `/`, `%` and `**` call runtime helpers that truncate and divide by zero to `0` (with signed `min / -1 = min` and `min % -1 = 0`). `/` and `%` on `BigInt` are runtime calls too, for the zero divisor.
| tuple, `List` | dense array |
| record | plain object with exactly its fields in canonical sorted UTF-16 label order (field expressions evaluate in source order; array-index keys, if any, come first numerically per ECMAScript) |
| ADT value | `{ _tag, _0, _1, … }`, fields in declaration order |
| `unboxed type T = C f` | the field itself |
| `untagged type T = A f \| B g …` | the field of its constructor, told apart by its JS type |
| `untagged type T = A = "a" \| B = "b"` | the literal of its constructor, a string or a number |
| `type error E = E …` | the same shape: errors are values of their one constructor |
| `Option`, `Result` | native Effect `Option` (`Some`/`None`, `value`) and `Result` (`Success`/`Failure`, `success`/`failure`) |
| `Ref` | a runtime cell, equal only to itself |

A constructor id names the package, module, type and constructor:
`@acme/shapes/App.Shapes.Shape.Circle`; without a package (a file outside a
project, the built-in modules) it is `App.Shapes.Shape.Circle`. The `_tag`
is the constructor's name and the 48 high bits of the FNV-1a 64 hash of its
id, `Circle#7c57f5571734`: the identity stays in the tag at about half its
length. The `.iface` records both. A user type with a `Some` constructor is
never mistaken for `Option`.

`unboxed type` and `untagged type` name the representation of a variant
type for code across the FFI, in every profile. An unboxed type has one
constructor with one field and is that field; an untagged type is the one
field of each constructor, which must differ in JS type — `Float`,
`String`, `Bool`, `BigInt`, or one list or tuple (`FLICK-T020` otherwise).
A pattern tests `typeof` or `Array.isArray` instead of `_tag`; derived
`Eq`, `Ord`, `Hash` and `Show` follow the representation; `deriving Schema`
of an unboxed type has the field's wire form, an untagged one has no
derived witness. The TypeScript projection is the field type, or the union
of the field types.

```flick
unboxed type UserId = UserId String
  deriving Eq, Show, Schema

untagged type Key = ByNumber Float | ByName String | ByPath (List String)
```

`opaque unboxed type Token = Token String` hides the constructor from
importers as `opaque type` does, and keeps the string itself at run time.

An enum is an `untagged type` whose constructors are literals: each value
is its literal at run time, all strings or all `Int`s, distinct
(`FLICK-T020`; an `Int` out of range is `FLICK-T003`). A constructor has no
fields, the type no parameters, and `Get "GET"` without its `=` gets the
hint to write it. A `match` compares the value, as `==` does; derived `Ord`
follows the order of declaration and `Show` gives the constructor's name.
The compiler gives each enum its instance of `Enum.Enum t b`, a program
declares none (`FLICK-C012`), and its methods are the companions
`T.value`, `T.parse` (an `Err` for an unknown literal; of a constant it is
checked at compile time, `FLICK-D006`) and `T.all`, in the order of
declaration. `opaque untagged type` keeps the constructors to the module
and the companions open.

```flick
untagged type Method = Get = "GET" | Post = "POST" | Delete = "DELETE"
  deriving Eq, Ord, Show

untagged type Priority = Low = 1 | High = 2

literals : Enum.Enum t String => List t -> List String
// `literals Method.all` is `["GET", "POST", "DELETE"]`
let literals = List.map Enum.value _
```

`==` is canonical structural equality: SameValueZero on numbers, so
`NaN == NaN` and `0 == -0`; `Float.strict_equal` is `===` and
`Float.same_value` is `Object.is`. `<`, `<=`, `>`, `>=` are the JS
operators; `Ord Float` (`compare`) is the total order with NaN last.
Where the operands are `String`, `Bool` or `BigInt`, `==` is `===`; on a
type whose constructors have no fields it is `a._tag === b._tag`. In release,
`==` and `!=` on closed types — `Float`, `Float32`, closed records, tuples,
`Option`, `Result`, closed tagged ADTs and lists of closed types — compare
their parts inline or through a module-local helper (`$eq_<T>`), keeping
`$rt.equals` for type variables, open records, functions, `Ref`, foreign and
opaque types, GADT constructors with held dictionaries, `untagged` types and
values with an equality hook.

## Functions and stages

Each arrow of a curried function is one JS arrow, `(a) => (b) => …`. A pure
stage is plain JS. A runtime stage returns an `Effect.gen` whose runtime
calls are `yield*`; pure calls in it stay plain calls:

```flick
# type UserId = UserId String
# type alias User = { name : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} User
# service Log =
#   info : String ->{} Unit
# normalize_name : String -> String
# let normalize_name = String.trim
#
load_name : UserId ->{Users, Log; NotFound} String
let load_name id =
  let user = Users.get id
  let name = normalize_name user.name
  Log.info name
  name
```

```js
export const load_name = (id) => Effect.gen(function* () {
  const user = yield* $rt.operation($s_Users, "get", 1)(id);
  const name = normalize_name(user.name);
  yield* $rt.operation($s_Log, "info", 1)(name);
  return name;
});
```

Evaluation is left to right, stage by stage: a runtime first stage finishes
before the next argument is evaluated. When an operand needs statements
(`match`, a block, a branch with statements), the operands before it become
constants first.

| Construct | JS |
| - | - |
| `task { body }` | `Effect.gen(function* () { … })`, built without running; each `yield*` runs the body again |
| `await e` | a runtime call to the selected `Awaitable.await` implementation |
| a pure function where a runtime one is expected | wrapped: each lifted stage runs in `Effect.sync` |
| `try body with arms` | `$rt.tryWith(body, handler)`: the arms see the first typed failure of the cause |
| `provide layer { body }` | `$rt.provide(layer, body)`: the layer is built before the body |
| `scope [s] { body }` | `$rt.scope((s) => body)`: a lexical owner with a two-phase close, see [runtime.md](../runtime/) |
| a call acquiring into an outer `scope` | `$rt.within(owner, call)`, the owner of that scope's region |
| a supported pure tail call | a loop over parameters, including mutually recursive top-level functions; see below |
| an eligible tail-recursive list walk | an array and an offset, not a copy of the remaining list on every step |
| runtime recursion | through `yield*`, without growing the JS stack |

A runtime stage written inside a function — a curried runtime stage, a
`task`, a `scope` body, or a callback that yields — is a module-level
`function*` that takes what it captured as its first parameters, called from
the use site; a new generator function is not created per call or per
element. A stage that assigns a captured `let mut` stays nested in its
function, since its state must stay private to that call.

## Recursion: stack safety is not the whole cost

A call is in tail position when its result is returned without further
work. `sum (acc + x) rest` below is a tail call; `x + sum 0 rest` is not,
because the addition still has to run after the call returns.

```flick
sum : Float -> List Float -> Float
let sum = fun
  | acc, [] -> acc
  | acc, [x, ...rest] -> sum (acc + x) rest
```

Both debug and release lower the recursive call to a loop. The next
arguments are evaluated from the current iteration's bindings, then
assigned directly; an unchanged argument needs no assignment. This keeps
argument swaps correct without an extra set of per-iteration temporaries.
The right operand of `&&` or `||` is also a tail position when the whole
expression is returned: short-circuiting stays intact.

Because a Flick list is a JS array, stack safety alone would not make
`sum` efficient. Copying `rest` with `slice` on every step copies a
quadratic number of elements. For this traversal the compiler keeps the
original array and advances an offset: matching reads the remaining length
and indexes relative to that offset. The walk is linear, without allocating
a new tail array on each iteration.

This transformation is deliberately narrow: the list parameter must only
be matched in tail position, and `rest` must only be passed to the same
list position of the next loop jump. Passing a different list resets the
offset to zero. A tail returned to a caller or otherwise escaping the loop
still needs its own array; the representation of `List` has not changed.

### Mutual recursion and dictionaries

Pure top-level functions whose tail calls form a cycle share a loop with a
member selector. Each public function enters that loop at its own member:

```flick
is_even : Float -> Bool
let is_even n = if n == 0 then true else is_odd (n - 1)

is_odd : Float -> Bool
let is_odd n = if n == 0 then false else is_even (n - 1)
```

These parity functions expect a non-negative integer; the loop transform
does not add input validation or make other inputs terminate.

The back-and-forth calls become member changes in a `for (;;) switch`
loop, not a JS frame per step. A constrained function can also loop on a
self call that passes exactly its own class dictionaries. A recursive call
with different dictionaries remains a call; this is not a general promise
to eliminate every recursive call.

A function over local state, whose last stage is `->{mut s}`, returns its
value at once too, so its tail call to itself is a loop on both targets:

```flick
squares : Local.Array.Array s Int -> Int ->{mut s} Int
let squares xs i =
  if Local.Array.try_set xs i (i * i) then squares xs (i + 1) else i
```

A typed error in that stage makes it runtime recursion again.

A pure loop is synchronous, and so is one over local state: stack safety does
not make a long computation cooperative or cancellable. Runtime recursion
instead runs through Effect steps, preserving scheduling and interruption.


## Services

`service S` in module `M` is a runtime service key `M.S`. `S.op` names one
operation value per module and arity, created once, and looks its
implementation up when its last argument is given, then calls the method of
the implementation record at the first runtime stage; a method of an
`S.Impl` value is called directly. `Layer.succeed S impl` builds the layer.

## Dictionaries

A definition with class constraints takes their dictionaries first:
`render : Show a => a -> String` is `(dShow) => (value) => …`; a use passes
them, `render(<Show Int>)(1)`. A dictionary is an object of the class's
methods with a getter per superclass (`$Eq` of an `Ord` dictionary). An
instance with a context is a function of the context's dictionaries. A
derived `Eq`, `Ord`, `Hash` or `Show` has its methods written out for its
type, a `match` on the constructors that asks the instance of each field,
and is compiled as any instance is; the compiler-owned instances of records
and tuples are built by the runtime from the dictionaries of their fields.
A higher-rank argument
with a constraint is a function of its dictionaries. The dictionary of
`instance Show Float` is `$i_Show_Float`; a head that is not names
separated by spaces, `Show (List a)`, adds a hash: `$i_Show_List_a_19082212`.

A dictionary a use fully knows — the instance is the one resolved, and its
context's dictionaries are constants — is passed as that constant, not rebuilt
at each use; a constrained function applied at a known instance gets a worker
that takes its dictionaries first. Instances of the primitive classes
(`Int`, `Float`, `Bool`, `String`, `BigInt`) are constants too, so a
primitive instance is never built at run time.

## Foreign functions

`foreign mode name from "module" "export"` imports the export; the curried
Flick function calls it with all arguments of its stages up to the first
runtime one (or `arity n`), dictionaries first. `pure` is a direct call,
`sync` runs in `Effect.sync`, `async` awaits the returned `Promise` — the
innermost owner waits for it to settle even after an interruption (see
[runtime.md](../runtime/)) — and `effect` returns an `Effect`. A relative module is
resolved against the source file. `global` names a global, as in
`foreign now from global "Date.now"`.

A std primitive whose stages all pass values declares `arity n` for those
`n` stages and is called directly at its export, dictionaries first; no
curried wrapper is built. `arity 1` remains for the data-last functions of
Effect, where one argument returns the function of the subject.

### Value ABI (`flick/js`)

Direct `foreign` bindings and `@native` overrides are checked against the
versioned value-ABI table published by `flick/js` (`FLICK-F013` for unsupported
types or directions, `FLICK-F014` for ABI version mismatches). Rendered from
the `flick/js` backend descriptor:

<!-- value-abi:flick/js:en:start -->
**ABI:** `flick.javascript-ffi@0.1.0` · **Opaque fallback:** `unknown` · **Host `catch` type:** `unknown` (lang item `js_value`)

| Key | Flick | Host | Conversion | Direction | Notes |
| - | - | - | - | - | - |
| `unit` | `Unit` | `undefined` | `none` | `both` | JS `undefined`; a successful foreign result of type `Unit` is `()` whatever JS returns |
| `bool` | `Bool` | `boolean` | `none` | `both` | JS `boolean` primitive |
| `int` | `Int` | `number` | `none` | `both` | JS `number` kept in 32-bit signed integer range (`Int32`) |
| `float` | `Float` | `number` | `none` | `both` | JS IEEE 754 binary64 `number` |
| `bigint` | `BigInt` | `bigint` | `none` | `both` | JS arbitrary-precision `bigint` |
| `int8` | `Int8` | `number` | `none` | `both` | JS `number` masked/sign-extended to signed 8-bit integer |
| `int16` | `Int16` | `number` | `none` | `both` | JS `number` masked/sign-extended to signed 16-bit integer |
| `int64` | `Int64` | `bigint` | `none` | `both` | JS `bigint` wrapped to signed 64-bit integer |
| `uint8` | `UInt8 (Byte)` | `number` | `none` | `both` | JS `number` masked to unsigned 8-bit integer |
| `uint16` | `UInt16` | `number` | `none` | `both` | JS `number` masked to unsigned 16-bit integer |
| `uint32` | `UInt32` | `number` | `none` | `both` | JS `number` masked to unsigned 32-bit integer |
| `uint64` | `UInt64` | `bigint` | `none` | `both` | JS `bigint` wrapped to unsigned 64-bit integer |
| `float32` | `Float32` | `number` | `none` | `both` | JS `number` rounded to IEEE 754 binary32 |
| `string` | `String` | `string` | `none` | `both` | JS UTF-16 `string` primitive |
| `never` | `Never` | `never` | `none` | `both` | Uninhabited bottom type |
| `js_value` | `JsValue` | `unknown` | `none` | `both` | Opaque `JsValue` passed as-is until a checked snapshot |
| `unknown` | `Unknown` | `unknown` | `copy` | `both` | Inert immutable Flick value; deep-copied across the boundary |
| `tuple` | `(a, b, …)` | `readonly [A, B, …]` | `copy` | `both` | Dense JS array of fixed length; deep-copied across the boundary |
| `list` | `List a` | `ReadonlyArray<A>` | `copy` | `both` | Dense JS array with an immutable source API; deep-copied across the boundary |
| `option` | `Option a` | `Option.Option<A>` | `copy` | `both` | Native Effect `Option`; `nullable` reads `null`/`undefined` as `None` and `optional i` passes `None` as `undefined` |
| `result` | `Result e a` | `Result.Result<A, E>` | `copy` | `both` | Native Effect `Result` representation of the pinned Effect version |
| `eff` | `Eff r e a` | `Effect.Effect<A, E, R>` | `none` | `both` | Native Effect `Effect` representation of the pinned Effect version |
| `layer` | `Layer ri e ro` | `Layer.Layer<RO, E, RI>` | `none` | `both` | Native Effect `Layer` representation of the pinned Effect version |
| `exit` | `Exit e a` | `Exit.Exit<A, E>` | `none` | `both` | Native Effect `Exit` representation of the pinned Effect version |
| `failure` | `Failure e` | `Cause.Cause<E>` | `none` | `both` | Native Effect `Cause` representation of the pinned Effect version |
| `bytes` | `Bytes` | `Uint8Array` | `copy` | `both` | A copy of the visible bytes in both directions, also inside other data and in callbacks; from the host a `DataView` too. A view whose buffer is detached or cut off is an error `catch` gets |
| `range` | `Range u UInt8` | `Uint8Array` | `view` | `in` | The bytes in place, to read until the call returns, when they are a whole buffer; a range of a larger one fails before the call |
| `writer` | `Writer u UInt8` | `Uint8Array` | `view` | `in` | The bytes in place, to read and write until the call returns, when they are a whole buffer that no other range of the call has; else it fails before the call |
| `func_ref` | `FuncRef (a -> b)` | `(a, …) => b` | `none` | `both` | The function itself, without captures; adapted to JS arity as a callback is |
| `function` | `a -> b, a ->{r; e} b` | `(a, …) => b` | `none` | `both` | Callbacks adapted to JS arity across four families: pure, Effect, Promise, scoped event |

Records and user-defined ADTs have no stable layout and are not in this table. On this backend they may still cross bindings as deep-copied plain JS objects / tagged objects (`_tag` = `Name#hash`, fields `_0`, `_1`, …); `unboxed type` and `untagged type` declare explicit representations.
<!-- value-abi:flick/js:en:end -->

## Source maps

Each module has a version 3 source map. Definitions, statements, calls,
operators and returns map to the start of their Flick node, so a stack trace
under `node --enable-source-maps` points at `.fl` lines. A map names its
sources relative to itself, `../../src/App/Main.fl`, so no path of the
build machine ships with it.

## TypeScript

`flick build --typescript` (or `[target.js] typescript = true` in `flick.toml`) writes the same
modules as `.ts` files, importing each other with the `.ts` extension. Each
module declares the TypeScript form of the types it exports and annotates its
exported values with their projected types (see [Public TypeScript interfaces](../../spec/06-typescript-and-ffi/#public-typescript-interfaces)):

| Flick | TypeScript |
| - | - |
| `Int`, `Int8`, `Int16`, `Int32`, `UInt8`/`Byte`, `UInt16`, `UInt32`, `Float`, `Float32` | `number` |
| `Int64`, `UInt64`, `BigInt` | `bigint` |
| `String`, `Bool`, `Unit`, `Never`, `Unknown` | `string`, `boolean`, `undefined`, `never`, `unknown` |
| `List a`, `(a, b)`, `{ x : a }` | `ReadonlyArray<A>`, `readonly [A, B]`, `{ readonly x: A }` |
| `Option a`, `Result e a` | Effect `Option.Option<A>`, `Result.Result<A, E>` |
| `a -> b` | `(arg: A) => B`, one arrow per stage |
| `a ->{r; e} b`, `Eff r e a` | `(arg: A) => Effect.Effect<B, E, R>`, `Effect.Effect<A, E, R>`; an empty row is `never` |
| an exported function whose last stage is Sync, `a ->{App.Read} b` | `(arg: A) => Effect.Effect<B, never, App.Read>`: a Flick caller still gets the value at once; a TypeScript one gets an Effect that reads the fiber's services, so a direct call no longer fails |
| `Stream r e a` | Effect `Stream.Stream<A, E, R>`, the value itself |
| a variant type, an error | a union of `{ readonly _tag: "<constructor id>"; readonly _0: … }` |
| an enum; an opaque one | the union of its literals, `"GET" \| "POST"`; `string` or `number` branded with its qualified name |
| an opaque, abstract or built-in nominal type, a service | an interface branded with its qualified name |
| `service S` | an interface branded with its name, and in `.d.ts` `$s_S: Context.Service<S, { op: … }>`, the key TypeScript provides an implementation by (`Effect.provideService(program, $s_S, impl)`) |
| a class over types | the interface of its dictionary; a constrained value takes it first |
| `forall a.` | a generic `<A>`; a polymorphic constant uses `never` |
| `forall a b. a -> b -> …` | each type parameter on the first stage that takes it: `<A>(arg: A) => <B>(arg: B) => …`, so a later argument infers its own |

### The form of a type

`@ts` (a foreign type-form attribute declared by `flick/js` in
`descriptor.type-form-attributes`; other backends declare their own, such as
`@go` on `flick/go`) before the declaration of a type or a service says what
the type is in TypeScript. Such a type is not declared: every module that names
it writes the form, and imports only what the forms it wrote name.

```flick
@ts "$Dayjs"
@ts import "dayjs" "Dayjs"
type Moment

@ts "Promise<readonly [{0}, $Handle]>"
@ts import "./fs.d.mts" "Handle"
type Later a

@ts none
type Cursor
```

| Mark | Meaning |
| - | - |
| `@ts "form"` | the form: `{i}` is the type's argument `i` (from 0), `{i:row}` that argument as a row of services or errors |
| `@ts import "module" "Export"` | a `$Export` of the form is that export of the module, named as `foreign … from` names one: a package as written, a file by its path from the source of the module that declares the type |
| `@ts none` | the type has no form: an export whose type names it is `FLICK-F004` under `--declarations` |

A form is the text of a type and nothing else: names, `.`, `|`, `&`, `?`,
`:`, `=>` and the brackets `<…>`, `(…)`, `[…]`, with a `,` inside brackets
only. A string literal and an object type are not forms; name such a type
in a declaration file and import it. A form that does not read, a place past
the parameters of the type, a `$Export` without its import, and two forms
for one type are `FLICK-S014`. The compiler does not check that the form is
true of the values: that is the word of the package, as the signature of a
`foreign` is.

The `.d.ts`, `.d.mts` and `.d.cts` files of a library ship beside its
modules, as its `.mjs` and `.cjs` do. A form is the same whichever runtime a
build is for. The built-in types have no `@ts`: the backend gives each its
form by lang item, `ReadonlyArray<A>` for `List a` and the runtime's own type
for `Option a`, as another backend gives them its representation.

`--declarations` (or `[target.js] declarations = true`) writes `A/B.d.ts` beside each module: the
same declarations, `export declare const` for every exported value and
constructor, and the dictionary of each instance without a context. An export
whose type has no TypeScript form is `FLICK-F004`; the declarations never
contain `any`.

In `.d.ts`, the `///` comment of an exported type, constructor or value is its
JSDoc, its Markdown as written, also for a library taken from the package
cache. A `type alias` of a record is an `export interface`, which TypeScript
names on hover; unlike an object type it has no implicit index signature, so
it is not assignable to `Record<string, unknown>`. Other aliases stay
`export type`.

`--promise-facade` (or `[target.js] promise-facade = true`) writes `A/B.promise.js` and
its `.d.ts` for each exported runtime function that needs no service and
whose earlier stages only make closures: `f(a, b, options?)` runs `f a b`
under an owner of its own and returns `Promise<Result<A, E>>`. An expected
failure resolves to `Result.fail`; a defect or an interruption rejects with a
`RuntimeFailure` whose message is the inert report of the cause;
`options.signal` interrupts the run, and the promise settles after cleanup.
An already-aborted signal rejects before the function or its effects run;
completed calls release their abort listeners. Importing either file runs nothing.

A type TypeScript cannot state faithfully — a higher-kinded variable, a
region or a value holding one, an open record — has no projection: the export
stays `any` in `--typescript`, and `--declarations` reports it. Code inside a module
is annotated `any`: the source types live in the Flick checker and its
`.iface`. The output runs as it is on Node (type stripping) and passes
`tsc --noEmit` with `strict`, `allowImportingTsExtensions` and
`module: nodenext`. `@flick-lang/effect-ts` ships `index.d.ts` for it.

## Host exports and libraries

`@export "name"` on a top-level `let` function publishes that function to host
callers under `"name"`, independently of its Flick name or module `exposing`
list:

```flick
@export "addNumbers"
add : Int -> Int -> Int
let add = (+)
```

The attribute itself is target-neutral. The active target backend validates each
exported host name (a non-reserved JavaScript identifier on `flick/js`, a
non-reserved C/Go identifier on `flick/go`), enforces package-wide uniqueness,
and rejects unexportable functions (generic functions or functions taking class
dictionaries) at the `@export` span (`FLICK-P012`) in both `flick check` and
`flick build`. Placing `@export` on a non-function `let`, destructuring,
`foreign` declaration, or non-top-level binding is `FLICK-S014`.

Setting `[target.<name>] kind = "library"` in `flick.toml` builds host-consumable
library artifacts without requiring app entry points:

```toml
[project]
kind = "lib"

[target.js]
kind = "library"
format = "esm"          # "esm" (default), "cjs", or "iife"
# global-name = "MyLib" # optional, for format = "iife" (default: "FlickLib")
```

On `flick/js`, `format = "esm"` writes `index.js`, `format = "cjs"` writes
`index.cjs` (with CommonJS modules), and `format = "iife"` writes a bundled
`index.iife.js` attaching the exported object to `globalThis.<global-name>`.
Each format also writes a matching `package.json` and projects `index.d.ts`
(including `declare global` for `iife`). Headers follow the same strict
projection rule as `--declarations`: any `@export` whose type cannot be stated
faithfully is reported as `FLICK-F004` at the `@export` span rather than
weakened to `any`. The export list and header projection request travel over the
WIT contract (`BuildRequest.exports` and `BuildRequest.headers`).

## Release profile

`--profile release` (or `build.profile = "release"`; `flick test` takes the
same flag) runs the optimizer on the typed IR before code generation. It
uses the same runtime and keeps everything a program can observe: the
output, the order of runtime calls, failures, `Exit` and exit codes, and
the module's `.iface`, which comes from the reference lowering. The e2e
corpus runs in both profiles against the same expectations.

The passes run on every module the program reaches, the built-in modules
included, not only on the program's own modules: a built-in combinator a
program calls is optimized where it is written, before its body is emitted
into `_flick/`.

| Pass | What it does |
| - | - |
| constant folding | literal expressions with JS semantics bit for bit (`60 * 60 * 24` → `86400`); `show` of a literal `Bool`, `String`, `BigInt` or `Float`, spelled as JS `String` spells it (`"n" ++ show (10.0 + 10.01)` → `"n20.009999999999998"`); a non-finite result is the JS global `Infinity`, `-Infinity` or `NaN`, and `Float.infinity` and `Float.nan` fold as constants; a branch of a constant condition; a result JS might compute differently (`2 ** 0.5`) or would throw (`2n ** -1n`) stays a computation; `Int` arithmetic folds with its wrap-around |
| evaluation | a pure call or top-level definition whose arguments are known (literals, data, functions written there) runs at compile time within fixed budgets of steps, depth and size, and its result, when it is data within a size budget, replaces it: `show (age "36")` of an `age` that matches on `Int.parse` is `"Ok 36"`. It runs the code of the module, of the other modules of the build and of the built-in ones, also code that names what its module keeps (`show` of `Result` calls the private `Instances.show_arg`): only the data it gives reaches the module. Pure top-level definitions and calls across modules that evaluate to a constructor, record or tuple holding residual closures and their distinct captured environments (such as composed `Optic` values or known-context dictionaries) materialize into residual IR data with closures so field reads and pattern matches extract and beta-reduce the underlying lambda directly (a top-level function of more than 24 nodes that the module may name is written as its name, not as its code), while dynamic reads keep the single module-ordered top-level initialization. `show` of a known tuple or record is its text as both runtimes write it, fields in UTF-16 order of their labels: `show (Some 2, { b = 1; a = "x" })` is `"(Some 2, { a = \"x\", b = 1 })"`. A call it cannot finish — through a service, `Ref`, effect, unknown `foreign`, unbounded recursion or failure — stays as it is. So does one whose result would hold the code of an `@inline never` function |
| devirtualization | a default an instance takes becomes its own method when, with the instance and the dictionaries of its default signature known, its code is a function or data, so `deriving Default` through `Generic` compiles to the instance written by hand; a method of a known instance is its code where that is small data, or a function taking apart a known constructor; a `match` of data whose shape is known tries its arms in order: an arm whose pattern cannot match, or whose guard simplifies to `false`, is dropped, a guard that simplifies to `true` is dropped, and the first arm sure to match is the arm it takes; when what is left tests one unknown local, the `match` tests only it, so `match (Some 11, Ok flag)` with the arms `(Some n, Ok true) when n > 10` and `(Some n, Ok _)` is one test of `flag`. A guard that does not simplify to a literal stays where it is, and a part of the data that is not data itself is named first, so it is evaluated once, where it was |
| specialization | a function with numeric, `Eq`, `Ord` or `Hash` class constraints, of the module or of another module of the build (a built-in one such as `List.sum` or `List.sort` included), gets a private copy for the primitive instances it is called with, whose methods become the operations of the type (`==`, total `compare`, runtime hash, and direct numeric comparators for `List.sort` / `List.sort_by` on primitive types); a function of another module is copied only when its body names what its module exports. On the Go target, reachable polymorphic functions and statically resolved class-instance methods across the program and built-in modules also get deterministic specialized Go copies per concrete type instantiation and static dictionary witness within per-program instance-count and output-byte budgets (`FLICK-P012`); see [Go target](#go-target) |
| inlining | a single per-round call-site decision owns all release inlining: cheap fast paths expand a known full application of a small pure function of the module or of a built-in one (core, std) whose body names only what that module exports (`Int.min 3 5` is `3`), a projection (below), or a private function used once (whose definition is dropped when unreferenced) without speculative trial work; arguments are bound in source order first, preserving captured `let mut` values; beta reduction of `(fun x -> …) a` and of a runtime call of a function whose one stage runs its body stays an independent simplification; `x \|> f` is the call `f x` when evaluating `x` or `f` shows nothing, so `f` inlines and gets its worker; a composition `f >> g` applied is `g (f x)`; on targets with an erased-boundary cost hook (such as Go), a non-recursive pure function of the module or of a built-in module is also speculatively tried and inlined when concrete typed arguments or results cross fewer erased `flickrt.Value` boundaries after inlining (`Option.with_default 0 (find k tree)` tests `flickrt.Opt[int32]` directly without boxing or calling `F_Option__with_default`); speculative decision work (trial count, processed trial nodes, and bounded failed retries per call site) is budgeted separately from emitted code-size growth (per-call and per-module IR node limits); when a call yields no savings, exceeds a work or size budget, touches recursion, storage/owner barriers or a host-sensitive `foreign`, or passes an unknown callback that buys nothing, it stays a call and retains the runtime callee for remaining callers |
| projections | a projection is a pure function of one parameter that reads a path of its fields, at most 8 deep: `.address.city` and `fun u -> u.address.city` alike. Applied, it is its reads (`fetch () \|> .address.city` calls `fetch` once, then reads two fields), whether written there, bound to a local, a top-level value of the module or exported by another module of the build, by the projection summary that module exports for it (a versioned path of labels with its types; without one the use stays a call). `List.map` of one, the built-in `List.map` and no other function of that name, is a loop that pushes the reads of each element: no function is called per element. Each field is read once per element, as the callback would; a longer path, or any function that computes, keeps the budgets of inlining |
| known shapes | within the same call-site decision, a choosing function (built-in or private module helper) bigger than its call is inlined only where shape signals spare a closure, branch or object: given a function or callback record written there that it calls once (substituted directly at its call site), given a constructor or choice between constructors that it takes apart, given a small built-in forwarding wrapper over known data or a lambda, or when its result is taken apart at once; a stopped concrete evaluation trial still allows these dynamic inlining and fusion rules. `a \|> f x` is inlined as `f x a` is, with `a` evaluated first. A `match` of a local bound to a constructor reads the constructor, and a `match` of a choice (an `if`, a `match`, a block) every branch of which ends in a constructor moves into the branches, an arm more than one branch takes being copied only when small; the parts of a constructor are named first, so they are evaluated where they were. `value \|> Option.filter p \|> Option.map f \|> Option.with_default 0` with `p` and `f` written there is two tests: no function, no `Some`. An arm that only names what is taken apart, itself a name or a literal (`\| n when n % 3 == 0 -> …` of `match n`), reads it by the name it has. `List.length` and `List.at` of a list literal, the built-in ones and no other functions of those names, are what they give: `List.length [x, y]` is `2`, `List.at 1 [10, x, 20]` and `List.head [x, 10]` are `Some x`, and an index that is negative or past the end gives `None`; `List.map Some [x, y]`, of a constructor with one argument, is `[Some x, Some y]`; an element that is not data is named first, so it is evaluated once, where it was, whether it is selected or not. A field read of a record literal is that field, `{ a = x; b = s }.b` is `s`, and one of a block is read at its end, so `(summarize p).types` of a `summarize` that is inlined builds no record; each field that is not data is named first, so it too is evaluated once, where it was, selected or not. A tuple has no field read: a pattern takes it apart, as for a constructor. A saturated constructor with constant arguments, inside a repeatable body (a lambda, a loop, a `task`, a handler or a constrained definition), is hoisted to a private module-level constant `$c_<n>`, so a loop does not build it per iteration |
| known cases | a function of at most 320 nodes that takes a parameter apart is tried at a call that names the case of that parameter, `decide phase (Asked Send)`, and its code takes the place of the call when that adds no more than 32 nodes: what is left are the tests of what is not known. A small function that only hands the parameter on is seen through. This holds for the functions of the module and for those of other modules, with or without a hint. A function that calls itself, also through others, stays a call, and such calls take at most half of what a module may grow by, so that hints keep the rest. Without a hint, a summary of the other module says which parameters a function takes apart, and its code is read only for a call that names a case: the calling module is built again after a change of that code, and the other callers are not. A `match` of a tuple written there takes its parts one by one. A function that calls itself stays a call, and so do one marked `@inline never` and one whose code names what its module keeps |
| guarded reads | `if i >= 0 && i < List.length xs then … List.get i xs … else e`, of two locals, is `match List.at i xs with \| Some x -> … x … \| _ -> e`: the bounds are checked once, and the element is read once however often the branch names it. The length may have a name, `let n = List.length xs`. A guard with one more condition, a computed index or another bound keeps the check of the read. No read without a check exists |
| propagation | a local bound to a literal or a name is replaced by it, and so is a top-level value of the module bound to a literal; a pure value that cannot throw moves to its one use when that use surely runs; a function applied to names but not yet to all its arguments, which only builds a closure, moves into the function that completes the call, so `List.map f >> List.filter p` calls both with all their arguments |
| fusion | `Seq.map`, `Seq.filter`, `Seq.flat_map` and `Seq.take` of a lazy `for`, and `List.map`, `List.filter` of a strict one, run in its loop; `Seq.to_list` of a lazy `for` is the strict one, a loop pushing into an array; a `for` over a `for` nests the inner clauses. Their functions are pure, so running them between the clauses is not observable; a known lambda is applied in place, another function is bound once before the loop. A `for` whose body makes Sync calls stays as it is. A pipeline of a `for`, a filter and a map to a list is one loop: 17× faster than the generators of debug (`tools/fusion-bench`). A strict `for` over lists known at compile time runs then, within fixed budgets of steps and size, and the list it builds replaces it; `show` of a known list is its text, so `show [for n <- [5, 3, 8, 1]; if n > 2 yield n * 10]` is `"[50, 30, 80]"`. An element that the pattern of a clause does not match is skipped; a `for` past the budgets stays a loop. Outside `for`, single-use chains and single-use `let` bindings of built-in `List.{range, zip, zip_with, map, filter, filter_map, take, fold_left, length, sum, all, any, count_by}` fuse into a single loop when adjacent steps preserve exception and divergence order (at least one step's callbacks cannot throw or diverge, and short-circuiting steps `take`, `all` and `any` require a non-throwing prefix); `List.zip` and `List.zip_with` walk both lists up to `min(len(xs), len(ys))` with direct element reads and pair destructuring (no intermediate list or pair tuple). A list binding that exactly two of `fold_left`, `length`, `sum` and `count_by` read, and nothing else, is not built either: one loop hands each element to both accumulators, if neither needs the result of the other, nothing observable runs between them, and at most one of the list and the two folds can throw or diverge. Any other list binding read more than once is built |
| scalar replacement | a local record whose every use reads a field, or a local tuple only destructured, becomes one local per part: no object; a local variant only matched becomes a tag local and locals for the fields its arms read, and the constructor it holds is not built; on JS, a non-escaping local `List (Option Prim)` (`Int`, `Float`, `Bool`, `String`, `BigInt`) stores `Prim \| null` instead of `Some`/`None` wrappers and tests `!== null` |
| dead code | unused pure bindings (an unused `task { … }` included) and private top-level values nothing reaches; a runtime call always stays, its result used or not, but the making of a lazy cell nothing reads (below) |
| lazy cells | a lazy nothing reads is not made: `ignore (lazy { … })`, or one an inlined function takes and drops; `lazy { v }` of a value (a literal, a name, a constructor, a function, or a tuple, list or record of them) is a cell made done, whose `await` runs nothing; `await (lazy { … })` is `await (task { … })`, which runs its task there, once, and `await (lazy { v })` is `v`; a pure `lazy { e }` whose free variables are loop-invariant is hoisted out of a loop so iterations share one cell instead of making one per iteration; a `let l = lazy { … }` that never escapes its creating fiber/scope (never entering a `task`, closure, local function, lazy `Seq`, handler arm, data field, `Ref`/mutable, return value or non-inlined call) uses an unsynchronized local cell (`lazy_make_local`) without waiter tracking or locks. Each of the core rewrites is a contextual equivalence proved in Lean (`formal/Formal/Equiv/`). After `let a = await l`, a later `await l` is `a`: the cell is done with what the first gave, as both the core (`Equiv.o2a_all`) and the protocol (`formal/Formal/RT/LazyCell.lean`) prove. A `let lazy` awaited once, outside loops, functions, tasks and handlers other than a `try`, keeps no state: its `await` runs its task, as a lemma of the translation of `let mut` proves (`formal/Formal/LetMut/LazyOnce.lean`) |
| typed equality | `==` and `!=` on closed types (`Float`, `Float32`, closed records, tuples, `Option`, `Result`, closed tagged ADTs, list literals and `List T` of a closed `T`) compare parts inline or through a module-local `$eq_<T>` helper, preserving SameValueZero and left-to-right single evaluation; every other type keeps `$rt.equals` |
| list loops | on JS, full calls to built-in `List.{map, fold_left, filter, filter_map, any, all, find, map_accum}` with a pure-stage lambda callback (and fused `Option.all (List.map …)`) lower directly to inline `for` loops without calling a combinator or closure per element. The operation of std decides this, not an `@inline` hint: a function of the same name in your own module is a call |
| workers | a top-level function whose stages before the last are pure gets `f$n` taking its dictionaries first and then all `n` arguments; a known full application calls it, a partial one keeps the curried `f`; a private function only ever applied fully has no curried form, and a non-escaping local function only ever called fully is emitted uncurried (a pure self-tail-recursive local helper entered once at the end of a tail block inlines its `for (;;)` loop directly without allocating a closure). An exported function of two or more parameters (or with dictionaries), `foreign` included, exports `f$n` beside `f`, and a full application in another module calls it: the `stages` of its `.iface` summary give `n`. Built-in combinators that accept pure multi-argument callbacks also emit an uncurried-callback worker `f$u<n>`, selected when the callback argument is a pure-stage lambda of the callback's arity (not computing between stages) |
| dictionaries | a method of an instance without a context, written, derived or a default made its own, is an exported constant `<instance>$<method>`; a method of an instance with a context whose methods are all written as functions, and that takes no default, is the constant `<instance>$<method>` of the context's dictionaries, which its dictionary is built with. A canonical use calls it directly, in the module or an importer, given the dictionaries of the context as resolved (`$i_Show_Option_a_…$show($i_Show_Int)(x)`): no dictionary of the instance is built, which runs none of the program's code. A closed dictionary expression or closed direct-method application that depends on no `given` is hoisted once per module as a `/*#__PURE__*/` constant (or computed lazily on first use when cycle order requires it). A dictionary passed as a value (an `EqHash` witness) is never replaced |
| foreign | a pure `foreign` that passes its arguments and result as they are is the import itself: `export const div$2 = $f_div`, and a full application in the module calls `$f_div`; functions carrying a selected `@native` override lower as `foreign` bindings and are treated as opaque by the release optimizer (never inlined or constant-folded away); a pure-stage Flick lambda of the callback's arity (not computing between stages) given to such a call arrives at its JS arity |
| lone effects | a runtime body that only returns one effect, `Effect.gen(function* () { return yield* x; })`, is `Effect.suspend(() => x)`: built as late, without a generator |
| matches and constructors | a `match` goes through the decision graph the go target uses too (see below), each test an `if`; the last test before a failure is not made, since the match is exhaustive; a tagged constructor applied to all its fields is the object it builds, `{ _tag: "Rect#…", _0: 3, _1: 4 }` |
| automatic transients | on targets declaring transient capabilities (`TransientCaps`, enabled on Go for `HashMap`, `HashSet`, `Trie`, and `HashRing`; disabled on JS/Wasm), dead-version update chains in `List.fold_left`, `List.fold_right`, self tail-recursive accumulator loops, uncaptured `let mut` loops, nested pipelines, and single-use `let` chains execute inside one edit-token transient session (`docs/formal/transients.md`, `formal/Formal/Equiv/Transient.lean`). Intermediate versions read after the next update, captured by a closure, stored in data, sent across a fiber, passed to unknown code, or crossing a handler stay persistent; `Finish` closes the token in O(1) and `Abort` preserves every still-reachable version on unwind or `try`-recovered failure |

A function whose first stage computes or runs something gets no worker:
joining the stages would move that work after the next argument. The
[tail-call loops](#recursion-stack-safety-is-not-the-whole-cost) are available in both profiles; runtime recursion stays a
chain of `Effect.gen` or `Effect.suspend` steps. Nothing reassociates
arithmetic (`(a + b) + c`), folds `x * 0`, runs or memoizes a task,
merges two `Layer` builds, moves a service lookup across `provide` or
drops a schema check. The automatic fiber schedule, and so the winner of a
race between branches ready at once, may differ between the profiles; the
cancellation points, explicit yields and finalizers of the program do not.

## Memory on JavaScript

The engine decides where a JavaScript value lives and when it goes away. So a
strict request is refused before a file is written, with both runtimes and for
a browser as for Node: [`@no_alloc`](../syntax/#functions-that-do-not-allocate)
with `FLICK-T145` and [`Buffer.Stack`](../buffers/) with `FLICK-T150`. A buffer
in external RAM or another named place does not have the type of a managed one
(`FLICK-T003`), and `Arena.allocator` answers `Unsupported` for these places.

The rest has the same properties on Node and in a browser, with the RT runtime
and with the Effect one:

| Property | On JavaScript |
| - | - |
| reservation | an arena, with its budget, and a `Static.area` take one `ArrayBuffer` each, at once. It never grows; a request that does not fit is refused |
| alignment | an element starts at a multiple of the requested alignment from the start of the block. In memory that holds up to 8 bytes, and `Arena.aligned` confirms no more |
| direct views | each type of element has one typed array over the whole block, made at the first use. A buffer or a slot is that array with the index of its first element and its length |
| leases | a new object for each loan. Its return, or the close of the owner, takes the array away from it, so an old lease reads nothing of the next holder |
| release | when an arena closes, all its buffers and leases let go of the block. The garbage collector takes it back when it runs, not at that moment |
| short views | `Bytes.slice` shares the storage of the whole: four bytes keep a block of a megabyte |

### What a run took

Node writes what a run took to the file `FLICK_MEMORY` names when the program
ends. The code for it is loaded beside the program, which carries none of it:

```sh
flick build --target js
FLICK_MEMORY=run.json node --import @flick-lang/runtime/rt/runner/memory dist/flick-main.js
```

```toml
[target.js.memory]
version = 1
measured = "run.json"
```

Then [`flick build --memory-report`](../cli/#memory-profile-and-report) shows

- `static` and `buffers`, the bytes of the static areas and of the arenas that
  were open together, and `used of the buffers`, how much of these arenas was
  given out;
- `made`: the `blocks` (array buffers), `views` (typed arrays over one), `leases`
  and `copies` (lists and texts copied to a block or from one) the runtime made
  for arenas, pools, areas and `Bytes`;
- `heap after the run`, what the engine still held once collected, and
  `backing after the run`, the array buffers in it.

These numbers belong to one program: the log names all its modules and the
manifest of its build, which pins the runtime and the adapter. After a change of
any of them the report does not show the run. `allocations` stays `null`,
because no engine tells how many objects it made. In a browser there is no file
to write; code of the host can read the same counters as `usage` from
`@flick-lang/runtime/usage`.

A block that does not grow does not mean that a loop allocates nothing. Below,
only the leases of the last line show in `made`; the bytes come from the engine
itself. They are for one round of a loop in a release build, with Node 24.22.3
on Linux x86-64, and another version may answer otherwise:

| In a round | RT | Effect |
| - | -: | -: |
| a call of a known function; the length of a short view | 0 | 0 |
| a call of a function held in a value | 96 | 96 |
| a function that returns a closure over the contents of a buffer | 256 | 256 |
| a number behind a type that is hidden | 41 | 53 |
| a list grown to 100 elements by `++ [x]` | 50,900 | 50,900 |
| `Local.Array` of 8 elements, one read | 112 | 112 |
| `Local.Array` of 100,000 elements, one read | 400,200 | 400,100 |
| `Ok` of a number | 40 | 32 |
| `Err` of a text it builds | 60 | 73 |
| a write and a read of a slot that is lent, at an index checked in that round | 41 | 32 |
| the claim, the loan and the release of a `Static.area` in a scope of its own | 3,400 | 3,900 |

## Go target

`[build] target = "go"` (or `--target go`) builds an app into one executable without
Node. The official backend component `flick/go` writes, for each entry, a Go
module under `go/<entry>/` of the output, with the runtime package `flickrt`
in it, and declares a host step that compiles it with `go build` into
`flick-<entry>`. Each Flick module is a package of its own, such as
`m_App_Main/m_App_Main.go`, and the value types they share are the package
`types`, so after an edit `go build` compiles only the packages the edit
reaches. Modules that name each other, which Go packages cannot, are one
package, `together`, and so are the modules with Go files beside them when
there are several. `--sources-only` writes one `package main` instead, with a
file for each module. A program
carries only the parts of the runtime it reaches: `flickrt/` holds the core
fiber, owner, service, cause and scalar value files together with the `flickrt`
files transitively referenced by the generated Go code, the `Host.*` services
it names, `"math/big"` imports and any reached optional runtime packages
(`flickpg` when `Database` is reached, `flickcompress` when
`Http.Middleware.compression` is reached), plus Go's `time/tzdata` only when
named IANA time zones are looked up; runtime tables and buffers inside reached
files are built on first use so unreached subsystems (`net/http`, TLS/crypto,
`regexp`, `math/big`, codecs, dates/Intl, SQL and the test runner) are neither
linked nor initialized at startup. The step
runs on a copy that holds only what this build wrote, so a file an earlier
build left in `go/<entry>/` never reaches the compiler. Only what `main` reaches is compiled, and a construct the
target does not compile yet is `FLICK-P012` with what it names, never a
runtime stub; for now that is a lazy `for` that reads services
and a `foreign` binding without a
Go implementation: in the runtime for the standard library, part of which
has none yet beyond the core (most of `Stream`, queues, schedules beyond
`recurs`, parts of `Codec`), or beside the program for its own bindings
(see [FFI](../ffi/#the-go-target)). Reachable uses of modules gated to other
environments (such as JS-only modules with `@when "js"`) report `FLICK-P064`
already in `flick check`, the editor and `flick build`; unused imports do not
fail. `Rpc` and `server fn` speak the
wire of the js target, so a Go backend serves a JS frontend (see
[Typed RPC](../rpc/#on-the-go-target)).

Values have the representation of the JS target, in Go terms:

| Flick | Go |
| - | - |
| `Int` (`Int32`) | `int32` |
| `Int8`, `Int16`, `Int64` | `int8`, `int16`, `int64` |
| `UInt8` (`Byte`), `UInt16`, `UInt32`, `UInt64` | `uint8`, `uint16`, `uint32`, `uint64` |
| `Float`, `Float32` | `float64`, `float32` |
| `BigInt` | `*big.Int` on typed Go paths; named bindings, parameters, literals, and aggregate fields are never mutated, while unnamed rvalue temporaries inside compound `BigInt` arithmetic expressions (`(x * a + b) % m`) reuse their `*big.Int` buffer in place |
| `String` | `string` holding WTF-8 |
| `Bool`, `Unit` | `bool`, `flickrt.Unit` |
| `Ordering` | `int8` (`-1` = `LT`, `0` = `EQ`, `1` = `GT`, `flickrt.Ord`) on typed Go paths, lowered directly across `compare`, `<`, `<=`, `>`, `>=`, `==`, `!=`, and `match`; preallocated `*flickrt.Data` singletons (`flickrt.LT`, `flickrt.EQ`, `flickrt.GT`) at erased `flickrt.Value` boundaries via zero-allocation `flickrt.BoxOrdering` / `flickrt.AsOrdering`, preserving `flickrt.Constructed`, `show`, schemas, and JSON codecs |
| a concrete tuple `(T0, T1, …)` on a typed Go path | a dedicated Go value struct `Tup_…`, declared once in `tuple_types.go`, with typed positional fields (`F0`, `F1`, …; scalars including `*big.Int`, `Ordering`, `Option`, closed records, closed ADTs, concrete `List` slices, and nested concrete tuples; packed pointer-bearing first, capped at 128 bytes). Carried by value with zero heap allocation through locals, `let mut`, known calls (including across modules), self tail loops, and closed aggregates; destructuring reads `.F…` directly, `==` uses Go `==` or `Eq_Tup_…`, and verified derived `Eq`, `Ord`, `Hash`, and `Show` operate directly on native fields (custom instances are never bypassed). Erased `flickrt.Value` boundaries convert via `Box_Tup_…` / `As_Tup_…` to and from `[]flickrt.Value` |
| a concrete `List T` on a typed Go path | a Go slice `[]T` (`[]int32`, `[]string`, `[]*big.Int`, `[]R_…`, `[]Tup_…`, `[]A_…`, `[]*AR_…`, `[]flickrt.Opt[…]`, `[][]U`, …) when `T` has a concrete typed Go representation. Carried unboxed across top-level, worker, and specialized parameters and results, `let` and `let mut` locals, `if`/`match` joins, strict comprehensions, list pattern matching (`len(xs)`, `xs[i]`, `xs[n:]`), self tail loops (retaining zero-copy slice-offset walking over `[]T`), `==` / `!=`, and derived `Eq`, `Ord`, `Hash`, and `Show`, as well as fields of closed records, closed ADTs, concrete tuples, and concrete `Option` (`flickrt.Opt[[]T]`). `List` primitives (`map`, `filter`, `fold_left`, `range`, `reverse`, `zip`, `sort` / `sort_by` via `slices.SortStableFunc`, `[x, ...rest]`, `take` / `slice` capped with `:k:k` so `append` never aliases shared tails, …) run directly over `[]T` without `[]flickrt.Value`. Crossing into or out of erased `flickrt.Value` fallback code converts `[]T <-> []flickrt.Value` (`O(len)`), and the Go build records every boundary conversion site (`module`, `item`, `span`, direction, and concrete `[]T` type) |
| a polymorphic or oversized tuple, an erased `List` | `[]flickrt.Value`; `[x, ...rest]` shares the storage of the list |
| a record (closed shape) | a dedicated Go struct `R_…` (or `R_empty` for `{}`), declared once in `record_types.go`, carried by value through known closed-type calls, locals, `let mut` variables and self tail loops. Fields lie in canonical sorted label order (JS array-index keys ascending, then UTF-16 code-unit order — matching `Record.labels` and the JS target), with concrete scalar fields (`int32`, `float64`, `bool`, `string`, `*big.Int`, fixed-width scalars), `Ordering`, nested closed records, concrete tuples, concrete `List` slices, and eligible closed ADT fields stored unboxed by value, packed pointer-bearing fields first, and remaining fields as `flickrt.Value`. Code that knows the closed shape reads fields directly (`p.F0`, `x.F0.F0.F0`), copies and updates `{ ...r; … }` by value on the stack, and compares with Go `==` or a typed `Eq_R_…` helper; field expressions still evaluate in source order. Value-receiver methods implement `flickrt.RecordView` and `flickrt.RecordEqual`, so a struct crosses into `flickrt.Value` directly without rebuilding a `*flickrt.Record` |
| an open, polymorphic, or runtime-built record | `*flickrt.Record` (or any `flickrt.RecordView` passed across the erased boundary), read by label through `flickrt.RecordView` (`Get`, `Lookup`, `Keys`, `Len`, `At`), copied by `{ ...r; … }`, and converted back into a closed struct via `As_R_…` at typed boundaries |
| a small, nonrecursive, closed ADT or concrete `Result` on a typed Go path | a dedicated Go value struct `A_Module__Name` (or `AI_Module__Name__<hash16>` for concrete instantiations such as `Result String Int`), declared once in `adt_types.go`, with a `uint8` discriminant (omitted for single-constructor types, up to 255 variants) and a pooled set of typed payload slots (scalars, `Ordering`, value-free `Option`, value-free closed records, nested closed ADTs, concrete tuples, concrete `List` slices; packed pointer-bearing first, capped at 64 bytes). Carried by value with zero heap allocation through locals, `let mut`, known calls (including across modules), self tail loops, and closed aggregates; `match` tests `.Tag` and reads `.F…` directly, `==` uses Go `==` or `Eq_A_…`, and verified derived `Eq`, `Ord` (`compare`, `<`, `<=`, `>`, `>=`), `Hash`, and `Show` operate directly on native fields (custom hand-written instances are never bypassed). Erased boundaries (`flickrt.Value`, polymorphic calls, closures, generic runtime helpers, FFI) convert via `Box_A_…` / `As_A_…` to and from `T_Module__Name` / `*T_Module__Name` (program and pure-Flick built-in ADTs) or `*flickrt.Data` (`Result`), preserving constructor identity, wire formats, codecs and `flickrt.Constructed`. Polymorphic, GADT, oversized, or `flickrt.Value`-bearing ADTs stay on the erased path (`Option` and `Ordering` use their dedicated typed layouts) |
| a recursive closed ADT on a typed Go path (direct or mutually recursive) | a typed Go pointer `*AR_Module__Name` (or `*ARI_Module__Name__<hash16>` for concrete instantiations), declared in `adt_types.go` (including eligible recursive pure-Flick built-in ADTs). **Shape 1** (one nullary + one payload constructor, such as `Leaf \| Node …`, including record-over-constructor payloads) represents the nullary constructor as `nil` (`match` tests `== nil` / `!= nil`, constructor fields hold `*AR_…`, and `Option` over a nil-represented pointer ADT uses `flickrt.Opt[*AR_…]` rather than `OptRef` so `None` stays distinct from `Some Leaf`). At erased `flickrt.Value` boundaries, `Box_AR_…` maps `nil` to the non-nil `T_Module__Nullary{}` `Constructed` singleton (never placing a typed-nil `(*AR_…)(nil)` in `any`) and `As_AR_…` maps it back to `(*AR_…)(nil)`. **Shape 2** (other recursive and mutually recursive closed ADTs with `>2` constructors or multiple payload constructors) points to a struct with pooled typed payload slots (pointer-bearing fields packed first) and a `Tag uint8` discriminant (when `>1` variant), with shared package-level `*AR_…` singletons (`S_…_<vi>`) for nullary constructors. Derived `Eq`, `Ord`, `Hash`, and `Show` operate directly on typed fields without bypassing custom instances, preserving `flickrt.Constructed`, wire formats, and JSON/Schema codecs |
| a constructor | `*flickrt.Data` with the tag of the JS target; `Fields()` is its fields, up to two of them held in the value itself |
| a tagged constructor without retained dictionaries, of a program or pure-Flick built-in type | a Go type of its own: `*T_Module__Name` holding the fields when it has fields, or a zero-size value type `T_Module__Name` (`struct{}`) constructed as `T_Module__Name{}` with no allocation when it has none. Fields declared with a concrete scalar type (`Int`, `Float`, `Bool`, `String`, `BigInt`, fixed-width scalars) are stored unboxed (`int32`, `float64`, `bool`, `string`, `*big.Int`, …), packed with pointer-bearing fields first; polymorphic and non-scalar fields stay `flickrt.Value`. A `match` asks Go for the type (`Is_T_Module__Name`), compares no tag, and reads unboxed scalar fields directly without boxing; derived `Eq`, `Ord`, `Hash`, `Show`, and `==` operate directly on those typed fields. The runtime reads any constructor value as `flickrt.Constructed` (`TagName()`, `Fields()`) and builds one with `flickrt.Construct(tag, fields...)`; a constructor of a runtime-marshaled built-in module (erased `Ordering`, erased `Option`, `Queue.Strategy`, …) and one holding a dictionary stay `*flickrt.Data` |
| a concrete `Option T` on a typed Go path | an allocation-free by-value Go representation chosen from `T`: `flickrt.OptBool` (`uint8` sentinel: `0` = `None`, `1` = `Some false`, `2` = `Some true`) for `Option Bool`; `flickrt.OptRef` (`struct{ val flickrt.Value }` with `nil` sentinel for `None`) when the non-`Option` payload is an erased reference guaranteed non-nil (erased tuples, functions, erased `List`, erased `Result`, non-unboxed ADTs); `flickrt.Opt[T]` (`{ Val T; Ok bool }` presence flag) for `Int`, `Float`, `String`, `BigInt`, `Ordering` (`flickrt.Opt[int8]`), concrete `List U` (`flickrt.Opt[[]U]`, keeping `None` distinct from `Some []` without relying on nil vs empty slice headers), closed records (`flickrt.Opt[R_…]`), concrete tuples (`flickrt.Opt[Tup_…]`), nil-represented recursive pointer ADTs (`flickrt.Opt[*AR_…]`), `Unknown`/foreign-opaque payloads, and every nested `Option (Option U)` so `Some None` and deeper nestings stay distinct. Polymorphic `Option a` and open/polymorphic `Option { … }` stay tagged `*flickrt.Data`, and erased boundaries (polymorphic calls, generic runtime observers, `flickrt.Value` Go FFI) convert to and from the tagged `"Some"` / `"None"` `*flickrt.Data` form |
| `opaque type alias T … = U` | the Go representation of `U` (scalars, `Ordering`, concrete `List` slices, concrete tuples, concrete `Option`, closed records, closed ADTs, and constructor fields unfold `opaque type alias` declarations across modules, so inside and outside the defining module agree on the same Go layout) |
| `unboxed type T = C f` with a scalar field | the Go representation of the field, also as the payload of an `Option`: `Option (Buffer.Fin n)` is `flickrt.Opt[int32]`. The type keeps its own instances; with any other field it is a `flickrt.Value` |
| a constructor declared over a record, `Node { left : Tree; key : Int }` | `*T_Module__Name` holding the closed record shape's Go struct `R_…` directly by value (`struct { rec R_… }`): one constructor allocation with unboxed scalar fields and direct `.rec.f…` access in `match`, no `*flickrt.Record` header. Labels lie in canonical sorted order (field expressions still evaluate in source order); an erased record passed whole (`Node r`) is converted via `As_R_…` |
| a function | `func(*flickrt.Fiber, flickrt.Value) flickrt.Value` per stage; one of two or three arguments whose stages before the last are pure is `flickrt.Fn2` or `flickrt.Fn3`, which takes them at once. In release Go code, a concrete function value uses a curried typed Go signature `func(*flickrt.Fiber, T) R` per stage (taking `*flickrt.Fiber` and its parameter unboxed when `T` has a typed Go representation, and returning the next stage's typed function or typed result `R`), called directly without `flickrt.Apply` or boxing while polymorphic, higher-rank (`forall`), existential, and aggregate-field function values remain erased `flickrt.Value`. Bidirectional adapters convert between typed Go functions and erased `flickrt.Fn` / `DirectOp1` values at `flickrt.Value` boundaries, and typed `List` and `HashMap` callbacks adapt typed function values directly without `flickrt.Apply`, preserving strict left-to-right stage evaluation order, defects, captured `let mut` state, and invocation fiber |
| a dictionary | `*flickrt.Dict`; superclasses and default methods made on first use |
| `Ref T` | `*flickrt.Ref`, lock-free with no mutex or `defer`: `Ref.get` and `Ref.set` use atomic loads/stores (`atomic.Uint64` unboxed for `Int`, `Int64`, `Float`, `Bool`, and `atomic.Pointer[flickrt.Value]` for other types) and `Ref.modify` uses a linearizable CAS loop. In release programs where reachability proves no second goroutine can run, `Ref.make`, `Ref.get`, and `Ref.set` use plain non-atomic slots on `*flickrt.Ref`; additionally, any block-local non-escaping scalar `Ref` (`Int`, `Int64`, `Float`, `Bool`) accessed solely via `Ref.get` and `Ref.set` (including inside synchronously fused `Stream` stages) lowers to a plain Go local variable with no heap allocation or atomics |

Numbers and strings keep the semantics of the JS target: `Int` wraps
around in 32 bits and divides by zero to `0`, `**` truncates a negative
power; `Float` is IEEE double with JS `%` and `Math.pow`; `==` is
SameValueZero; `show` writes a `Float` as JS `String` does
(`0.30000000000000004`, `1e+21`, `-0`), the same digits constant folding
writes. A `String` counts UTF-16 code units in `length`, indices and slices;
a slice may cut a surrogate pair, `++` joins the halves back, strings order
by code units, and writing to stdout replaces a lone half with U+FFFD as
Node does. Normalization and case mapping (`ß` to `SS`, a final sigma,
the Turkish and Azeri i, Lithuanian dots, Greek capitals without accents)
follow tables `tools/go-unicode/gen.mjs` writes from Node's ICU, and a
locale tag is checked and canonicalized as V8 does, with its `RangeError`
for an invalid one; a `RegExp` runs on Go's RE2 engine, with positions in code
units and JS's `$` replacement patterns, and syntax RE2 lacks (lookaround,
backreferences) is a `RegExpError`. `String.locale_compare` orders as
`Intl.Collator` does: the Unicode Collation Algorithm on CLDR 48's root
collation and its tailorings for the languages of 52 common locales, which
`tools/go-collate/gen.mjs` builds as ICU does; a tag of another language
collates as the default locale, and `-u-co-…` extensions are ignored.
`DateTime` formats from tables
`tools/go-intl/gen.mjs` writes from Node: the languages of 52 common
locales with every regional variant ICU has, a tag resolved as V8 resolves
it, zone names by metazone (`CET`, `Central European Standard Time`) at the
offsets a zone has in 2024, and an offset (`+01:00`, `+0100`) taken as a
zone's name. A date in text (`DateTime.make`,
`Config.date`, HTTP dates) is read by a port of V8's `Date.parse`, legacy
forms included; a date-time without an offset is local time, Go's
`time.Local`. `Cli.file_parse` reads INI, TOML and YAML with ports of
the parsers of the JS target, their errors included.

A pattern RE2 reads still means something else in a few places, because
RE2 has no JS mode and Flick passes the source on as written:

- `\s` is ASCII whitespace without `\v`; `.` matches `\r`, U+2028 and
  U+2029; `^` and `$` with `m` break lines only at `\n`.
- There is no non-`u` mode: `.` and a class take a whole code point, never
  one surrogate half, and `\p{…}` is a Unicode class read from Go's
  Unicode 15 tables rather than the literal `p{…}`.
- `i` folds case as Unicode simple folding, so `ſ` matches `s` and the
  Kelvin sign matches `k`; JS keeps those apart.
- `replace_all` skips an empty match right after a non-empty one: `a*` on
  `"baaac"` gives `-b-c-`, JS gives `-b--c-`.
- A replacement reads `$$`, `$&`, `` $` ``, `$'` and `$n`, not `$<name>`.
- Flags other than `g`, `i`, `m`, `s` and `y` are ignored rather than a
  `SyntaxError`, so `d`, `u` and `v` change nothing.
- A `RegExpError` carries RE2's text, not V8's. It is also what lookaround,
  backreferences, `\u…`, `\c…`, `[\b]`, `[^]` and a repeat above 1000
  give, all of which JS accepts.

A `Seq` restarts on every iteration as on the JS target; a lazy `for` is
one. A `HashMap` or `HashSet` lists its entries in the order a HAMT
walks them, by `Hash.hash` five bits at a time from the lowest,
so an unsorted `to_list` prints the same on both targets.
Bulk `HashMap` and `HashSet` operations (`from_list`, `from_seq`, `rehash`,
`insert_many`, `remove_many`, `union`, `map`, `flat_map`, `filter`,
`compact`, `filter_map`, `intersection`, `difference`) — and, in release mode,
compiler-recognized dead-version update chains (`List.fold_left`,
`List.fold_right`, self tail loops, uncaptured `let mut` loops, nested
pipelines, and single-use `let` chains) over `HashMap`, `HashSet`, `Trie`, and
`HashRing` — run inside a transient session keyed by a single edit token with
session-local slab allocation (`hamt_typed_slab.go`, `trie_transient.go`):
nodes created by the active session mutate in place, shared nodes from any
existing version are copied at most once, `Finish` closes the token in constant
time, and `Abort` preserves every still-reachable version on unwind or
`try`-recovered failure so Flick exposes no transient API. On the Go target,
`Trie` and `HashRing` use typed Go runtime representations
(`flickrt.typedTrie[V]` with exact UTF-16 code-unit order and
`flickrt.typedHashRing[V]` with deferred point rebuild/sort in sessions via
`@native ... when go`), while the pure Flick implementations in `Trie.fl` and
`HashRing.fl` remain the portable implementation for JS, VM, Wasm, and
`flick-model`.
List concatenation `xs ++ ys` and `List.append` (`flickrt.ListConcat`,
`flickrt.ListConcatSlice`, `flickrt.ListAppendSlice`) track the claimed
length of each growing backing array in a bounded atomic table (256
backing arrays): appending to a list that ends at its array's claimed
length claims the spare room with an atomic compare-and-swap and writes
in amortized constant time, while appending to any earlier, branched, or
concurrently contested list copies into a fresh array; every returned
slice caps its capacity (`len == cap`) so shared prefixes and concurrent
fibers never alias. In release mode, a self-tail loop accumulator `acc : List T`
updated solely by `acc ++ [x]`, `List.append x acc`, or `acc ++ ys` and read
only on loop exit clones its input slice once on the first append, grows in
place with Go's `append`, and caps capacity (`xs[:len(xs):len(xs)]`) on exit
without per-element atomic bookkeeping.
Integer range batches offered to an empty `Queue` (`QueueOfferAllRange` /
`QueueTakeAllChunkInt`) stay in an unboxed `[]int32` fast mode until any
dynamic queue operation promotes the queue transparently to `[]flickrt.Value`.

A top-level function is a Go function of its execution fiber, dictionaries
and all its parameters; a full application calls it, and a partial one or a
use as a value makes a function of values around it. Acyclic top-level function
aliases (`let peek = Fln.Lex.Text.peek`) resolve to the underlying Go function
with no package variable or initializer, wrapping it on demand when used as a
value. Local `let` and `let rec` functions without class dictionaries or
intermediate effect stages compile to direct uncurried Go function variables
(omitting `*flickrt.Fiber` when pure and fiber-free) and wrap on demand only
when escaping or partially applied. A parameter that is a native scalar (`Int`, `Float`, `Bool`, `String`, `BigInt`, fixed-width integers and `Float32`), `Ordering`, a concrete tuple, an eligible
concrete `Option T`, a closed record shape, an eligible closed ADT / concrete `Result` (including through `opaque type alias`), and a result that is one, has its typed Go representation
there (`func F(fb *flickrt.Fiber, n int32) flickrt.Opt[int32]`), built-in scalar and `Ordering` `Eq`, `Ord`, `Hash`, `Show`, and `Display` (including `"\{s}"` interpolation, which keeps a `String` unboxed with no call) lower directly on Go's native scalar types, and the standard-library runtime primitives of `String`, `Int`, `Float`, `BigInt`, `Bool`, `Hash`, `Bytes`, `Host` console/environment/clock, concrete `Option` (`is_some`, `is_none`, `with_default`, `or_else`), and the scalar or concrete-`Option` operations of `List`, `HashMap`, and `HashSet` (`length`, `size`, `is_empty`, `any`, `all`, `find_index`) take and return Go's typed scalars, `Ordering` (`flickrt.Ord`), allocation-free `Option` layouts (`flickrt.Opt[T]`, `flickrt.OptBool`, `flickrt.OptRef`), and `flickrt.Unit` directly (deriving erased wrappers when passed as values), so a scalar, `Ordering`, concrete tuple,
concrete `Option`, closed record, or closed ADT passed to a known function or typed standard-library primitive (including across modules), matched, unwrapped with `?`,
updated with `{ ...r; … }`, read via `p.field`, compared with `==` or `compare`, stored in a closed aggregate or `let mut`, or carried across a self tail loop
adds no `flickrt.Value`, `[]flickrt.Value`, `*flickrt.Record`, `*T_…`, or `*flickrt.Data` allocation; adapting at the
erased `flickrt.Value` boundary happens only when crossing into open-row or polymorphic code,
closures returning `flickrt.Value`, generic runtime helpers, or `flickrt.Value`
FFI. The tail calls that are loops on the JS
target (see [Recursion](#recursion-stack-safety-is-not-the-whole-cost))
are loops in Go too: a self call is a `for` that assigns the next arguments
and continues, and a group of functions calling each other is one Go
function looping over a `switch` on the member to run. Go also loops on a
tail call whose last stage runs effects, which the JS target keeps on its
heap step by step. Other recursion uses Go's stack, which grows up to 1 GB.
A defect prints its message and the Flick lines of the stack, from `//line`
directives the generated code carries. Top-level values are assigned by one
function per module, run in the order the modules depend on each other.
The cases of `tests/run` listed in `tests/run/portable.txt` run on both
targets and give the same output.

A method written as a function is a Go function of its own, and the
instance's dictionary holds it; that of an instance with a context takes
the context's dictionaries first, as a constrained function does, and the
dictionary holds it applied to them. A method an instance without a
context computes is a package variable, set as its dictionary is built.
Where the checker resolved a method to such an instance (`show 3`,
`compare` of two values whose `Ord` is derived, `show` of an
`Option Int`), the code calls that function, or applies that variable,
with no lookup in the dictionary; the dictionaries of a context are passed
as they were resolved, a known instance, a constraint's or the local one
of an `unpack`, and the instance's own dictionary is not built. That
holds for an instance with a context only when every method is written
as a function: building its dictionary then runs none of the program's
code. Unspecialized instance method functions take and give `flickrt.Value`, so
polymorphic code that reaches a method through a dictionary calls the same
representation. Every other method is looked
up in its dictionary where it is used: that of a constraint, of the
argument of a parameterized module or the local one of an `unpack`, one a
value holds, one of an instance with a context that computes a method,
and a method an instance takes from a default of its class. In release a
default may first become the instance's own method (devirtualization above),
and is then called directly too.

Go release builds can reuse specialized bodies from a fetched dependency pinned
in `flick.lock` across projects. The first version covers pure generic leaf
functions called with scalar types or tuples of scalars. Each consumer attaches
its own source locations and builds its own Go executable. The compiler,
backend pin, target configuration, package origin, body and concrete argument
types determine compatibility. `--timings` reports reused and newly built
bodies per definition and the size of each module's template page.

In the release profile on Go, whole-program specialization runs after the
per-module passes over the combined own and built-in modules reachable from
each entry (or test suite). Each polymorphic function and static instance
method called with concrete types gets a deterministic copy whose parameters,
locals, and result use Go's typed representations (`[]T` slices, `flickrt.Opt[T]`, `int8`
`Ordering`, `Tup_…`, `R_…`, `A_…`, `*AR_…`, and native scalars), and whose statically
known class dictionary arguments are devirtualized recursively (`Option.with_default`
on `Option Int` takes `flickrt.Opt[int32]` with no `BoxOptInt`, `show` on
`Option Int` calls a specialized `Show (Option a)` copy taking
`flickrt.Opt[int32]` with no dictionary argument, `List.sort` / `List.sort_by`
on concrete lists sort via `flickrt.ListSortSlice` (`slices.SortStableFunc`) over `[]T`
(or `flickrt.ListSortLess` when erased) with no
`flickrt.Method`, `flickrt.Apply2`, or `*flickrt.Data`, list `eq` / `compare`
use `flickrt.EqListComparable` / `flickrt.EqList` / `flickrt.CmpList` on `[]T` (or `flickrt.ListEqualsWith` / `flickrt.ListCompareWith`), and canonical
`EqHash` / `HashSet` / `HashMap` witnesses over scalar or verified derived
`Hash` keys use `flickrt.EqHashDirect` / `flickrt.HashSetEmptyDirect` /
`flickrt.HashMapEmptyDirect`). Local `given`, `unpack`, GADT existential, and
`EqHash` value dictionaries stay runtime dictionary arguments so local
dictionary precedence is preserved; polymorphic recursion under a `forall`
signature, higher-rank callbacks, packed first-class modules and existentials,
GADT constructors holding dictionaries or existentials, open-row polymorphic
callbacks, and polymorphic `foreign` bindings stay on `flickrt.Value` with
exact boundary coercions (recording each `[]T <-> []flickrt.Value` conversion site in the build report). A post-specialization pass inlines small specialized combinators and tiny `$s_` helpers (such as `Option.with_default` on concrete `Option` types) across built-in callers, beta-reduces callback lambdas, and fuses adjacent `match` trees; a copy of an `@inline never` function stays a call there too. Exceeding the specialized-instance or Go output-byte
budget reports `FLICK-P012`. The debug profile skips whole-program
specialization as the reference lowering.

In Go release builds, statically resolved closed JSON `Schema` codecs (built
from `deriving Schema` records, by-value ADTs, tuples, `List`, `Option`,
`Result`, scalars, `BigInt`, `BigDecimal`, and `Unit` via `Codec.json` /
`Codec.general` / `Codec.list`) also emit specialized helpers in
`schema_json.go` (`WriteJSON_…`, `EncodeJSON_…`, `ParseDecodeJSON_…`,
`DecodeValueJSON_…`). Fused `Codec.encode_result` + `Json.stringify`,
`Json.stringify (Codec.encode …)`, `Http.ServerResponse.schema_json`, fused
`Json.parse` + `Codec.decode_result` / `Codec.decode`, and `Codec.decode_result`
/ `Codec.decode` stream directly between JSON text and typed Go structs and
slices (`R_…`, `A_…`, `[]T`) without intermediate `*flickrt.Record` maps or
`[]flickrt.Value` slices, and `Codec.json` on a closed record attaches a typed
streaming writer via `flickrt.SchemaJsonCodecTyped`. Any failure, non-finite
float, duplicate object key, or reordered ADT `_tag` falls back to `Json.parse`
and the runtime `Schema` codec so V8 parse diagnostics, last-wins duplicate
keys, and exact `SchemaError` issue ordering (unknown key, missing key, then
per-field in canonical UTF-16 label order) remain identical to debug. Recursive
schemas, `Schema.unknown`, `Schema.redacted`, refined schemas, enums, and
`codec` blocks stay on the runtime codec, and programs that reach no compiled
`Schema` JSON codec omit `schema_json.go`. On Go, `Fln.Codec.encode` streams
canonical single-line FLN text directly from the `Schema` witness via
`flickrt.SchemaFlnEncodeText` (`@native ... when go`), bypassing intermediate
`Fln.Value` AST nodes while keeping the pure Flick implementation for JS, VM,
Wasm, and `flick-model`.

On both targets a `match` is compiled through a decision graph
(`flick-backend-support/src/decision.rs`). Each test the arms make of the
scrutinee, a constructor's tag, a literal or a list's length, is made once
for every arm that needs it, so arms of one constructor with different
nested patterns share its test. Tests only read the scrutinee, evaluated
once, and its parts. Arms are still tried in the order written: a guard
runs only when its arm's pattern matched and every arm before it failed,
at most once, and a guard that fails goes on to the arms after its own,
never to another alternative of its or-pattern. Names are bound before
the guard, to the parts the first alternative that matches gives. An arm
the graph reaches from several branches has its body written once: each
branch assigns the arm's names, declared before the tests, and goes to the
body with `goto`. The JS target tries such a match arm by arm instead, as it
does one of more than 16 arms, whose graph would spend the fuel budget of
the backend component, and one on a walked list. A match whose graph would have more than 32 nodes plus
16 per arm is compiled arm by arm instead.

Every generated Flick function takes its execution fiber, `*flickrt.Fiber`,
first, including pure functions and callbacks. A saved function uses the fiber
of its invocation, not its creation, so URL rendering observes the current
redaction names without process-global state. Pure stages remain pure.
A `task` is a Go closure of the fiber that runs again on each `await`.
A typed failure, a defect or an interruption is a Go panic carrying a
cause tree; `try` recovers it by the rules of the JS target,
and a failing `main` is reported as the JS runner reports it. A service is
its key `M.S`, looked up in the fiber's services when the operation runs,
so a task built outside `provide` and awaited inside it sees the provided
service. Each fiber of `Fiber.spawn`, `parallel`, a race or a `timeout` is
a goroutine. Interruption is cooperative: it is checked at runtime effect
calls, in blocking waits and at the head of effectful tail-call loops;
pure loops remain checkpoint-free. `Effect.uninterruptible` defers it. A `scope` closes as on the JS
target: admission ends, children are interrupted and awaited with their
supervisors, the foreign calls they left running end, then finalizers run
last first and their failures join the body's once. Layer finalizers report
only cleanup failures and still observe the original exit. `Ref`, `Deferred`, `Latch`,
the semaphores and the synchronized refs are safe across goroutines.
At startup the runtime sets the Go garbage collector target to `GOGC=400`
(`debug.SetGCPercent(400)`) unless `GOGC` is set in the environment, trading
heap headroom for lower collector CPU on short-lived allocations. SIGINT and
SIGTERM interrupt `main` and close its scopes, and the exit code
is the JS runner's: 130 or 143 when only the signal stopped it. What a
program printed is written out before a fiber blocks, and line by line once
fibers run beside `main`.

A schema witness is a value of the runtime's schemas, and `Codec.json`
reads and writes the canonical JSON form of the JS target, with the same
issues, paths and texts, and `Json.parse` fails with V8's messages. An
`Http.Server.serve` listens with Go's `net/http`: each request runs its
handler in a fiber of its own with the services of the call, a failure
answers with the status of the JS target, and closing the scope stops
accepting connections and waits for the running requests. Each request owns
its resources through response-body streaming. After the grace period
(20 seconds by default), remaining requests are interrupted and joined,
including their finalizers, before the server owner's resources are released.
The grace timeout does not bound cleanup or uninterruptible work. The rest of
`Http` and `HttpApi` follows the JS target: headers, cookies,
URLs, the router's defaults, middleware, multipart forms, static files,
streamed bodies, the client on `net/http` (interrupting a fiber cancels its
request), typed `HttpApi` clients and the same OpenAPI document. What
`net/http` decides differs: a response's status text is always the
standard one, and the client sends a request's headers sorted by name. The
server sees a request's headers in the order they came, as Node does, over
HTTP/1.x; where it cannot follow a connection's framing they come with the
host first and the others by name. Compression with
brotli and zstd uses the Go modules `andybalholm/brotli` and
`klauspost/compress`, which a program requires only when it reaches
`Http.Middleware.compression`; its first build downloads them unless the
module cache has them.

URL rendering and HTTP error details use the current fiber's
`Http.UrlParams.with_redacted_names`, including nested and concurrent scopes;
an error retains its masked URL after leaving the scope. Router constraints
and composite parameters are checked before selecting a handler. Constraints
use RE2: unsupported JavaScript regex syntax, including mixed regex/composite
segments that need lookaround for a multi-character separator, is rejected
when the route is constructed, never treated as an unrestricted parameter.

`FileSystem.node` implements `access`, `copy`, `copy_file`, `chmod`, `chown`,
`glob`, `link`, `open`, `read_link`, `real_path`, `symlink`, `truncate` and
`utimes`; `open` belongs to its surrounding scope. `noFollow` is atomic on
POSIX and a typed `BadArgument` on Windows, as in Node. Windows `chown`
reports Go's unsupported-operation error rather than Node's no-op success.
File-handle foreign operations not yet ported remain `FLICK-P012`;
`stat` metadata remains partial.
Glob's POSIX classes are checked on the minimum Go 1.23, including unassigned
code points. `Stream.watch` uses inotify on Linux, kqueue on macOS and
`ReadDirectoryChangesW` on Windows. Unlike Node's FSEvents, kqueue does
not coalesce events, and a file created as its new directory is listed
may be reported twice. Where the system has no notifications, or runs out
of watches or descriptors, the path is polled every 50 ms; Node fails
there.
`Path.node` and the paths of `Cli` flags are Node's win32 paths on Windows
(`tools/go-path/gen.mjs` checks them against `path.win32`), POSIX elsewhere.

`flick run` and `flick dev` of a project that emits go build its
executable into the run generation and start it, `dev` rebuilding and
restarting it on each change; `flick test` builds one executable,
`flick-test`, that runs the `tests` of every test module with the node
runner's options, seeds and output. Building needs Go 1.23 or later on
`PATH`, as Gleam needs Erlang or Node: `flick` does not ship a Go
toolchain, and the executable it builds needs nothing installed. The
project must also let the backend run it: `[tools]` `"flick/go" = ["go"]`
in `flick.toml`, or `--allow-tool go` for a file built outside a project
(`FLICK-P029` otherwise). It is built without cgo by default, so no C compiler is
needed either; pass `--cgo` (or `[target.go] cgo = true`) to build with `CGO_ENABLED=1`.
Pass `--sources-only` (or set `[target.go] sources-only = true`) to
`flick build --target go` to emit the Go module sources without invoking
`go build` or requiring `go` on `PATH` or in `[tools]`: apps write
`go/<entry>/` (with `main.go`) without producing `flick-<entry>`, and
libraries or standalone files without a `main` entry write every own module
and its reached runtime files to `go/lib/` with `init.go` (`flickInit()`).

### What is known about memory on Go

A strict request is refused, because neither the emitted source nor one run
proves it for every path of a program:

| Request | Answer on Go |
| - | - |
| [`@no_alloc`](../syntax/#functions-that-do-not-allocate) | `FLICK-T145`: the Go compiler decides what it puts on the heap |
| [`Buffer.Stack`](../buffers/) | `FLICK-T150`: escape analysis does not say where a value will be |

The rest is known from three sources, and each holds for something else:

| Known from | What | Holds for |
| - | - | - |
| the generated code | the bytes of every `Static.area` the program reaches; the budget of an arena, reserved in one block without pointers; the width, the alignment and the offset of the elements in it | every build of the source |
| one version of Go with its settings and architecture | what escapes to the heap (`go build -gcflags=-m ./...` in `go/<entry>`, which names Flick lines), the sections and the size of the file | that toolchain: another version may answer otherwise |
| one run of one file | how many objects it allocated, how large the heap grew, what it still held at the end | that file and the path the run took |
| nothing | whether a value is on the stack of the system, the most memory of all possible runs, when the collector gives memory back | |

[`flick build --memory-report`](../cli/#memory-profile-and-report) shows the
first, the compiler with its settings, and a run of the very file it has built.
A program writes what its run took to the file `FLICK_MEMORY` names, and
`flick.toml` names that file:

```sh
flick build --target go
FLICK_MEMORY=run.json dist/flick-main
```

```toml
[target.go.memory]
version = 1
measured = "run.json"
```

`heap` is what Go took from the system for its heap, `buffers` the budgets of
the arenas that were open together and `static` the static areas; both are in the
Go heap as well. `allocations` counts the objects from the start of `main` to
its end. A program that is killed writes nothing. Another version of Go or
another setting makes another file, and the report does not show the run for it.
Neither a build nor Go code from `--sources-only` needs a run.

Some shapes of code that take memory from the heap and some that do not, counted by
the Go runtime for one round of a loop with Go 1.27.5 on Linux x86-64:

| In a round | debug | release |
| - | -: | -: |
| a call of a known function; of a Go function such as `math.Hypot` | 0 | 0 |
| a call of a function held in a value | 3 | 1 |
| a function that returns a closure over the contents of a buffer | 5 | 5 |
| a number behind a type that is hidden | 2 | 2 |
| a list grown to 100 elements by `++ [x]` | 16 | 15 |
| `Local.Array` of 8 or of 100,000 elements, one read | 3 | 3 |
| `Ok` of a number | 0 | 0 |
| `Err` of a text it builds | 1 | 1 |
| a write and a read of a slot that is lent | 0 | 0 |
| the claim, the loan and the release of a `Static.area` in a scope of its own | 14 | 11 |

### Value ABI (`flick/go`)

Direct Go package bindings (`foreign name from "pkg" "Sym"`) and Go package
globals are checked against the versioned value-ABI table published by
`flick/go` (`FLICK-F013` for unsupported types, `FLICK-F014` for ABI version
mismatches). Sibling `.go` files and `from inline` bindings keep the
`flickrt.Value` escape hatch for types outside the table. Rendered from the
`flick/go` backend descriptor:

<!-- value-abi:flick/go:en:start -->
**ABI:** `flick.go-ffi@0.1.0` · **Opaque fallback:** `flickrt.Value` · **Host `catch` type:** `error` (lang item `string`)

| Key | Flick | Host | Conversion | Direction | Notes |
| - | - | - | - | - | - |
| `unit` | `Unit` | `()` | `none` | `both` | No Go parameter with `arity 0`, or no Go return value (bare `error` with `catch`); a successful Flick result is `()` |
| `bool` | `Bool` | `bool` | `none` | `both` | Go `bool` primitive |
| `int` | `Int` | `int32` | `none` | `both` | Go signed 32-bit integer `int32` |
| `float` | `Float` | `float64` | `none` | `both` | Go IEEE 754 binary64 `float64` |
| `string` | `String` | `string` | `none` | `both` | Go `string` value |
| `bytes` | `Bytes` | `[]byte` | `copy` | `both` | Freshly copied Go `[]byte` slice; host mutations never alias immutable Flick `Bytes` |
| `list` | `List a` | `[]T` | `copy` | `both` | Freshly copied Go slice `[]T` with recursive element conversion; host mutations never alias Flick `List` |
| `option` | `Option a` | `*T or (T, bool)` | `copy` | `both` | Go pointer `*T` when `nil` unambiguously represents `None` (parameters, slice elements, and `nullable` returns); presence flag `(T, bool)` / `struct{ Val T; Ok bool }` for comma-ok returns, nested `Option`, and opaque payloads; trailing `error` maps via `catch` and `Async` passes a leading `context.Context` cancelled on interruption |
| `range` | `Range u UInt8` | `[]byte` | `view` | `in` | The bytes in place, to read until the call returns; the slice has no room after them, so an append copies |
| `writer` | `Writer u UInt8` | `[]byte` | `view` | `in` | The bytes in place, to read and write until the call returns; a call whose writer shares bytes with another range fails before it starts |
| `lease` | `Lease t m n UInt8` | `[]byte or []byte, func()` | `view` | `in` | The whole slot in place: until the call returns with `retention call`; with `owned i` also the function that returns the slot, which Go keeps until it calls it |

Records and user-defined ADTs have no stable layout and are not in this table; direct bindings refuse them unless wrapped in an opaque nominal handle.
<!-- value-abi:flick/go:en:end -->

<span id="portable-ir-0200"></span>

## Portable IR

IR 0.21 adds `Storage` expressions. `Region` begins a fresh local-state region and
`RegionParam` binds the region of a helper at function entry. `Alloc` evaluates
initializers in written order and returns a fresh handle. `Load` reads its current
slot and `Store` evaluates its receiver before the new value and returns Unit.
The handle type retains its owner, region and plain, mutable or atomic slot modes.
JS and Go implement local and owner-confined storage with private objects.
Transfer, callback loans and ordered atomic instructions carry separate backend
capabilities. A backend must advertise the required capabilities before generation.

IR 0.22 adds `AtOnce`: local code of a pure or Sync context that raises or
handles typed errors. It never suspends and leaves no error unhandled, so a
backend runs its one operand to completion in place: the JS runtime drives it
with `runIn`, Go and the VM evaluate it directly.

IR 0.23 adds the operations of local arrays. `ArrayMake` takes a length and
a value and puts the value in every slot, `ArrayFromList` copies a list,
`ArrayLength` reads the length, `ArrayLoad` reads a slot, `ArrayStore`
replaces one and returns Unit, and `ArrayToList` copies the slots into a
list. Each evaluates its operands once, in order, and takes an index its
caller checked: `Local.Array` binds them as `foreign` functions of the
reserved module `flick:storage` and fails with `IndexError` before an index
outside the array reaches one. JS keeps a JavaScript array and the VM a list
in a cell. Go keeps a slice of the elements' own type for numbers of a fixed
width and `Bool`, such as `[]uint8`, and a `[]Value` for any other.

JS cannot tell the element types apart at run time, so in release the worker
`name$n` of a function that makes arrays of one of its type parameters takes
one argument more, the typed array for it: `make$2(n, 0, Uint8Array)`. A
caller of any type passes on its own, and a call without the argument, as
through the curried function, makes an ordinary array.

A release build reads and writes at the call itself: a full call of
`Local.Array.{length, get, get_option, set, try_set}` or of
`BufferPool.{read, write}` becomes the check of the index and the access
`a[i]`, and only an index outside the array reaches the function, which fails
as in a debug build. So each access sees the one kind of array its own code
works on: a program with six kinds reads an element in about 1 ns, where the
shared functions took 7 to 15. A function marked `@optimize(size)` keeps the
calls, and so does an access written as a pipe.

A module the host adds to every program as a
built-in is marked `builtin`: of its items, only those the program runs
count toward the program's required capabilities. Once a module the program
runs refers to it, its top-level values that are not functions, its
destructuring bindings and its instances count; a function counts only when
one of those, or code of the program's own modules, refers to it. Since IR
0.33 the count is per item: before, every item of a reached built-in counted.

IR 0.24 records the owning package on each `LangItem` (`package: Option<String>`),
so backends and hosts identify optional official-package roles per project without
assuming every official package is always loaded.

IR 0.25 adds `Dict::Lambda` and `Dict::Apply` to represent quantified constraint dictionary constructors and their applications.

IR 0.28 adds the optional `inline` of `ItemKind::Value`: the `@inline` hint of
the function, `prefer`, `always` or `never`, kept by every copy specialization
makes of it. A value without a hint omits the field. A backend may ignore it.

IR 0.29 adds `Pat::As` for as-patterns (`p as x`).

IR 0.30 adds the optional contravariant `param` lift on `Lift::Stage` so
higher-order functions with unified pure/empty-row arrows adapt callback
parameters across `Pure` and `Runtime` stages, and pairs with portable
pure-stage specialization (`pure_effects`) so effect-polymorphic helpers called
with pure callbacks execute as direct `Stage::Pure` calls with zero runtime
overhead.

IR 0.35 adds `Exports.no_alloc`: the `@no_alloc` functions of a module, each with
the span of its attribute. A condition after `when` is already decided, so a
backend reads no environment tags here. A program that runs such a function
requires the capability `memory.no-alloc`. A backend that advertises it has to
confirm the code it generates or refuse the build with `FLICK-T145`.

IR 0.37 adds two shapes of a value at a foreign call. `Shape::Bytes` is a `Bytes`
the backend copies to the host's own form and back. `Shape::Lent` is a `Range` or
a `Writer` of bytes that the host reads or writes in place until the call returns;
`writes` tells the two apart. Both appear only at functions of a host outside the
runtime, except that a loan to the runtime itself is `Lent` too: such a call needs
no runtime, so it gives its result and no effect.

IR 0.38 adds `Handled.record`: the operations of the handler are the fields of a
record, as `provide S impl` gives them. They are `tail` arms that run with the
evidence of the handler, and what one raises is raised where the program calls it.
Without the flag it is raised where the handler is, and no `try` in the body sees it.

The optional `optimize` field of `ItemKind::Value` carries a function's
[optimization goal](../syntax/#optimization-goals). JS, Go and the VM use
it in the shared optimizer. Direct Wasm runs simplification and inlining
for `speed` and `size` functions before layout specialization. Required
lowering and ownership checks still apply to `none` functions. Go release
builds also mark those functions with `//go:noinline`.

Every backend component receives a versioned `flick_ir::Program` (`ir_version = "0.38.0"`),
checked against the `ir` version range (`[0.38.0, 0.39.0)`) in its descriptor.
The program holds the project's modules and the built-in modules they reach
(transitively through imports, IR references, entry runners, test roots,
`Program.lang` owners, and root handlers for reached services), and every
built-in module under `--declarations`.
Alongside values, stages, dictionaries, lang items, host-named exports
(`Module.exports.host`), inline foreign preambles and
bindings (`Module.preambles`, `Binding::Inline`), backend-declared foreign
adapter words and contract metadata (`Foreign.adapter.{words, owned, callbacks, retention}`), and fixed-width numeric types
(`Int8`, `Int16`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float32`), IR `0.28.0` carries the
layout-relevant types the checker inferred so layout-aware and monomorphizing
backends can lay out values by value without calling back into the checker:

| IR structure | Type information carried |
| - | - |
| `IrType` (`TypeRef`) | named type applied to arguments (`Named`), type variable (`Var`), higher-kinded application (`App`), staged function (`Fun`), tuple (`Tuple`), closed or open record row (`Record`), higher-rank scheme (`Forall`), and packed-module existential (`Exists`); effect, service and region rows are omitted |
| `Module.types` (`TypeDecl`) | each data type, `type error` and `opaque type alias` declared in the module, its layout type parameters, and each `ConstructorDecl`'s `type_params`, `existentials`, dictionary `constraints`, `fields`, `record` labels (for record-over-constructor declarations) and GADT `result_args` |
| `Constructor` | constructor `fields` (declared on `ItemKind::Constructor`, instantiated at `ExprKind::Con`) and instantiation `type_args`, alongside `dicts` and `rep` |
| Binders and expressions | `Expr.ty`, `Param.{ty, binder_types}`, `ItemKind::Value.{type_params, dict_constraints, ty}`, `ItemKind::Destructure.binder_types`, `Stmt::Let.binder_types`, `Stmt::Var.ty`, `Stmt::Fun.{type_params, dict_constraints, ty}`, `Arm.binder_types`, `Each.binder_types` and `Foreign.{type_params, ty}` |
| Polymorphic uses | `type_args` on `ExprKind::Global`, `ExprKind::Method` and `ExprKind::Con`, next to `ExprKind::Dicts` |
| Record spread | `ExprKind::RecordOverlay(left, right)` evaluates both operands once, left to right, and combines their fields with right precedence |

In memory, types are shared behind `Arc<IrType>` (`TypeRef`). On the CBOR and
JSON wire (`flick build --emit-ir`), `Program` deduplicates distinct `IrType`
nodes into a top-level `types` pool referenced by integer index so repeated
types do not duplicate the IR.

After any IR transform — including portable optimization passes and `ir` plugin
hooks — `flick_ir::validate` checks that every `IrType` is well formed, that
type arguments match the parameters of their declaration, and that type
annotations used for layout agree with the terms they describe (constructor
operands, binders, calls and results). Backends and transforms may still use an
erased representation where optional annotations are omitted (`None` or empty
lists) and the erased path stays valid. The official `flick/js` backend ignores the new compound type fields beyond bare
type-constructor names; `flick/go` reads `Ordering`, concrete `List`, concrete tuple, compound `Option T`, closed record,
closed ADT / concrete `Result`, recursive closed ADT, and concrete function types together with `Module.types` declarations to
choose unboxed Go layouts without calling back into the checker.

## Shared data layouts

Layout-aware backends (C, WebAssembly in linear memory, LLVM) share one
deterministic layout computation in `flick-backend-support/src/layout/`
(`LayoutEngine` and `compute_layout`), alongside the shared `match` decision
graph in `flick-backend-support/src/decision.rs`. Layouts are internal to
backends and stay out of the value-ABI tables; the Go backend reads field types
without using byte sizes.

### Primitive table

A backend supplies a `PrimitiveTable` giving each primitive or handle's
`PrimitiveLayout { size, align, niche }`, where `align` is a non-zero power of
two, `size` is a multiple of `align`, and an optional `Niche { offset, width,
start, end }` names a contiguous range of unused unsigned integer bit patterns
(`width` in `{1, 2, 4, 8}` bytes) that valid values of the primitive never
hold:

| Entry | Role in layout computation | `target_32()` preset | `target_64()` preset |
| - | - | - | - |
| `unit` | `Unit` | size `0`, align `1`, no niche | size `0`, align `1`, no niche |
| `bool` | `Bool` (valid `0` or `1`) | size `1`, align `1`, niche `2..=255` | size `1`, align `1`, niche `2..=255` |
| `int`, `float` | 32-bit signed `Int`, IEEE binary64 `Float` | `4/4`, `8/8`, no niche | `4/4`, `8/8`, no niche |
| `int8`, `int16`, `int64`, `uint8`, `uint16`, `uint32`, `uint64`, `float32` | fixed-width numeric types | natural width/align, no niche | natural width/align, no niche |
| `pointer` | non-null pointer (`List`, opaque nominal handles, indirected recursive fields, erased existentials, GADT dictionaries) | size `4`, align `4`, null niche `0..=0` | size `8`, align `8`, null niche `0..=0` |
| `closure` | function values (`IrType::Fun`, higher-rank `Forall`) | size `8`, align `4`, null niche `0..=0` at offset `0` | size `16`, align `8`, null niche `0..=0` at offset `0` |
| `string`, `bigint`, `bytes` | runtime handles of `String`, `BigInt` and `Bytes` | size `4`, align `4`, null niche `0..=0` | size `8`, align `8`, null niche `0..=0` |

### Layout rules

Given a `Program` (its `Module.types` declarations and `Program.lang` table), a
validated `PrimitiveTable`, and a monomorphic `TypeRef`, `LayoutEngine::layout`
computes a `TypeLayout` containing `size`, `align`, remaining `niche`, and
`repr`:

- **Single-constructor types and `unboxed type`:** a data or error type with
  one active constructor has `Discriminant::None`. An `unboxed type` has the
  exact size, alignment and niche of its single field.
- **Multi-constructor types, `untagged type` and literal enums:** `untagged
  type` (`Rep::Typeof`) and literal enums (`Rep::Literal`) are JS forms;
  layout-aware backends give their constructors discriminants so constructors
  remain distinguishable. Payload-free constructors carry no fields and are
  encoded as discriminant values only (`Ordering` is 1 byte with tags `0`, `1`,
  `2` and remaining niche `3..=255`).
- **Niche encoding:** when a multi-constructor type has one constructor with
  non-zero payload size and that payload exposes a `Niche` with enough free bit
  patterns for all remaining (zero-payload) constructors, the discriminant is
  `Discriminant::Niche`: for example, `Option (List Int)` uses the null niche
  of the `List` pointer (`None = 0`, `Some = non-null pointer`, size `4` on
  32-bit and `8` on 64-bit), and `Option Bool` uses `2` in the `Bool` byte with
  remaining niche `3..=255`. Otherwise the type uses an explicit minimal-width
  unsigned tag (`1`, `2`, `4` or `8` bytes) at offset `0`, exposing unused tag
  values above the constructor count as a niche for enclosing enums.
- **Records and tuples:** closed records return fields in canonical
  `Record.labels` UTF-16 order and tuples return items in positional order.
  Physical byte offsets are packed deterministically by descending alignment,
  descending size, and canonical index (filling earlier alignment gaps) to
  reduce padding, since field order in memory is not observable.
- **Finite indirection analysis:** pointer indirection is decided before
  recursively expanding layouts. First, a finite declaration-level pass finds
  strongly connected components of type declarations and marks fields with
  growing recursive instantiations (such as `Nest (Nested (List a))` in
  `type Nested a = Flat a | Nest (Nested (List a))`) as `FieldStorage::Pointer`,
  leaving non-growing fields like `Flat a` by value. Second, Tarjan's strongly
  connected components over the remaining finite graph of instantiated by-value
  nominal types mark cycle-forming constructor fields (including mutual
  recursion across modules) as `FieldStorage::Pointer`. Every recursive type
  gets a finite size, non-recursive types get no unnecessary pointers, and the
  result is deterministic across module and query order.

## Polymorphic specialization and boxed fallback

Layout-aware backends also share a deterministic whole-program specialization
pass in `flick-backend-support/src/specialize/` (`specialize`,
`SpecializeConfig`, `SpecializedProgram`), built on typed `flick_ir::Program`
and `LayoutEngine`. Official `flick/js` and `flick/go` backends do not run this
pass yet.

### Monomorphization and zero-boxing paths

Starting from entry roots, `specialize` monomorphizes reachable polymorphic
functions, constructors, and class instances for each concrete type
instantiation and records their `TypeLayout`s in `SpecializedProgram.layouts`.
Specialized code never allocates boxed cells (`Box` / `Unbox` coercions are
emitted only at boundaries with fallback code, polymorphic foreign bindings,
runtime dictionaries, or existential/GADT payloads). Closed records read and
update fields by concrete layout index and byte offset (`FieldOffset` /
`UpdateOffset`), including open-row functions specialized to a concrete closed
row.

### Statically classified fallback forms

Before instantiation begins, a whole-program static pass classifies definitions
that cannot be monomorphized per type argument and compiles each once over
uniform boxed cells (`DefMode::Fallback(FallbackReason)`):

| Fallback form | `FallbackReason` | Runtime boundary representation |
| - | - | - |
| Polymorphic recursion against a `forall` signature (type-argument growth along a call-graph SCC cycle) | `PolymorphicRecursion` | Arguments boxed on entry, result unboxed on exit; never relies on hitting a budget |
| Higher-rank callbacks (`IrType::Forall` with quantified type variables in parameter position) | `HigherRankCallback` | Callback compiled over uniform boxed cells; caller boxes arguments and unboxes results |
| Packed modules (`Prelude.Module`) and existentials (`IrType::Exists`) | `PackedOrExistential` | Abstract/existential fields stored in boxed cells across `pack`/`unpack` |
| GADT constructors holding class dictionaries or existential type variables | `GadtDictionary` | Existential fields stored boxed alongside trailing runtime dictionary pointers |
| Polymorphic `foreign` bindings | `PolymorphicForeign` | Single uniform boxed-cell foreign entry; specialized callers box arguments and unbox results |
| Open-row records whose row tail remains polymorphic across a fallback boundary | `OpenRowPolymorphic` | Boxed label-indexed record accessed via `FieldByLabel` / `UpdateByLabel` |

### Dictionaries, budgets and determinism

- **Dictionary preservation and precedence:** checked dictionary arguments and
  their lexical precedence are preserved. A `Method` call becomes a direct call
  (`CallDirect`) **only** when exact dictionary evidence is statically known
  (`Dict::Instance` with all static context arguments, including superclass
  chains). Dynamic `given` dictionaries, packed-module `Dict::Opened`
  dictionaries, GADT `Dict::Field` dictionaries, named `Dict::Value`
  dictionaries, and instances with dynamic context arguments remain runtime
  dictionaries (`MethodCall`), preserving packed-module precedence over global
  instances and keeping distinct local dictionaries separate at the same
  concrete types.
- **Budgets and build report:** `SpecializeConfig` enforces explicit
  `max_instances` and optional `max_output_bytes` limits, returning
  `SpecializeError::BudgetExceeded` naming the offending `(module, name)`
  definition when pathological non-recursive or exponential instantiation
  exceeds the budget. `SpecializeStats` reports specialized instances, fallback
  definitions, polymorphic foreigns, `Box`/`Unbox` counts, direct vs. runtime
  dictionary calls, offset vs. label field reads, per-definition instance
  counts, and estimated output bytes.
- **Determinism:** all maps, sets, worklist roots, layouts, and mangled
  `SymbolId`s use ordered `BTreeMap`/`BTreeSet` structures and deterministic
  FNV-1a hashing, producing identical output across repeated runs and module
  orderings.
- **Layout-to-memory bridge and fixture verification:** `flick-backend-support/src/layout/memory.rs`
  derives shared memory-IR `ValueRep` and `CellLayout` descriptors from computed
  `TypeLayout`s for `perceus::lower_specialized` / `lower_roots_specialized`
  (see [Phase M: memory without GC](../../spec/05-errors-and-concurrency/#phase-m-memory-without-gc)),
  and the `test/literal` WebAssembly fixture backend exercises whole-program
  `layout-specialize` end-to-end across layouts, zero-boxing paths, fallback
  forms, budget diagnostics, and cross-target parity with JS and Go.

## Checked moves, loans and storage exclusivity

Release lowering carries three validated, target-independent ownership facts
(`flick-ir/src/ownership.rs`, `flick-backend-support/src/ownership/`) across
`.iface` summaries (`Summary.ownership`), specialization (`SpecializedDef.ownership`),
portable IR (`Exported.ownership`, `Exports.ownership_evidence`), and VM memory
IR (`Program.op_ownership`):

- **Non-duplicable moves (`NonDuplicableMove`):** preserves move semantics for
  checked non-duplicable handles through polymorphic helpers without introducing
  a runtime ownership box; never authorizes destructive writes by itself.
- **Exclusive writable allocations (`ExclusiveAllocation`):** proves that a
  specific record, subobject path, or private `let mut` loop scratch slot is
  unaliased and dead after update. Any retained slice, captured closure or
  pending cleanup, unknown callback, retaining foreign call, or live old version
  invalidates exclusivity and keeps ordinary persistent value semantics.
- **Bounded read-only loans (`ReadOnlyLoan`):** permits bounded field reads
  (including `borrow_read`) even when the parent is shared, without authorizing
  writes.

Each backend consumes only validated claims and preserves exact source
evaluation order, exceptions, cleanup, and ABI rules:

- **JS and Go (release):** proven-exclusive closed record updates mutate the
  dead local in place (spilling multi-field right-hand sides before the first
  write) instead of allocating a shallow copy or struct copy; unescaped private
  aggregate `let mut` scratch slots across loops scalarize into per-field local
  variables and materialize the destination record once on return. Shared twins
  keep persistent copies with zero writes to shared storage.
- **Direct Wasm:** consumes preserved `OwnershipSummary` facts alongside its
  Perceus `OwnershipPlan` so bounded read-only loan projections borrow without
  retaining the parent and eligible record updates reuse cells in place.
- **VM (Reference and Engine):** lowers proven-exclusive closed record updates
  into explicit field reads and `Operation::Record` paired with validated
  `op_ownership` evidence so FBIP emits `DropReuse` + `ReuseRecord` frame cell
  reuse, while shared twins stay on persistent `Operation::Update`.

Corrupt or stale claims fail closed in `.iface` import, IR validation, Wasm
codegen, and VM validation before enabling destructive reuse. Changing a
helper's retention signature changes `Summary.ownership` and its `.iface`
fingerprint, invalidating cached downstream builds. A backend may decline an
optional optimization and keep persistent storage, whereas a mandatory
`ownership.*` capability that a backend does not support fails capability
preflight (`P012`).

## Official component delivery (CLI and browser)

Both the CLI and the browser playground execute the same pinned `flick/js`
WebAssembly component (`backends/js/package/component.wasm`, pinned by
`backends/js/package/backend.json`) over the `flick:backend@0.1.0` WIT world:

- **Minimal import surface:** the official JS component imports only
  `flick:backend/inputs@0.1.0#read` and `flick:backend/spans@0.1.0`, which says
  what it works on (no WASI, filesystem, clock, network, or process imports).
  External hosts — native Wasmtime embedders or browser Web
  Workers — verify the component's SHA-256 against its pin before compiling,
  reject any other import, and instantiate a fresh guest
  instance per call so mutable linear memory never persists across calls.
- **Browser host architecture:** the playground frontend (`flick-wasm`) builds
  and type-checks in memory without statically linking `flick-backend-js`. On
  emit, `prepare_emit` constructs the `BuildRequest` (CBOR `Program`,
  `flick.javascript@0.2.0` projections, sources, and content-addressed input
  manifest) and dispatches it to a dedicated isolated Web Worker
  (`backend.worker.ts`) that lazily fetches and verifies `component.wasm`.
  `finish_emit` validates the returned `BuildResult` via
  `flick_backend::validate_result`, preserves shared `.d.ts` files and
  `FLICK-F004` diagnostics, and maps guest diagnostics back to UTF-16 editor
  positions. Any digest mismatch or undeclared input read is refused explicitly
  with no silent fallback.
- **Stage attribution:** running `flick build --timings` (or
  `--timings --diagnostics json`) attributes backend component initialization,
  request preparation and CBOR/input byte sizes (`program_bytes`,
  `inputs_bytes`), host validation, `check-target`, first generation,
  determinism replay, external tool steps, atomic publication, and residual
  overhead separately.
