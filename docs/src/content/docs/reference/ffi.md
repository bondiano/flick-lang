---
title: "Foreign functions"
---

A `foreign` declaration binds a JS function to a Flick signature (see [TypeScript generation and the FFI boundary](../../spec/06-typescript-and-ffi/)). The
signature is the contract: without a mode word it tells how the call runs,
`pure` and `effect` say it, and metadata lines below the declaration adapt
the call.

```flick
# import File exposing (Path)
# import JsError as FsError
# import JsError
# type alias FsError = JsError.JsError
#
hypot : Float -> Float -> Float
foreign pure hypot from global "Math.hypot"
  arity 2

now_millis : Unit ->{IO} Float
foreign now_millis from global "Date.now"
  arity 0

read_text : Path ->{Async; FsError} String
foreign read_text from "./fs.js" "readText"
  arity 1
  catch FsError.from_js
  cancel signal
```

## Modes

| Mode | The call |
| - | - |
| `pure` | a direct JS call: trusted to be pure, also at module load |
| none, a row without `Async` | runs when the runtime stage runs; a throw is a defect |
| none, a row with `Async` | the JS result is a promise, created when the call runs, not when a `task` is built; a rejection is a defect, and the innermost owner waits for the promise to settle even after an interruption |
| `effect` | the JS factory is called when the call runs (`Effect.suspend`), and its `Effect` runs in the current fiber |

`foreign sync` and `foreign async` are the words of before: `FLICK-F001`,
whose fix removes the word and gives a promise's row its `Async`.

## Grouped foreign blocks

Multiple bindings from the same host module or global namespace can share one
source, optional default mode (`pure` or `effect`), and shared metadata lines
inside a grouped `foreign` block:

```flick
# import JsError exposing (JsError)
#
foreign from "./compiler.ts"
  catch JsError.from_js
  cancel signal
{
  /// Checks Flick source and returns diagnostics.
  check : String ->{Async; JsError} List String "check"
    arity 1
  compile : String -> String ->{Async; JsError} String
    arity 2
  pure version : Unit -> String "getVersion"
    no catch
    no cancel
    arity 0
}

foreign pure from global "Math"
  retention call
{
  sin : Float -> Float
  cos : Float -> Float "cos"
}
```

- **Host symbol name:** each entry writes `name : Type ["hostSymbol"]`. When
  `"hostSymbol"` is omitted, the host export name defaults to `name`. With
  `from global "Prefix"`, each entry resolves to `"Prefix.<hostSymbol>"` (or
  `"<hostSymbol>"` when the prefix is `""`). Grouped blocks cannot use
  `from inline` (`FLICK-S005`).
- **Mode and metadata merging:** a per-entry `pure` or `effect` overrides the
  block mode. Single-valued words (`catch`, `retention`, `arity`, `reviewed`,
  and non-repeatable backend adapter words such as `cancel`, `this`,
  `variadic`) inherit from the block and can be overridden on an entry or
  removed with `no <word>` (for example `no catch`, `no cancel`). Multi-valued
  and repeatable words (`optional`, `owned`, `passes`, `pointer`, `keep`,
  `release`) merge block and entry lines. Duplicate single-valued words within
  the block header itself or within one entry still report `FLICK-F001`.
- **Diagnostics, docs, and tooling:** every entry runs through the exact same
  FFI checking, value-ABI (`FLICK-F013`/`FLICK-F014`), ownership/retention
  (`FLICK-F002`), and `flick ffi check` (`reviewed`) pipeline as standalone
  declarations. Incompatible inherited metadata (such as `cancel signal` on a
  non-`Async` entry or `catch` on a `pure` entry) reports `FLICK-F001` on the
  entry with a related note on the shared header line. Leading `///` doc
  comments and `@` attributes on individual entries are preserved in hover,
  `flick doc`, and `.iface`.

## Specializing foreign functions

When two exports of the same host module share their metadata, name the
second export on an indented line under the general binding. The compiler
derives its signature using the [specialization rules](../syntax/#effect-specialization).

```flick
# import SynchronizedRef exposing (SynchronizedRef)
#
update : (a ->{r; e} a)^c -> SynchronizedRef a ->{Async | r; e} Unit
foreign effect update from "./ref.js" "updateEffect"
  arity 1
  retention call
  @specialize pure "update"
```

With a pure callback, the call goes to `update` in `./ref.js`. The update
itself still needs `Async`. Both exports use `arity 1` and `retention call`.
For a callback that can fail without requiring services, the corresponding
form is `@specialize sync "name"`. A `reviewed` entry covers one host
symbol. Give each reviewed export its own declaration and fingerprint.

If the variant has a different contract or the general implementation is in
Flick, write a separate `foreign` declaration. For instance, you can give
`apply` from the [example](../syntax/#effect-specialization) a host binding
of arity 2. The compiler infers `(a -> b) -> a -> b`.

```flick
# apply : (a ->{r; e} b) -> a ->{r; e} b
# let apply f x = f x
#
@specialize pure
foreign pure apply from "./callbacks.js" "applyPure"
  arity 2
  retention call
```

## Inline foreign code

Small host adapters can live directly inside a `.fl` module without a separate
companion file. Use `from inline` with any non-interpolated string literal
(`"..."`, multi-line `"""..."""`, or raw `r#"..."#`) for a single binding, and
`foreign module inline` for top-level declarations shared across the module's
inline bindings:

```flick
foreign module inline """
  const SCALE = 2;
  function scaled(x) {
    return x * SCALE;
  }
  """

cos : Float -> Float
foreign pure cos from inline "(d) => Math.cos(d)"

double_it : Float -> Float
foreign pure double_it from inline """
  (d) => scaled(d)
  """
```

The compiler core treats inline text as opaque and carries it with its exact
source span in IR and `BuildRequest.inline-foreign`. `flick fmt` preserves
inline string literals byte for byte. Each backend validates and places inline
code according to its target language:

- **`flick/js`**: emits each `foreign module inline` preamble at module top
  level and each `from inline` binding as a module-level constant wrapped by
  the binding's normal adapters and boundary copies.
- **`flick/go`**: hoists and deduplicates `import` declarations from `foreign
  module inline` preambles, places preamble declarations at package scope, and
  invokes `from inline` expressions with the Go foreign calling convention
  (`func(fb *flickrt.Fiber, a0 flickrt.Value) flickrt.Value`, or
  `func(ctx flickrt.Context, ...)` for `Async`).

Syntax errors discovered by the backend inside an inline binding or module
preamble are reported as `FLICK-F011` and mapped back to the exact line and
span inside the `.fl` string literal.

## Metadata

Metadata lines below a `foreign` declaration split into **core contract words**
owned by the compiler on every backend and **backend-declared adapter words**
contributed by the active package backend's descriptor.

### Core contract metadata

| Metadata | Meaning |
| - | - |
| `arity n` | `n` positional foreign arguments, adapting `n` stages; `arity 0` takes the `()` of a first `Unit` parameter and calls the host without arguments, after evaluating that argument |
| `catch f` | a throw, panic, rejection, or trailing Go `error` becomes the typed error `f value`, where `f` takes the backend's host `catch` type (`JsValue -> E` on `flick/js`, `String -> E` on `flick/go`) and `E` is in the error row; `E` may hold no capability of a scope (`FLICK-F003`) |
| `retention call` / `retention owner` | what the host keeps of an argument that may hold a scope's capabilities: nothing past the call, or until the owner of the region closes |
| `nullable` | the result is `Option a`: `null` and `undefined` (or host absent values) become `None` |
| `optional i` | argument `i` (from 0) is `Option a`: `None` is passed as absent (`undefined` on JS) |
| `reviewed "<pkg>@<ver> sha256:…"` | the binding was checked against that declaration of a package export; `flick ffi check` compares it with the installed one |
| `owned i` | argument `i` (from 0) transfers ownership to the foreign call; without it `retention call` [lends the argument](../ownership/#foreign-ownership-contracts-ffi), and the caller owns it after the call |
| `passes r` | the binding takes no runtime step of its own beyond calling its arguments at the service row `r`, so a `mut` block of a pure function may call it with local callbacks; trusted, for a binding with no Flick body (a Flick body shows it) |

### Backend-declared adapter words and type-form attributes

Target-specific adapter words and type-form attributes are declared by each
backend in its WIT descriptor (`descriptor.foreign-adapters` and
`descriptor.type-form-attributes`), not hardcoded in the compiler core.
Unknown metadata words for the active backend report `FLICK-S011`, unknown or
other-backend type-form attributes report `FLICK-S014`, and editor completion
and hover offer only core contract words plus the active package backend's
declared adapter words. Each backend validates its own adapter words against
the binding in `check-target` (during both `flick check` / IDE analysis and
`flick build`) and reports misuse at the metadata line's exact span.

| Backend | Declared adapter words | Declared type-form attribute |
| - | - | - |
| `flick/js` | `this` (first argument is JS receiver `target.call(a0, a1, …)`), `cancel signal` (for `Async`: passes an `AbortSignal` last and aborts on interruption while the owner waits), `variadic` (last argument is `List a`, spread into the call) | [`@ts`](../codegen/#the-form-of-a-type) |
| `flick/go` | `this` (receiver for `flickrt.CallMethod`), `cancel context` (and `cancel signal` for portable bindings; receives cancellation on `flickrt.Context` for `Async`), `variadic` (spreads last `List a` argument) | `@go` |
| `flick/vm` | `pointer <param>` (passes a `@c "struct"` parameter as a `const T *` for the call), `pointer mut <param>` (as a `T *` to a copy C may change, which the binding returns), `keep <param>` and `release <param>` (C keeps a `FuncRef` parameter after the call until a binding releases it); see [the vm target](#the-vm-target) | `@c` (`@c "struct"`, `@c "pointer"`, `@c from "<lib>" "<free>"`, `@c none`) |
| Custom backends | Any non-colliding words declared in `descriptor.foreign-adapters` (flags, keyword choices, parameter indices, integers, strings, or words; repeatable or once). A word may have several forms with different numbers of arguments, and a metadata line takes the form with as many arguments as it has | Any non-colliding attributes declared in `descriptor.type-form-attributes` |

A metadata line that does not fit the signature, the mode, or the active
backend's adapter rules is `FLICK-F001`.
A result of type `Unit` is `()` whatever JS returns. A parameter whose type
may hold a scope's capabilities — a region, as in `File s`, or a capture
qualifier `^c` — needs a `retention` line (`FLICK-F002`): without one the
compiler cannot know how long JS keeps it. A bare callback type keeps
nothing live, so a closure that uses a scoped value is refused where it is
passed (`FLICK-G002`).

`retention call` promises that JS keeps nothing the result does not show.
A foreign type whose values keep a callback past the call, as a codec keeps
the default of a field, shows it with `@stores` before its declaration: it is
then [data with hidden storage](../regions/), and a result of that type holds
what the arguments before it reach.

Use `catch JsError.from_js` to turn a JS exception or promise rejection
into a typed `JsError`. It stores only a string description of the thrown
value in `message`, for example `name: message` for a JS `Error`.

## Callbacks

A Flick function passed to JS is adapted to the JS arity of its type:
`(a -> b -> c)` arrives as `(a, b) => c`. Only an argument of the binding is adapted: a function
inside a record, a list or an `Option` arrives curried, as Flick holds it. There are four families:

| Family | JS gets | Runs |
| - | - | - |
| pure | `(a, b) => c` | directly, on each call |
| Effect | `(a) => Effect<b, E, R>` for a runtime callback | when the receiving Effect code runs it, in its fiber and environment |
| Promise | `Js.promise_callback f`: `(a) => Promise<b>` | as a child of the scope where it was made, with the services there; calls after that scope began to close are rejected, and the scope waits for running calls |
| scoped event | `Events.listen owner policy supervisor handler` | each call queues an event; one worker, a child of `owner`, runs the handler task by task |

A pure Flick callback that a std combinator receives is passed at its JS
arity in release output when the callback argument is a pure-stage lambda of
the callback's arity (not computing between stages): `List.map` calls `f` as
`(a) => b`, `List.fold_left` as `(a, b) => a`. A variable, partial
application, stage-computing lambda, or callback that escapes (kept in data,
returned, or passed on) keeps the curried form of its type.

`Events.attach listener add remove` registers a listener and, when the
owner of its region begins to close, ignores later events at once and calls
`remove` with the very function `add` got; then the worker ends and the
resources are released. An interruption waits until `add` is done, so nothing
stays registered without its removal. An event that finds the queue full
(`Events.queue capacity`) is dropped and reported to the supervisor, as is
every failure of the handler. The handler never runs inside the event
source's call.

### Functions without captures and trampolines

A host without closures, such as C or core WebAssembly, takes a function
pointer, usually with a `void*` argument for its data. A backend for such a
host adapts a Flick callback with a trampoline. Its adapter words
`callback i data j` mark argument `i` as the function pointer and argument
`j` as its environment, and the backend generates the trampoline
`(void* env, args…)` that calls the closure. The `retention` line says how
long the environment lives: `retention call` keeps it for the call;
`retention owner` keeps it until the owner of the region closes, then
releases it. The backend receives the words, the host arity of each callback
and the retention through the IR (`Adapter.words`, `Adapter.callbacks`,
`Adapter.retention`).

Some functions take no data argument: `qsort`, a `dlsym` result, a JIT entry
point. For them, `FuncRef (a -> b)` is a function without captures. Where a
`FuncRef` is expected, the value is checked against `a -> b`, and it must be
the name of a top-level function that takes no class dictionary at its type,
or a lambda, section or application hole that uses no local and no class
dictionary of the code around it: `(+ 1)` and `(_1 * _1)` are closed,
`(+ by)` captures `by`. A captured local, a partial application, a local function, a class
method or a constrained function is `FLICK-F015` at its span. A value that
is a `FuncRef` already passes on as it is, and `FuncRef.fun r` calls one:

```flick
compare_ints : Int -> Int -> Int
let compare_ints = (-)

sort_with : FuncRef (Int -> Int -> Int) -> List Int ->{IO} List Int
foreign sort_with from "./sort.mjs" "sortWith"

ascending : List Int ->{IO} List Int
let ascending = sort_with compare_ints _

descending : List Int ->{IO} List Int
let descending = sort_with (fun a b -> b - a) _
```

On JS and Go a `FuncRef` is the function itself, adapted to the host's arity
as a callback is: `sortWith` gets `(a, b) => …`. A C or wasm backend maps it
to a plain function pointer or a wasm `funcref`.

## Value ABI

Each backend component may publish a versioned value-ABI table in its WIT
descriptor (`descriptor.value-abi`), keyed by built-in lang item, structural
type constructor (`tuple`, `function`) and elements a host reaches in place
(`range`, `writer`, `lease`). Each entry names the Flick type, host
type, conversion (`none`, `copy`, or `view`), and permitted direction (`in`,
`out`, or `both`), alongside the backend's opaque fallback type and host
`catch` error type.

During type checking, every direct `foreign` declaration and selected `@native`
override is validated against the active backend's table:

- Opaque nominal types (`type Handle`) and opaque aliases pass through the
  backend's opaque fallback without requiring a table entry.
- A parameter, callback argument, or return type outside the table (or used in
  an unsupported direction) fails with `FLICK-F013` and surfaces the backend's
  own refusal reason at the binding span.
- Records and user-defined ADTs have no stable layout across backends and stay
  outside the value-ABI table.
- A package may declare `[package.abi]` in `flick.toml`, and `BuildRequest.foreign`
  carries the active ABI identifier and version; any mismatch between package,
  request, and backend reports `FLICK-F014` instead of issuing a silent call.

### `flick/js` value ABI

Rendered directly from the `flick/js` backend descriptor:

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

### `flick/go` value ABI

Rendered directly from the `flick/go` backend descriptor:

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

### `flick/vm` value ABI

Rendered directly from the `flick/vm` backend descriptor:

<!-- value-abi:flick/vm:en:start -->
**ABI:** `flick.c-ffi@0.1.0` · **Opaque fallback:** `void *` · **Host `catch` type:** `const char *` (lang item `string`)

| Key | Flick | Host | Conversion | Direction | Notes |
| - | - | - | - | - | - |
| `unit` | `Unit` | `void` | `none` | `both` | No C parameter when `arity 0` (or sole `Unit` parameter of a `FuncRef`), and `void` return |
| `bool` | `Bool` | `bool (_Bool)` | `none` | `both` | C99 `_Bool` (`0` or `1`) |
| `int8` | `Int8` | `int8_t` | `none` | `both` | Signed 8-bit integer (`int8_t`) |
| `int16` | `Int16` | `int16_t` | `none` | `both` | Signed 16-bit integer (`int16_t`) |
| `int` | `Int` | `int32_t` | `none` | `both` | Signed 32-bit integer (`int32_t`) |
| `int64` | `Int64` | `int64_t` | `none` | `both` | Signed 64-bit integer (`int64_t`) |
| `uint8` | `UInt8 (Byte)` | `uint8_t` | `none` | `both` | Unsigned 8-bit integer (`uint8_t`) |
| `uint16` | `UInt16` | `uint16_t` | `none` | `both` | Unsigned 16-bit integer (`uint16_t`) |
| `uint32` | `UInt32` | `uint32_t` | `none` | `both` | Unsigned 32-bit integer (`uint32_t`) |
| `uint64` | `UInt64` | `uint64_t` | `none` | `both` | Unsigned 64-bit integer (`uint64_t`) |
| `float32` | `Float32` | `float` | `none` | `both` | IEEE 754 binary32 (`float`) |
| `float` | `Float` | `double` | `none` | `both` | IEEE 754 binary64 (`double`) |
| `string` | `String` | `const char *` | `copy` | `both` | NUL-terminated UTF-8 C string copied across the call (`optional i` / `nullable` maps `None` to `NULL`) |
| `bytes` | `Bytes` | `const uint8_t *` | `view` | `in` | Borrowed read-only byte pointer valid for the duration of the call (`optional i` passes `NULL` for `None`) |
| `func_ref` | `FuncRef (a -> b)` | `R (*)(…)` | `none` | `in` | C function pointer backed by a `libffi` trampoline bound to the owning VM OS thread |

Records and user-defined ADTs have no stable layout and are not in this table; direct C bindings refuse them unless wrapped in an opaque nominal handle or declared as a `@c "struct"` single-constructor product type.
<!-- value-abi:flick/vm:en:end -->

## JS values

`JsValue` is any JS value as foreign code gives it. `Js.snapshot` copies
supported data — primitives, plain objects, dense arrays — into an
`Unknown`, frozen, at most 64 deep and 100000 values (`Js.snapshot_with`
sets both). It reads properties through their descriptors, so a getter never
runs; a getter, a function, a cycle, an object of another prototype, a hole
in an array, a throwing proxy or a value past the limits is a
`SnapshotError` naming the path. A subtree shared by two places is copied
once.

Flick data crosses a binding outside `@flick-lang/effect-ts` and `@flick-lang/runtime` as a copy: a
`List`, tuple, record or constructed value in an argument, the result, the
value of a `Promise` or `Effect`, and what a callback is given or returns.
JS may sort the array it got in place or change an object it returned
earlier; the Flick value stays as it was. Primitives, `JsValue`, opaque types
and functions pass as they are, and a callback without data keeps its
identity. `Bytes` cross as a [`Uint8Array`](#bytes-on-javascript).

`Js.Array` exposes mutable JS arrays through effectful operations.
`Js.Array.from_list` copies a Flick list into a JS array, and
`Js.Array.to_list` copies the array back into a Flick list.

Structural records always cross the JS and Go foreign boundaries in canonical
sorted label order (JS array-index keys first in ascending numeric order, then
UTF-16 code-unit order — pure `Record.labels` order for Flick identifier
labels), regardless of how they were constructed (`{ ... }`, `{ ...r; ... }`,
`Record.extend`, `Record.merge_disjoint`, `Record.project`, `Record.remove`,
closed-record constructors, `Codec.json` / `codec` block decoding, or
`Combiner.struct` / `Reducer.struct`). Foreign code inspecting `Object.keys` on
JS or `flickrt.RecordToEntries` on Go sees `["a", "z"]` for both
`{ z = 1; a = 2 }` and `{ a = 2; z = 1 }` (this changes previous behavior where
written literal order could leak to host code). Data values, records, and
tuples have no storage identity across the boundary: callers must not rely on
reference equality (`===`) between two copies of a Flick data value, while
explicit mutable cells and foreign values retain their identity.

`Json` values and `Record.ReadonlyRecord` dictionaries follow separate ordering
rules: they preserve ECMAScript insertion/wire key order (array indices
ascending, then insertion order) through `Json.parse`, `Record.from_entries`,
and `Record.set`. Converting a structural record to `Json` with `Codec.json`
emits keys in canonical order, and decoding any JSON object key order produces
a canonical structural record; `codec` blocks keep their declared wire key
order on encoding and canonicalize the decoded structural record.

### Bytes on JavaScript

`Bytes` are immutable, so a host never gets the bytes themselves. It gets a
copy in a `Uint8Array` of its own, and what it returns is copied too: its
visible bytes alone, from a `Uint8Array`, a Node `Buffer` or a `DataView`. A
later write on either side does not reach the other. The same holds inside
lists, options, records and results, for the value of a `Promise`, and for what
a callback takes and gives. A view whose buffer was detached or cut off fails
the call, and `catch` gets the error. Nothing is converted inside a `JsValue`,
an opaque type, a type variable or a data type of your own: there the host has
an object it cannot look into.

To let a host work on bytes in place, keep them in a `Js.Buffer`: one
`ArrayBuffer` with one owner. Its bytes are lent as a slot of
[`BufferPool`](../buffers/#ranges-in-place), and a range of all of them reaches
the host as a `Uint8Array` over the memory itself:

```flick
# import Buffer.Range exposing (Writer)
# import BufferPool
# import Js.Buffer exposing (BufferError)
# import UInt8
#
randomize : Writer u UInt8 ->{mut u} Unit
foreign randomize from inline "(bytes) => { crypto.getRandomValues(bytes); }"
  retention call
  reviewed "web-crypto"

key : Unit ->{State} Js.Buffer.Buffer
let key () =
  let buffer = Js.Buffer.make 32
  ignore (Js.Buffer.borrow buffer (BufferPool.lend_writer _ 0 32 randomize))
  buffer

send : JsValue -> Js.Buffer.Buffer ->{IO} Result (BufferError, Js.Buffer.Buffer) Unit
let send = Js.Buffer.transfer
```

| What the host does | What to pass |
| - | - |
| Keeps the bytes, or needs few of them | `Bytes`, a copy |
| Reads or writes them before it returns | `Range u UInt8` or `Writer u UInt8` over a whole `Js.Buffer`, with `retention call` and `reviewed` |
| Works on them in an `Async` call, or may fail | `Js.Buffer.Buffer` with `retention call` and `reviewed`; the host gets the `ArrayBuffer` |
| Keeps the memory for good | `Js.Buffer.Buffer` with `owned i` and `reviewed` |
| Is a `Worker` or a `MessagePort` | `Js.Buffer.transfer`, or [`Js.Shared`](#cells-that-workers-share) for numbers both sides change |

- A view gives a host the whole `ArrayBuffer` under it, as `bytes.buffer`. A
  range is therefore lent only when it covers its buffer. Any other range fails
  before the call, the same in debug and in release: a part of a `Js.Buffer`, a
  range of an arena or a `Buffer.Local`, and a slot of a pool, whose arena is
  one buffer for all slots. A `Lease` of `UInt8` as a parameter is
  `FLICK-F013`.
- `Js.Buffer.copy_from buffer lease start` fills a buffer from a slot, and
  `copy_to` copies it back when the host has written to it. `copy_range` gives
  the `Bytes` of any range.
- A call whose `Writer` is lent the same buffer as another range is a defect,
  and the host function does not run. An empty range is an empty array of its
  own.
- That the host writes only to the bytes of a `Writer`, and that nothing uses
  them after the call, is what `reviewed` stands for. A host that detaches the
  memory of a loan is told on: the loan ends with a defect.
- `Js.Buffer.transfer port buffer` posts the memory without a copy, and the
  next message of the other side is the `ArrayBuffer`. When the host refuses
  the message, `Err` gives the buffer back. `Ok` says that the memory left and
  not that anyone received it: a closed port and a stopped worker take it too.
  To send a clone and keep the owner, transfer `Js.Buffer.copy buffer`.
- `Js.Buffer.adopt` takes the memory of an `ArrayBuffer`, or of a view of a
  whole one, and detaches the host's own object. It refuses a part of a buffer,
  shared memory, and memory that cannot move, as that of `WebAssembly.Memory`
  and the pool of Node's `Buffer`; the host's object then stays as it was.

### Cells that workers share

A worker has a heap of its own. `Js.Buffer.transfer` moves memory to it, and
every other value of a program stays where it is: an `atomic` field or an
`AtomicRef` has one order for the fibers of one worker, and no other worker
reaches it. `Js.Shared` has `Int` cells that several workers have at once, in a
`SharedArrayBuffer`:

```flick
# import Js.Shared exposing (SharedError)
#
// one worker counts, and any other reads the count
finished : JsValue ->{IO, State; SharedError} Int
let finished message =
  let shared = Js.Shared.adopt message
  match Js.Shared.cell shared 0 with
  | Some count -> Js.Shared.fetch_add 1 count + 1
  | None -> 0
```

- `make count` gives cells of zero, `post port shared` sends them, and `adopt`
  takes them from the message. Both sides then have the same cells. `cell`
  gives one of them by its index, or `None`.
- `load`, `store`, `swap`, `fetch_add`, `fetch_sub` and `compare_exchange` are
  one step each for all workers, and all workers see these steps in one order.
  Each is an operation of `Atomics` on 32 bits, which ECMAScript says is
  lock-free. The arithmetic wraps as that of `Int`.
- A result of `post` says that the message left, and not that anyone received
  it. A receiver that may not have the memory gets the event `messageerror`.
- Nothing waits for a cell to change. A loop over `load` holds its thread, so
  call `Effect.yield_now` between two attempts, or send a message.
- A host that does not share memory refuses: `make` ends with `SharedError`. A
  browser shares it only with a page that is isolated from other origins, which
  the headers `Cross-Origin-Opener-Policy: same-origin` and
  `Cross-Origin-Embedder-Policy: require-corp` ask for. `adopt` refuses an
  ordinary `ArrayBuffer`, as a write to it would reach nobody.
- Only `Int` cells are shared. A snapshot of an `AtomicRef` is an object of one
  heap, so send its value as a copy.

### Storage mutation, borrowing, and retention at the boundary

Ordinary immutable records always cross untrusted foreign calls as deep copies:
a host mutation of the copy cannot change the Flick original. Mutable or
atomic storage records cannot cross external foreign bindings unwrapped
(`FLICK-F002`); use one of these explicit boundary contracts instead:

- **Snapshot copy:** pass an ordinary immutable record (or read incoming
  `JsValue` through `Js.snapshot` / `Js.snapshot_with`) when the host only
  needs detached data.
- **Bounded borrow (`Local s r`):** borrow a `Local s r` view for the call
  only (`retention call` and `reviewed "<fingerprint>"`). When the signature
  declares `mut s` in its effect row (for example `Local s Counter ->{IO, mut s} Int`),
  the JS boundary passes the live reference so the host can perform its
  declared write during that synchronous call; without `mut s`, the boundary
  copies the view so host writes cannot corrupt it. External bindings cannot
  retain a `Local` with `retention owner`, transfer it with `owned i`, borrow
  it across a suspending `Async` call, or return a `Local` (`FLICK-F002`).
- **Transferred ownership (`Owned r`):** transfer an exclusive `Owned r` with
  `owned i` and `reviewed "<fingerprint>"`; the caller's binding is consumed
  (`FLICK-T106` on reuse). Call-borrowing `Owned r` via `retention call` also
  forbids `Async` (`FLICK-F002`). On direct Go (`flick.go-ffi`) and C
  (`flick.c-ffi`) value-ABI bindings that cannot uphold Flick's storage
  representation, `Local` and `Owned` are refused with `FLICK-F013`.
- **Elements in place (`Range u a`, `Writer u a`):** a foreign function that
  takes a range of a [loan](../buffers/#ranges-in-place) borrows its elements
  until it returns, and is the only host function the callback of a loan can
  call. Its row is `mut u` and no other service or error, `u` is the region of
  each range it takes, and it has `retention call` and
  `reviewed "<fingerprint>"`. Its result and its other parameters have no
  region, so nothing gives the loan back, and a callback among them has no row.
  Anything else is `FLICK-F001`. Of the official backends `flick/go` gives a
  host the bytes of [any range](#bytes-in-place), and `flick/js` those of a
  [whole `Js.Buffer`](#bytes-on-javascript); the others refuse a range with
  `FLICK-F013`.
- **Callbacks and opaque handles:** direct non-`effect` external bindings
  reject suspending `Async` callbacks (use `Js.promise_callback` or
  `foreign effect`) and reject `retention owner` on callbacks using local
  `mut s` state (`FLICK-F002`). Imported or opaque foreign handles without
  `@reviewed` + `@capability` claims are never inferred `DeepImmutable`,
  `Share`, or `Send` (`FLICK-T122`, `FLICK-T121`, `FLICK-T120`).

```flick
type alias Counter = { id : Int; mut count : Int }

bump_borrowed : Local s Counter ->{IO, mut s} Int
foreign bump_borrowed from "./host.mjs" "bumpBorrowed"
  retention call
  reviewed "./host.mjs@1.0.0"

take_counter : Owned Counter ->{IO} Int
foreign take_counter from "./host.mjs" "takeCounter"
  owned 0
  reviewed "./host.mjs@1.0.0"

attach_scoped : (Int -> Int)^c ->{Scope s} Unit
foreign effect attach_scoped from "./host.mjs" "attachScoped"
  retention owner
```

## Native overrides

A top-level function with a Flick body and paired signature may carry one or more
indented `@native` override clauses naming host implementations for specific
environments:

```flick
# import Float
#
hypot : Float -> Float -> Float
let hypot a b = Float.sqrt (a * a + b * b)
  @native "Math.hypot" when js
  @native "math.Hypot" when go
```

The binding target uses the same forms as `foreign … from` — a global shorthand
(`"Math.hypot"` or `global "Math.hypot"`), a module export
(`"./math.mjs" "hypot"`), or inline host code (`inline "(a, b) => Math.hypot(a, b)"`).
The contract (types, stages, purity vs. `Async`/runtime mode, and default arity)
comes from the function's signature, and backend-declared adapter words or
metadata lines (`this`, `cancel signal`, `variadic`, `arity`, `nullable`,
`optional`, `catch`, `retention`, `owned`) may follow indented under the
`@native` line under the rules above.

To override just the implementation for a pure callback, add `pure` after
`@native`. Both variants share one Flick signature and body.

```flick
twice : (Int ->{r; e} Int) -> Int ->{r; e} Int
let twice f x = f (f x)
  @native pure "./callbacks.js" "twicePure" when js
    arity 2
    retention call
```

On JS, `twice (+ 1) 3` uses `twicePure`. Calls with effectful callbacks,
other targets and builds with `--no-native-overrides` use the Flick body.
This is how `List.filter` and `List.filter_map` work.

The Flick body is always type-checked and defines the function's semantics. When
no `@native` clause matches the active environment (for instance on a target
without an override), the compiler lowers the Flick fallback body.

When multiple `@native` clauses match the active environment, Flick computes
implication over the finite environment tag vocabulary (backends, axes, and
hosts): the matching clause whose `when` condition implies every other matching
clause wins (for example `bun` implies `js`, `js && rt` implies `js`, and `cgo`
implies `go`). If two most-specific matching clauses neither imply one another
(or are logically equivalent), compilation fails with `FLICK-F012` naming both
lines. Unknown environment tags in a `when` condition report `FLICK-P066`.

**Trust boundary and conformance.** A `@native` binding is a promise of
observational equivalence with the Flick body (results, errors, and effects);
the compiler does not verify equivalence statically. In release builds the
optimizer treats an overridden function as opaque and never inlines or folds
away the override. Pass `--no-native-overrides` to `flick build`, `flick run`,
`flick test`, or `flick inspect` to lower the Flick fallback bodies instead of
the overrides while still validating all override conditions and metadata — this
lets test suites check conformance between overrides and fallback bodies in both
debug and release profiles.

The standard library's overrides follow the same rules. Its modules are checked
and lowered once, for all builds, so the compiler keeps each clause beside the
Flick body and selects among them again for the environment of each build: a
backend that no clause names, and every build with `--no-native-overrides`,
runs the Flick bodies.

### Native types

An opaque type's values come from a backend's bindings, so no Flick body can
make one. A `type` with constructors may say, with an indented `@native when`
line, where it is the backend's own type: there it is opaque, its values are the
backend's and its constructors are not generated; elsewhere its constructors are
its Flick representation, which the Flick bodies of its functions build and
match:

```flick
type Box a =
  | Box a
  @native when js || go

make : a -> Box a
let make x = Box x
  @native "./box.mjs" "make" when js || go

value : Box a -> a
let value = fun
  | Box x -> x
  @native "./box.mjs" "value" when js || go
```

The `@native` of a type names no binding. Only the Flick body of a definition
whose `@native` clauses hold wherever the type's does, in the type's own package,
and the definitions local to it, may name its constructors: there a clause replaces the body wherever the
type is the backend's own. Anything else that builds or matches them, a
definition without `@native`, an instance method or a `deriving` clause, is
`FLICK-F017`; a type with `@native` and no constructors is `FLICK-F016`. Where the
type is the backend's own, its values cross a binding as an opaque type's do,
without a copy, and its TypeScript declaration is a branded interface without
its constructors. With `--no-native-overrides` every build uses the
constructors and the bodies.

Typing reads a native type as the type without constructors it is where its
condition holds, on every target: its parameters are invariant, `===` does not
decide its `==`, and it has no hidden storage by default, so a module types the
same wherever it is built. A native type whose backend values retain functions
they are given, as a codec does, marks its declaration with `@stores`: typing
then gives it [hidden storage](../regions/#qualifiers) on every target, as it
does a foreign type marked `@stores`, so bare signatures read its hidden row and
values holding scoped captures cannot leave their `scope` (`FLICK-G001`). The
bodies that name its constructors stand for its bindings, and are held to what a
binding promises of the regions its values keep (G4 of the
[regions](https://github.com/bondiano/flick-lang/blob/main/docs/formal/regions.md)),
not checked for them: what a body puts in a value of the type is not bounded by
the type's qualifier.

## The go target

On the go target, a non-relative package binding such as `foreign hypot from "math" "Hypot"`
(or a qualified Go package global such as `"math.Hypot"` or `"strings.HasPrefix"`) adds the Go
package import to the generated module and emits typed Go conversions from the
[`flick/go` value ABI table](#flickgo-value-abi) automatically:

```flick
hypot : Float -> Float -> Float
foreign pure hypot from "math" "Hypot"

to_upper : String -> String
foreign pure to_upper from "strings" "ToUpper"

cut_prefix : String -> String -> Option String
foreign pure cut_prefix from "strings" "CutPrefix"
```

- **Scalars and copies:** `Int` (`int32`), `Float` (`float64`), `Bool` (`bool`), and `String`
  (`string`) pass directly in their Go types; `Bytes` (`[]byte`) and `List a` (`[]T`) are copied
  across the boundary so host mutations never alias Flick values.
- **`Option a`:** passes as a Go pointer `*T` where `nil` unambiguously represents `None`
  (parameters, slice elements, and `nullable` returns), and uses a presence flag `(T, bool)` (for
  comma-ok Go returns such as `os.LookupEnv` and `strings.CutPrefix`) or `struct{ Val T; Ok bool }`
  when `Option` is nested or wraps an opaque handle so `None`, `Some None`, and `Some (Some x)`
  never collapse.
- **Errors and cancellation:** `catch f` (with `f : String -> E`) adapts a trailing Go `error`
  return — `(T, error)`, or bare `error` when returning `Unit` — into a typed Flick failure; an
  `Async` binding passes a leading `context.Context` that is cancelled when the Flick fiber is
  interrupted while the innermost owner waits for the call to return.
- **Third-party Go modules:** packages declare external Go modules under
  `[target.go.dependencies]` in `flick.toml` (for example `"github.com/google/uuid" = "v1.6.0"`),
  and `flick/go` generates the program's `go.mod` and `go.sum` automatically (see
  [Target packages of a library](../project/#target-packages-of-a-library)).
- **Types outside the table:** direct Go package bindings reject types outside the
  `flick.go-ffi` table (`BigInt`, records, ADTs, tuples, callbacks, `Result`, `JsValue`, etc.) at
  the binding span with `FLICK-F013` and the backend's refusal reason.

A binding to a module of the program — a relative path,
`./timers.mjs` — or a `from inline` binding keeps the `flickrt.Value` escape hatch for types
outside the table. A relative path calls the Go function of the same name in `timers.go`
beside it, which the build copies into the Go module; without that file the
binding is `FLICK-P012`, naming the file to add. The file is `package main`,
which a build replaces with the package of the module, and imports
`flick.app/flickrt`. Its functions take and return
`flickrt.Value`, in the representation of the go target (see
[Code generation](../codegen/#go-target)), and take every argument of the
binding at once; the `()` of `arity 0` adds no Flick argument:

| Mode | The Go function |
| - | - |
| `pure`, `sync` | `f(fb *flickrt.Fiber, a0, a1, …)` |
| `effect` | `f(fb *flickrt.Fiber, a0, …)`: it runs in the calling fiber, and acquires into the scope around the call with `flickrt.AcquireRelease` |
| `async` | `f(ctx flickrt.Context, a0, …)` in a goroutine of its own: `ctx` is cancelled on interruption, and the innermost owner waits for the call to return before it releases resources, as it waits for a promise |

Pure calls also receive the executing fiber: context-sensitive rendering must
not retain the fiber that created a function. `flickrt.Fn` takes
`(*flickrt.Fiber, flickrt.Value)`, and `flickrt.Poly` takes
`(*flickrt.Fiber, ...flickrt.Value)`; both return `flickrt.Value`.
Pass the invocation's fiber to `flickrt.Apply(fb, f, arg)` and
`flickrt.Inst(fb, f, dictionaries...)`. `nil` is only for module initialization
or immutable schema metadata outside program execution. This hidden context
does not make a pure Flick stage effectful.

A panic is a defect unless handled by `catch`. Foreign metadata annotations
(`catch`, `this`, `optional`, `variadic`, and `callbacks`) are lowered to
`flickrt` runtime helpers (`OptVal`, `CatchForeign`, `CallMethod`, `WrapCallback`).
The Go representation of values is not a stable interface yet: a Go file follows
the compiler it is built with.

### Bytes in place

A direct binding gets the `UInt8` elements of a
[range](../buffers/#ranges-in-place) or of a leased slot as a `[]byte` over
the elements themselves, without a copy:

```flick ignore bytes in place need the Go target
# import Buffer exposing (RangeError)
# import Buffer.Range exposing (Range)
# import BufferPool exposing (Lease, Slot)
# import UInt8
#
hex : Range u UInt8 ->{mut u} String
foreign hex from "encoding/hex" "EncodeToString"
  retention call
  reviewed "go1.26"

in_hex : Slot u n UInt8 ->{mut u} Result RangeError String
let in_hex = BufferPool.lend _ 0 16 hex

send : Lease t m n UInt8 ->{IO} Unit
foreign send from "example.com/queue" "Send"
  owned 0
  retention call
  reviewed "queue@1.2.0"
```

| Parameter | What Go gets | Until when |
| - | - | - |
| `Range u UInt8` or `Writer u UInt8` with `retention call` | `[]byte` | The call returns |
| `Lease t m n UInt8` with `retention call` | `[]byte`, the whole slot | The call returns. The scope of the lease also waits for an `Async` call that was interrupted |
| `Lease t m n UInt8` with `owned i` and `retention call` | `[]byte, func()`, the whole slot and what returns it | Go calls the function |

- The slice is exactly the range and has no room after it, so an `append`
  copies. An empty range is an empty slice, not `nil`.
- Go cannot forbid a write to a `[]byte`. That the function writes only to the
  bytes of a `Writer`, and that neither it nor a goroutine it starts uses the
  bytes after the call, is what `reviewed` stands for. Nothing checks it.
- A call whose `Writer` shares an element with another range of the same call
  is a defect, and the Go function does not run.
- A slot that Go takes with `owned` leaves its scope. The close of the scope
  does not return it, any goroutine may call the function that does, and a
  second call does nothing. The Go function must also call it when it fails or
  is cancelled; after a panic nobody returns the slot. The bytes stay valid
  after the arena closed, and keep the whole block of the arena in memory.
- Only elements of type `UInt8` are bytes in place, and only as a parameter of
  their own: a range inside a list or a record, and a range or a lease in a
  result, is `FLICK-F013`. A loan has no error in its row, so its Go function
  cannot return an `error`; one that borrows a lease can.
- `Bytes` is always a copy. Pass it to Go code that keeps or changes what it
  gets: `Bytes.from_list (List.map UInt8.to_int (Range.to_list range))` no
  longer depends on the slot.

A loan costs the same for any length: 416 bytes in 9 allocations for the
callback and the range, none of them in the conversion to `[]byte`. A copy of
4 KiB is one allocation of 4096 bytes, so for a few hundred bytes a copy that
exists already is the cheaper argument.

A Go file beside the module gets a `flickrt.Value` and asks for the bytes:
`flickrt.LentBytes(loan)` for a range or a writer,
`flickrt.ApartBytes(writer, others...)` for the check of shared elements,
`flickrt.LeaseBytes(lease)` for a slot and `flickrt.LeaseRelease(lease)` to take
it from its scope.

## The vm target

On [`--target vm`](../vm/) (with the `ffi` Cargo feature, on Linux, macOS and Windows), `foreign` bindings with
`from "<library>" "<symbol>"` call native C shared libraries in-process through
`libffi` and the [`flick/vm` value ABI table](#flickvm-value-abi) (`flick.c-ffi@0.1.0`),
while `from "plugin:<id>" "<name>"` continues to bind sandboxed
[VM plugins](../plugins/#plugins-of-the-vm) (`flick.vm-plugin@0.1.0`) and
`from "host"` / `from "host:<ns>"` binds [embedded host callbacks](../vm/#host-callbacks-from-host-and-from-hostns):

```flick ignore @c is a backend-declared attribute contributed by flick/vm
@c "struct"
type Vec2 = Vec2 Float Float

@c from "./geom" "geom_ctx_free"
type GeomCtx

geom_ctx_new : Int ->{} GeomCtx
foreign geom_ctx_new from "./geom" "geom_ctx_new"

geom_ctx_take : GeomCtx ->{} Int
foreign geom_ctx_take from "./geom" "geom_ctx_take"
  owned 0

geom_scale : Vec2 -> Float -> Vec2
foreign pure geom_scale from "./geom" "geom_scale"

geom_fold : Int -> Int -> FuncRef (Int -> Int -> Int) ->{} Int
foreign geom_fold from "./geom" "geom_fold"

geom_on_resize : FuncRef (Int -> Int) ->{} Unit
foreign geom_on_resize from "./geom" "geom_on_resize"
  keep 0

geom_off_resize : FuncRef (Int -> Int) ->{} Unit
foreign geom_off_resize from "./geom" "geom_off_resize"
  release 0
```

- **Load-time symbol resolution:** every referenced shared library and C function
  or finalizer symbol is opened and resolved (`dlopen`/`dlsym` on Unix,
  `LoadLibraryExW`/`GetProcAddress` on Windows) when the program loads, before
  `main` or any test runs. A missing library or symbol fails at load time with
  `FLICK-P012` at the binding's span, never mid-run.
- **Library paths:** a library starting with `./` or `../` is relative to the
  directory of the declaring source file. Without an extension, the platform's
  file name is tried too: `./geom` loads `geom`, else `geom.so` (`.dylib`,
  `.dll`), else `libgeom.so` (`libgeom.dylib`), so one declaration finds
  `libgeom.so` on Linux, `libgeom.dylib` on macOS and `geom.dll` on Windows.
  Any other library name goes to the system loader's search (`libm.so.6`,
  `kernel32`). A library written in Rust is an ordinary `cdylib` crate of
  `#[unsafe(no_mangle)] extern "C"` functions, with no Flick-specific SDK
  ([`vm/tests/ffi-sample`](https://github.com/bondiano/flick-lang/tree/main/vm/tests/ffi-sample)).
- **`@c "struct"` by value:** a non-parameterized single-constructor product
  `type` (positional or closed-record variant) marked `@c "struct"` passes and
  returns by value using natural C alignment and written declaration field order;
  a field may itself be a `@c "struct"`, laid out inline as in C.
  Bare structural records reorder fields alphabetically and are refused (`FLICK-F013`).
- **Structs by pointer:** the metadata line `pointer <param>` passes the
  `@c "struct"` parameter `<param>` as a `const T *` that the C function borrows
  for the call; it must not keep the pointer or write through it, and Flick sees
  no change. `pointer mut <param>` passes a `T *` to a private copy that the C
  function may change; the C function returns `void`, and the binding returns
  the changed copy, so its result type is that struct and the argument itself
  stays as it was. A `pointer` naming any other parameter, or a `pointer mut`
  with another result type, fails at load time with `FLICK-P012` naming the
  binding. On the Engine, a struct whose fields are all plain data (fixed-width
  numbers, `Bool` and such structs) is stored in its C layout, so `pointer`
  lends C that struct in place, with no copy; `pointer mut` copies it (four
  copies: out of the VM's heap, into the C buffer, and back). A struct with a
  counted field, or one the Engine got back from C or from Reference, is
  copied into a C buffer for `pointer` too.
- **Opaque handles, `@c from`, and `owned i`:** an opaque nominal `type Handle`
  crosses as `void *`, borrowed by default. `@c from "<lib>" "<free_sym>"`
  attaches a `void (*)(void *)` C finalizer invoked once when the handle's VM
  reference count reaches zero across normal return, `scope` exit, typed `raise`,
  and defect unwind; `owned i` transfers ownership to C and disarms the VM
  finalizer (subsequent borrows raise a defect rather than touching freed C memory).
- **Copies:** on the Engine, a `Bytes` argument, and a plain-data struct passed
  by `pointer`, are lent to C in place, straight from the VM's heap, until the
  call returns, and scalars, handles and pointers cross without a copy. A `String` (copied into a C string), a by-value
  `@c "struct"` and a `FuncRef`'s closure are copied. `ffi_calls` and
  `ffi_copies` of `ExecutionCounters`
  (`flick_vm::engine::native::execute_prepared_with_counters`) count both.
  Reference gives the same results and may copy.
- **`FuncRef` callbacks:** `FuncRef (a -> b)` passes as a C function pointer via
  a `libffi` closure trampoline bound to the owning VM thread. There is one
  trampoline per function and C signature for the life of the program, so a
  function always passes as the same address, and C can compare or unregister it.
  A callback is call-scoped by default: C may call it only until the call it was
  passed to returns. The metadata line `keep <param>` lets C keep the `FuncRef`
  parameter `<param>` after the call and call it during later calls into C, until
  a binding with `release <param>` releases it when its own call returns. A `keep`
  or `release` naming any other parameter, or both naming one, fails at load time
  with `FLICK-P012` naming the binding.
- **Callbacks C must not call:** C calling a call-scoped callback after its call
  returned, a released callback, a callback outside any call into C, or any
  callback from a foreign OS thread never unwinds across C frames. C gets zeroed
  storage, and the VM fails with a defect when the C call returns. The defect names
  the binding that passed the callback and the one that released it, so no user
  code runs after the call. Bare closures (`a -> b`) and `catch` are refused
  (`FLICK-F013`, `FLICK-F001`).
- **Sandbox and non-`ffi` builds:** revoking `Capability::Ffi` (`flick-vm run --deny ffi`
  or `--deny-capability ffi`) blocks native C bindings before any library is loaded. On
  `wasm32` (`flick-vm-wasm`) and builds without the `ffi` feature, native C
  bindings are rejected during target checking with `FLICK-P012` at the binding span.

## Environment conditions and host packages

Foreign modules that bind APIs specific to one backend, runtime, or host
annotate their module header with `@when "<cond>"` (or gate the whole library
with `[package] when = "<cond>"` in `flick.toml`):

```flick
@when "js && node"
module App.NodeFs exposing (exists)

exists : String ->{IO} Bool
foreign exists from "node:fs" "existsSync"
  arity 1
```

A condition may combine backend tags, axis tags, and host tags with `&&`, `||`,
`!`, and parentheses (see [Environments, host packages, and `when` conditions](../project/#environments-host-packages-and-when-conditions)).
Unknown tags fail at the condition with `FLICK-P066`, while reachable uses from
an entry or public library export in an environment that does not satisfy the
condition report `FLICK-P064` at the use site with the path from entry. Unused
imports and unreachable functions never fail, so shared modules can reference
types or organize host-specific bindings without breaking portable builds.

Host-specific FFI packages can also publish a `[host]` table (`name`, `backend`,
optional `requires`, and `tags`) so projects select them via
`[build] environment = "<backend>/<host>"` and gate their modules on those host
tags.

## Importing a package's `.d.ts`

`flick ffi import <package> --out <dir>` reads the declarations of an
installed package with TypeScript and writes `<dir>/<Pkg>/Generated.fl`,
module `<Dir>.<Pkg>.Generated`
(`date-fns` → `DateFns`), with a report of every selected export.
`ffi` is a command of the JavaScript backend (`flick js:ffi import` names it
in full; see [Contributed commands](../commands/)). It runs the importer the
project installs, `pnpm add -D @flick-lang/dts-importer`, with the pinned
`node`, which the project allows the backend:

```toml
[tools]
"flick/js" = ["node"]
```

Package subpaths and npm aliases remain the exact import specifier supplied
to the command; resolved package identity supplies version provenance, not
a replacement import path.
`--select a,b` imports only those exports. Each export gets one status:

| Status | Generated |
| - | - |
| supported | a `foreign` binding, `/// <pkg>@<ver> sha256:…` above it |
| needs policy | `foreign blocked name "needs policy: …"`: the `.d.ts` cannot state the contract |
| unsupported | `foreign blocked name "unsupported: …"`: outside the subset |

Using a `foreign blocked` value is `FLICK-F005`; the other exports of the
package stay usable, and asking for a blocked export with `--select` is an
error too. Nothing is inferred that a declaration cannot show: a call is
`sync` (`Unit ->{} Float` for `nextId(): number`), never `pure`.

| TypeScript | Flick |
| - | - |
| `string`, `number`, `boolean`, `bigint` | `String`, `Float`, `Bool`, `BigInt` |
| `void`, `undefined` result | `Unit` |
| `any`, `unknown` | `JsValue`; refused with `strict = true` |
| `Uint8Array` | `Bytes`, [a copy](#bytes-on-javascript) in both directions |
| `T[]`, `[A, B]` | `List T`, `(A, B)` |
| `x?: T`, `x: T \| undefined` | `Option T` with `optional i` |
| `...xs: T[]` | `List T` with `variadic` |
| unconstrained `<T>` | `forall t.`, if `T` appears in a parameter |
| a class instance, `Date`, a named object type | an opaque `type` of the generated module; when the package exports the type or the global scope has it (`Date`, `Intl.DateTimeFormatOptions`), a [`@ts` form](../codegen/#the-form-of-a-type) says so, and generated declarations name that type instead of a brand |
| `type Method = "GET" \| "POST"` | an enum `untagged type Method` of the generated module |
| a callback `(a: A) => B` | a pure `(A -> B)`; needs `retention` |
| `Promise<T>` result | a row with `Async`; needs `catch` |
| `T \| undefined` or `T \| null` result | `Option T` with `nullable`; needs `undefined = "none"` |
| overloads with different numbers of parameters | one binding each, `name_<n>` |

Other unions, literal types, intersections, bounded or result-only type
parameters, `this` parameters, `null` arguments, object arguments of
unnamed shape, functions returned, the class itself (`typeof C`) and a type
name the package declares twice (two `Options` in different files) are
unsupported, each with its reason.
A trailing optional parameter of such a type is left out, with a note.

A `type` alias whose members are all string literals, or all integers,
becomes an enum: `untagged type Method = Get = "GET" | Post = "POST"`, whose
values JS sees as the literals themselves. A string literal's constructor
is its words in PascalCase (`"content-type"` → `ContentType`); a literal
without such a name, every integer, and two literals or two enums that
would share a constructor need names in the policy. A union of literals
without an alias, or one that mixes strings, numbers or booleans, is
unsupported. Naming a union in the `.d.ts` leaves the fingerprint as it is.

Policies sit in `<dir>/<Pkg>/policy.toml`, which the import reads and never
writes:

```toml
strict = false             # true: `any` and `unknown` are refused

[exports.lookup]
undefined = "none"         # an undefined or null result is None
catch = "JsError"          # a throw or rejection becomes JsError
cancel = "signal"          # an async call gets an AbortSignal
# mode = "pure"            # trust the call to be pure
# retention = "call"       # or "owner": how long JS keeps a callback

[enums.Status]             # constructor names of an enum, by literal
200 = "Ok"
404 = "Missing"
```

For `export declare function lookup(id: string): Promise<string | undefined>`
this policy gives:

```flick
# import JsError exposing (JsError)
#
lookup : String ->{Async; JsError} Option String
foreign lookup from "lookup-lib" "lookup"
  arity 1
  catch JsError.from_js
  nullable
```

In an editor, the code action "Regenerate from `<pkg>@<version>`" on the
header line `// flick ffi import <pkg> [--select a,b]` replaces the file
with what `flick ffi import` writes now, with the `policy.toml` beside it;
the module is named after the file. A file of the header line alone is a
stub: the action writes the whole module into it. The declarations are
read by the same helper; when it cannot run, the action is shown disabled,
with the reason.

### Reviewed bindings and `ffi check`

The import writes only `Generated.fl`. A binding you check by hand goes in
a module of your own, usually `<dir>/<Pkg>.fl` re-exporting the rest, with
`reviewed` naming the declaration it was checked against — the line the
generated module shows above the export:

```flick
# import JsError exposing (JsError)
#
lookup : String ->{Async; JsError} Option String
foreign lookup from "lookup-lib" "lookup"
  arity 1
  catch JsError.from_js
  nullable
  reviewed "lookup-lib@1.0.0 sha256:6fa1…"
```

`flick ffi check` (the project's source root, or the paths given) imports
each package again and reports a generated module that differs from the
new import (`FLICK-F006`), a reviewed binding whose declaration changed or
disappeared, or that lacks what its shape needs — `catch` for a Promise,
`nullable` for an empty result, `retention` for a callback (`FLICK-F007`)
— and a policy for an export the package does not have (`FLICK-F008`).

## Importing a Go package (`go:ffi`)

In a Go project (`[build] target = "go"`), `flick ffi import <package> --out <dir>`
(or qualified `flick go:ffi import <package> --out <dir>`) inspects a Go package
through `go/types` and writes `<dir>/<Pkg>/Generated.fl`, module
`<Dir>.<Pkg>.Generated` (`strings` → `Strings`, `example.com/foo/v2` → `Foo`),
alongside a coverage report for every selected export.

The importer runs an embedded stdlib-only Go inspector using the pinned `go`
host tool allowed in `flick.toml`:

```toml
[tools]
"flick/go" = ["go"]
```

It works offline for Go standard library packages (`strings`, `math`, …),
third-party modules declared in `[target.go.dependencies]` or `go.mod`, and
local Go modules passed with `--dir <module-dir>`. `--select a,b` imports only
the named exports (`Replacer.Replace` selects a method on `Replacer`).

| Go (`go/types`) | Flick |
| - | - |
| `bool`, `int32` / `rune`, `float64`, `string` | `Bool`, `Int`, `Float`, `String` |
| `[]byte` | `Bytes` |
| `[]T` | `List T` |
| `*T` parameter (supported scalar, `[]byte`, `[]U`) | `Option T` |
| `*T` result (supported scalar, `[]byte`, `[]U`) | `Option T` with `nullable`; needs `nullable = true` (or `undefined = "none"`) in `policy.toml` |
| `(T, bool)` comma-ok result | `Option T` |
| trailing `error` result (`(T, error)` or bare `error`) | error row with `GoError` and `catch from_go_error` (or custom `catch`/`error` in `policy.toml`) |
| leading `context.Context` parameter | `Async` row with `cancel context` |
| exported struct, interface, or pointer to struct (`*T`, `I`) | opaque `type Name` annotated with `@go from "<pkg>" "<form>"`, unless `[types.<Name>]` sets `convert` |
| method on exported named type `T` / `*T` | `type_method` taking the receiver first with `this` |
| typed variadic `...T` | `List T` with `variadic` |
| scalar constants (`float64`, `bool`, `string`, in-range `int32`) | `foreign pure` constant |

Generic functions and methods on generic types, instantiated generic types
(such as `iter.Seq[string]`), channels (`chan`, `<-chan`, `chan<-`), variadic
`any` / `interface{}`, unexported types, non-ABI numeric widths (`int`,
`int64`, `uint*`, `float32`, …), maps, fixed-size arrays, function types,
unnamed structs/interfaces, `unsafe.Pointer`, out-of-range integer constants,
multi-value returns other than `(T, bool)` + trailing `error`, and package
variables are emitted as `foreign blocked` with status `unsupported` and their
reason. Using a blocked binding, or requesting one with `--select`, reports
`FLICK-F005`.

Policies live in `<dir>/<Pkg>/policy.toml`, which the importer reads and never
overwrites:

```toml
[exports.Add]
mode = "pure"              # trust the Go call to be pure

[exports.MaybeDouble]
nullable = true            # treat nil pointer/interface result as None

[exports.Divide]
catch = "AppErr.from_go"   # custom String -> E converter for trailing error
error = "AppErr"

[types."*Counter"]
convert = "Int"            # override opaque handle with an explicit Flick type
```

### Checking generated and reviewed Go bindings (`go:ffi check`)

`flick go:ffi check [paths] [--dir <module-dir>]` (or `flick ffi check` in a
Go project) re-inspects each referenced Go package and reports:

- `FLICK-F006` when a `Generated.fl` differs from what `go:ffi import` writes now.
- `FLICK-F007` at a reviewed binding's `reviewed "<pkg>[@<ver>] sha256:…"` line
  when the export disappeared, its signature fingerprint changed, or required Go
  metadata is missing (`catch` for trailing `error`, `cancel` for leading
  `context.Context`, `this` for a Go method, `variadic` for variadic parameters).
- `FLICK-F008` for invalid policies, policies naming non-existent exports, or
  Go package load errors.
