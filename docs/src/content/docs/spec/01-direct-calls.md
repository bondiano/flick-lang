---
title: "Direct effectful calls"
source_hash: "63ec10a0b89f0969"
---

An effectful function is called in an ordinary expression, and `let` binds its result. A sequence of operations is written with ordinary expressions and bindings.

```flick
# type UserId = UserId String
# type alias User = { id : UserId; name : String }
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

The arrow annotation is `a ->{r; e} b`, where `r` is the service requirements and `e` is the expected errors. The kind of arrow denotes a runtime call; a plain `a -> b` denotes a pure call. Empty `r` and `e` do not make a runtime call pure.

The annotation touches the arrow. Given `type alias Reads = {Users, Log; NotFound}`, `a ->Reads b` means `a ->{...Reads} b`. The name may be qualified, as in `a ->Sets.Reads b`. With a space after the arrow, the next type is the result of a pure function, as in `a -> List b` or `a -> { name : String }`.

```text
normalize_name : String -> String

Users.get :
  UserId ->{Users; NotFound} User

load_name :
  UserId ->{Users, Log; NotFound} String
```

The result of the expression `Users.get id` is a `User`, and the effect of computing it is accounted for separately. The compiler generates the necessary binding, including for standalone expressions such as `Log.info name`.

`let` binds the value of the expression without any additional transformation: a value of type `Eff` stays `Eff`, `Option` stays `Option`, `List` stays `List`, `Result` stays `Result`. The effect of the right-hand side is determined by the original signature of the called function.

Function blocks and `match` are delimited by indentation. `in` is not needed; the last expression is the result of the block. A standalone intermediate expression must have type `Unit`; any other result is discarded explicitly with `ignore`. Curly braces delimit records and the blocks of `task`, `scope`, `provide`, `sql`, `ui`, `cli`, `codec`, `do`, `for` and `rec` (see [Layout](../../reference/syntax/#layout)). Inside them, line breaks separate bindings and expressions; `;` is allowed for compact notation. Arguments and fields are evaluated left to right.

Top-level functions may refer to themselves and to other functions in the module in any declaration order. Mutually recursive functions are checked together. Local declarations come into scope in order. A local function can refer to itself by name if no outer binding has that name. Otherwise `let` preserves the reference to the outer binding and `let rec` binds the function itself. Explicit `let rec` and `rec { … }` remain valid. A cycle that would evaluate a value during its own definition is an error (`FLICK-T012`).

## Function signatures

By default, exported functions, entry points, `foreign` declarations and functions with `@native` require a full signature directly above the definition. The compiler can infer the types of private and local functions, including recursive ones. Setting `[lint] require-signatures = "all"` requires a signature on every top-level function and every recursive local function. An instance method may omit its signature: it has the signature of its class, with the instance's types in place of the class parameters. The `let` header keeps the argument names; a second style with parameter and result types in the header is not used.

```flick
# type UserId = UserId String
# type alias User = { id : UserId; name : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} User
# service Log =
#   info : String ->{} Unit
# type alias UserView = { id : UserId; title : String }
#
render : Show a => a -> String
let render = show

to_view : User -> UserView
let to_view user =
  {
    id = user.id;
    title = String.trim user.name;
  }

load_view : UserId ->{Users, Log; NotFound} UserView
let load_view id =
  let user = Users.get id
  let view = to_view user
  Log.info view.title
  view
```

The signature contains the constraints, the whole function type and the effect of every arrow. For example, `A -> B ->{R; E} C` means a pure partial application of the first argument and a runtime call after the second. For `A ->{R; E} (B -> C)`, the runtime call happens already after the first argument.

```flick
greet : String -> String -> String
let greet prefix name =
  "\{prefix}, \{name}"

hello : String -> String
let hello =
  greet "Hello"
```

An anonymous function can start with either `fun` or `\`. The expressions `\x y -> x + y` and `fun x y -> x + y` define the same function. In both cases the compiler infers the kind of each arrow and both rows or checks the function against the expected type. `fun x -> normalize_name x` is a pure function, `fun x -> task { Users.get x }` is a pure `Eff` builder, and `fun x -> Users.get x` is a runtime function. With nested lambdas, the effect belongs to the stage that performs it. Bindings that are not functions do not have to have a separate signature; local type hints remain available.

A single `_` hole in direct argument position of a call is shorthand for a one-parameter anonymous function: `f a _ c` means `fun h -> f a h c`, so `x |> f a _ c` and `f a _ c <| x` pass `x` into the hole position, evaluating `x` before the capture body; a nested call `f (g _) _` desugars independently (`fun h -> f (fun k -> g k) h`). Typing, effects, regions and captures match the equivalent `fun`: the closure follows the same generalization rules as an anonymous function, and the passed value remains a parameter. A second `_` in one call is `FLICK-S017`, and `_` outside a direct call argument is `FLICK-S018`.

A pure body or callback is allowed in an expected effectful position through a checked `Lift` (or structural `DataLift`) node in the IR: the backend defers the body and wraps its result in Effect. Lift does not run a returned `Eff` value and does not remove an additional layer. Under unified effects (`#2275`/`#2279`), an empty-row arrow `a ->{} b` is identical to the pure arrow `a -> b`, while any non-empty effect row (including `Alloc`, `State`, or `IO`) cannot convert to a pure arrow; captures are preserved by lift.

## Sync stages

A closed row containing only `tail` and `abort` operations performs no asynchronous wait. `Async` marks waiting for time, input or output or another fiber (`Effect.sleep : Duration ->{Async} Unit`); the runtime's scheduler handles it at the root. Scheduler preemption is independent of this row: ordinary effectful calls and recursive loops have interruption points (including under `Alloc`, `State`, and `IO`). An empty row promises neither termination nor atomic execution. Pure calls and synchronous foreign calls run on the host stack and cannot be preempted there.

The JavaScript backends reserve intrinsic *Sync* stages for closed, nonempty rows of services marked `@sync`, without errors; in the standard library these are `Atom.Read` and `Setup`. A service marked `@sync reader` only reads, and a stage that has it lends it to code that runs later, as the clauses of a `for`: `Atom.Read` is marked so. The marks are read from the built-in modules; a package cannot mark a service of its own. These are plain calls that read the context installed around a render, derived atom or setup. Other runtime stages retain scheduler steps; the native backend can still remove generator frames from a leaf that yields nothing. A row variable solved to `Atom.Read` later, as in `forall r. (a ->{r} b) -> …`, keeps the runtime calling convention selected where its arrow was written.

A `foreign` without a mode word and with `Async` returns a promise; without it the call returns at once. A `foreign effect` follows its declared row: without `Async`, an asynchronous wait is a defect. A foreign declaration is a boundary of trust, not a termination proof.

```flick
# import Atom
#
# count : Atom.Writable Float
# let count = Atom.make 0
#
doubled : Unit ->{Atom.Read} Float
let doubled () = Atom.value count * 2

twice : (Unit ->{r; e} Float) -> Unit ->{r; e} Float
let twice f () = f () + f ()

quadrupled : Unit ->{Atom.Read} Float
let quadrupled () = twice doubled ()
```

The lift of the previous section covers every pair of stages: a pure function is called as a Sync one is; a Sync function in a runtime position becomes an Effect that calls it with the fiber's services (`doubled` above); a runtime function in a Sync position, or a runtime call in a Sync stage (`twice doubled ()`), runs its effect at once with the services of the context. A runtime call there that suspends is a defect, as is a render that awaits. Sync functions of the same type unify only with Sync ones.

New free type variables in a function signature are implicitly universally quantified; the kind is inferred from the position. In a nested signature, the variable names of the outer signature denote the same variables. The signature is checked and does not cancel the value restriction, the invariance of mutable containers or lifetime restrictions. Polymorphic recursion is allowed only with an explicitly written full `forall` on the recursive function: the checker checks the body against the signature but does not infer it. Instantiation remains predicative. The type of an instance method is checked against the class signature after substituting its parameters; new requirements on the calling code cannot be added silently.
