---
title: "Kinds and types"
---

The type checker runs after name resolution on every module without syntax
errors (see [Values of computations and their execution](../../spec/02-computations/), [The HKT type core and type classes](../../spec/03-types-and-classes/), [Schema and standard data types](../../spec/07-schema/)). It knows other modules only through their interfaces
([iface.md](../iface/)).

## Built-in types

The module `Prelude` declares them; every module sees its names without an
import, and a local definition of the same name hides them.

| Type | Kind |
| - | - |
| `Unit`, `Never`, `Bool`, `Int`, `Int8`, `Int16`, `Int32` (= `Int`), `Int64`, `UInt8`, `Byte` (= `UInt8`), `UInt16`, `UInt32`, `UInt64`, `Float`, `Float32`, `BigInt`, `String`, `Unknown`, `JsValue`, `Ordering`, `Ui` | `Type` |
| `List`, `Seq`, `Option`, `Ref`, `Redacted`, `Schema`, `Url`, `Form`, `FuncRef` | `Type -> Type` |
| `Result`, `PureCodec` | `Type -> Type -> Type` |
| `ServiceTag`, `ServiceImpl` | `ServiceRow -> Type` |
| `Scope` (a service) | `Region -> Service` |
| `Eff`, `Lazy` | `ServiceRow -> ErrorRow -> Type -> Type` |
| `Layer` | `ServiceRow -> ErrorRow -> ServiceRow -> Type` |
| `Codec` | `ServiceRow -> ServiceRow -> Type -> Type -> Type` |
| `Errors` | `ErrorRow -> Type` |

`Option a = None | Some a`, `Result e a = Err e | Ok a` and
`type error AppError = AppError { message : String; details : Option String }` are
ordinary declarations; `identity : a -> a` is a function. `from_result` turns a
`Result` into an expected error ([effects.md](../effects/)). Built-in modules
are used qualified without an import: `Ref.make`, `Ref.get`, `Ref.set`,
`Ref.modify`, `String.trim`, `Platform.stdout_line`, `Platform.stderr_line`,
`App.fail`, `Layer.succeed`, `Layer.merge`, `Layer.override`, the row
primitives of `Record`, and `Fiber.spawn` with the types `Fiber.Owner`,
`Fiber.Fiber` and `Failure` ([regions.md](../regions/)). The classes `Eq`, `Ord`, `Hash`, `Show`, `Display`, `Into`,
`Functor`, `Applicative`, `Monad` and the others of [classes.md](../classes/#classes) are in `Prelude` too.

`FuncRef (a -> b)` refers to a function without captures, for a host that
takes a plain function pointer ([ffi.md](../ffi/#functions-without-captures-and-trampolines)).
Where one is expected, the value is checked against `a -> b`, and it must be
the name of a top-level function that takes no class dictionary at its type
or a lambda that uses no local and no class dictionary of the code around
it; anything else is `FLICK-F015`. `FuncRef.fun r` calls it, and at run time
it is the function itself.

## Kinds

`Type`, `ServiceRow`, `ErrorRow`, `CaptureRow`, `Row k` (`Row Type` is the
kind of record fields), `Symbol`, `Region`, `Constraint`, the kinds of
`kind` declarations, the index kinds `Nat`, `Int`, `Char`, `List k` and
tuples, and arrows between them. A `kind` may take parameters, and its
members fields: `kind Tree k = Leaf k | Fork (Tree k) (Tree k)` (see
[type-level functions](../syntax/#types-rows-and-kinds)). A type parameter may state its
kind; otherwise the kind follows from where the parameter is used, and what
nothing determines is `Type`. The parameters of a module's declarations are
inferred together, so declarations may use each other in any order.

```flick
type alias Box (f : Type -> Type) a = { value : f a }

kind Nullability = NonNull | Nullable

type Js (n : Nullability) a
```

The three effect-row kinds do not mix: a service row holds services, an error
row holds types declared with `error`, a capture row holds regions. `none` is
the empty row of any row kind and is not a type. `Eff Unit Unit a`, `Option`
used without its argument and `Float String` are `FLICK-T002`.

## Signatures

By default (`[lint] require-signatures = "exported"`), exported functions,
entry points (`main`, `tests`), `foreign` declarations, and functions with
`@native` overrides must carry a full signature right above their `let` (see
[Direct effectful calls](../../spec/01-direct-calls/)), including functions
made by partial application. Private top-level functions and local functions
(including recursive ones) may omit it: their types and stages are inferred
and generalized, while GADT refinement (`FLICK-T057`) and polymorphic
recursion (`FLICK-T015`) still require an explicit signature. Setting
`[lint] require-signatures = "all"` in `flick.toml` requires signatures on
every top-level function and every recursive local function. An instance method takes its
signature from the class; repeating it is `FLICK-T059`. A function missing a
required signature is `FLICK-T004`, with the inferred type as a suggestion;
types written in the `let` header are `FLICK-T005`; a signature without the
definition right below it is `FLICK-T006`. Values that are not functions need
no signature, and a local `let x : T = …` is a hint.

`todo` can stand for a whole signature or part of one while editing. It is an
error until replaced, so checking and building cannot succeed with it. The
editor offers the inferred replacement when it can verify a complete type;
unlike `_`, a type-level `todo` is never a warning-only hole.

New type variables of a signature are quantified over the whole signature
and their kinds are inferred. Inside its body, a nested signature that uses
the same name means the same type:

```flick
compose : (b -> c) -> (a -> b) -> a -> c
let compose f g x =
  apply : (a -> b) -> b
  let apply h = h x
  f (apply g)
```

A signature is checked, not trusted: the body must work for every type the
caller may choose (`FLICK-T008` when it needs one concrete type).

A `_` in a signature or annotation is a hole: the checker infers that part
and reports it (`FLICK-T024`), with a fix that writes the inferred type in.
A hole is for drafting; a type declaration cannot have one.

```flick
swap : (Float, String) -> _
let swap (a, b) = (b, a)
```

## Functions and higher rank

`a -> b` and `a ->{} b` (`a ->{none; none} b`) are the same pure function type
(`flick fmt` canonicalizes empty rows to `a -> b`), while `a ->{r; e} b` with
any non-empty service or error row (including the sealed built-in hierarchy
`Alloc ⊆ State ⊆ IO`) is an effectful arrow (see [Values of computations and their execution](../../spec/02-computations/)). A lambda takes each arrow of the
type it is checked against. Which rows a body's calls need, and where an
effectful call may run at all, is the subject of [effects.md](../effects/).

Any arrow parameter may carry an optional documentation name: `(needle : String) -> (haystack : String) -> Bool`, `~(action : Eff r e a) -> R`, or `erased (proof : Eq a b) -> a -> b`. Parameter names are purely documentary — `(needle : String) -> Bool` and `String -> Bool` are identical types for type checking, unification, canonical identity, and `.iface` fingerprints — and are surfaced in editor hover, signature help, and generated TypeScript `.d.ts` declarations. A named parameter `(name : T)` outside the left-hand side of a function arrow is `FLICK-T002`.

A `forall` may appear inside a signature's type. Checking then flows from the
signature into the argument, so one callback can be used at several types:

```flick keep
apply_twice :
  (forall a. a -> a) -> (Float, String)
let apply_twice transform =
  (transform 42, transform "hello")
```

Instantiation is predicative: a type variable never stands for a
polymorphic type. A variable bound by a `forall` must not leave it, e.g. by
being stored in a cell created outside the callback (`FLICK-T007`).

## Records

Records are exact and structural (see [Records and instances](../../spec/03b-records-and-instances/)). `type alias User = { … }` is a transparent
alias, and the order of fields does not matter either in types or in runtime
values. A record with extra fields does not pass for a closed record type; a
signature accepts more fields with an open row:

```flick
name : forall fields. { name : String | fields } -> String
let name value = value.name
```

A field declaration can mark a slot as mutable or atomic. Put the modifier
before the label in the type. The initializer still uses `label = value`.
`atomic : Bool` declares an ordinary field named `atomic`. When a field also
has an attribute, put the attribute on its own line so the modifier starts
the field declaration.

```flick
type alias Counters = { title : String; mut count : Int; atomic requests : Int }
```

An immutable field declaration may mark the field optional with `field? : T`:

```flick
type alias Filter = {
  slug? : String
  tag? : String
  limit : Int
}

by_slug : Filter
let by_slug = { slug = Some "hello"; limit = 20 }
```

The underlying type and runtime representation of `field? : T` is `Option T`,
so reading `r.field` or `.field` produces `Option T` and explicit values in
literals or updates remain `Option T` (`Some v` or `None`, never auto-boxed).
When a record literal or closed record spread is checked against an expected
record type with optional fields, any omitted optional field synthesizes
`None` while present fields evaluate in source order; omitting a required field
is still a type error. In unification and value passing, `{ a : Int; b? : String }`
and `{ a : Int; b : Option String }` are mutually compatible, while optionality
governs omitted-field synthesis, `.iface` round-trips, and canonical type
identity (`flick:type:v1`). Optionality cannot be combined with `mut` or
`atomic` (`FLICK-S007`); `{ atomic? : Bool }` declares an ordinary optional
field named `atomic`. In open rows (`{ a : Int; b? : String | r }`) and row
operations, `Record.HasField` sees `Option T`; `Record.Overlay`, `Record.Remove`,
`Record.UnionDisjoint`, `Row.FilterKeys`, and `Row.RenameKeys` preserve
optionality on kept or renamed fields (the rightmost entry decides in
`Overlay`), `Row.Labels` includes optional labels, and `Row.MapTypes` maps the
`Option T` field type to required mapped fields. TypeScript `.d.ts` files
project `field? : T` as `readonly field: $Option.Option<T>` because the runtime
value is always an `Option`, never `undefined`.

`{ ...r; f = v }` copies the fields of `r` and then adds or replaces `f`,
including its type. Dotted paths such as `{ ...state; user.address.city = "London" }`
update nested immutable records directly, evaluating `state` once, evaluating
right-hand values once in source order, and merging sibling paths that share a
prefix (`{ ...state; user.name = "Ada"; user.age = 30 }`) into a single rebuild
of `state.user`. A dotted path requires a preceding `...base` spread and
non-storage structural record intermediate fields (`FLICK-T003`); duplicate
paths and overlapping parent/child paths are rejected (`FLICK-T014`). A plain
identifier without `= value` puns the field with
the binding of the same name: `{ name; email }` means `{ name = name; email = email }`,
and `{ ...r; name; tab = 1 }` mixes punned and explicit fields (`flick fmt`
canonicalizes bare `{ x = x }` to `{ x }`). Reserved record-label keywords
such as `catch` and `orelse` cannot be punned (`FLICK-S007`) and require
`label = value`. Multiple spreads may appear anywhere; the rightmost entry
for a label wins. A label explicitly written twice in a literal, or repeated
in a record type or pattern, is `FLICK-T014`. Entries evaluate once in source
order, including values that a later entry overwrites. Generic spread uses
`Record.Overlay a b out`; local functions infer this constraint.

For closed mutable or atomic storage records (`Local s R`, `Owned R`, or a
confined record with `mut`/`atomic` slots), `{ ...r; f = v }` performs a fresh
shallow update: it evaluates the single leading source `r` once (borrowing an
`Owned` handle without moving it), snapshots every non-overridden slot at that
point, evaluates explicit overrides once left to right, and allocates a fresh
top-level record with separate writable slots. Nested mutable handles that are
`Dup` (such as a same-region `Local s Child` or confined child) keep their
shared identity; mutating a scalar slot on the copy leaves the original intact
and vice versa, while mutating a shared child is visible through both. Copied
slots must satisfy `Dup` (`FLICK-T109` rejects copying a linear, affine, or
nested `Owned` payload unless that field is overridden). Non-overridden
`atomic` slots copy via per-slot `SeqCst` atomic loads rather than claiming a
multi-slot snapshot. Multiple spreads, fields before `...r`, added fields, and
open storage rows are diagnosed (`FLICK-T003`).

```flick
type alias Child = { mut value : Int }
type alias Parent s = { mut count : Int; child : Local s Child }

shallow_update : Int -> (Int, Int, Int)
let shallow_update start = mut s {
  let child : Local s Child = { value = 7 }
  let original : Local s (Parent s) = { count = start; child = child }
  let copy = { ...original; count = start + 1 }
  copy.count = start + 2
  copy.child.value = 9
  (original.count, copy.count, original.child.value)
}
```

An accessor `.name` is the function `fun r -> r.name` (see
[Syntax](../syntax/#expressions)), and its type is that of the explicit
function: `{ name : a | r } -> a`, open in the other fields, and
`.address.city` is `{ address : { city : a | r1 } | r2 } -> a`. Applied where
it is written, as `.city address` or `address |> .city`, it takes the type of
its record from the argument, so a polymorphic field is read at an instance;
passed to a function, as in `List.map .address.city users`, it takes it from
the other arguments, and a field the record lacks is reported at its step. A
local `let get = .value` is generic, as a local `fun` is, and a top-level one
needs a signature (`FLICK-T004`). An accessor reads no field of an opaque type
outside its module, and a field that holds a function is read, not called.

```flick
type alias User = { name : String; address : { city : String } }

cities : List User -> List String
let cities users =
  let get = .address.city
  List.map get users
```

An optional step `.?name` (see [Syntax](../syntax/#expressions)) alone is
`Option { name : a | r } -> Option a`, the type of
`fun v -> match v with | None -> None | Some r -> Some r.name`. A path runs
on the value it has read so far, unwrapped: a plain step needs a record, an
optional step an `Option` of a record. A path with at least one optional step
wraps its last value in one `Some`, and a `None` at any of its steps is the
`None` of the whole path. The type of the last field is kept whole, never
flattened: below, `maybe_user |> .?address.?city` is `Option (Option String)`,
with `city : Option (Option String)` it would be
`Option (Option (Option String))`, and with `city : String` it is
`Option String`. Whether a path is an `Option` depends on its `.?`, not on its
last field. The compiler writes the path as the `match`es it means, reading
the root once and nothing after a `None`. A step takes off only an `Option`,
one per `.?`: it does not look into a `Result`, an `Eff`, a `Lazy` or a
foreign null, and does not test at run time for a field the type lacks. A
plain `.city` of an `Option Address` is `FLICK-T003` "`Option Address` is an
`Option`, which has no field `city`", whose help offers `.?city` or handling
the `None` first; `.?name` of a `User` is "`.?name` reads a field of an
`Option`, but this has type `User`"; `.?city` of an `Option (Option Address)`
names the `Option Address` that is left. The `Some` of a path is typed as the
constructor applied in that `match`, with its capture bound, so a local
`let get = .?value` without a signature is not generic, as the `fun` it
stands for is not: give it a signature to use it at two record types.

```flick
type alias Address = { city : Option String }
type alias User = { address : Option Address }

city : Option User -> Option (Option String)
let city maybe_user = maybe_user |> .?address.?city
```

| `maybe_user` | `city maybe_user` |
| - | - |
| `None` | `None` |
| `Some { address = None }` | `None` |
| `Some { address = Some { city = None } }` | `Some None` |
| `Some { address = Some { city = Some "Novosibirsk" } }` | `Some (Some "Novosibirsk")` |

Values of data types, structural records and tuples have no observable storage
identity, and the written order of a record's labels is not observable: every
operation that inspects labels or encodes structural records uses the canonical
sorted order of `Record.labels`. A backend may copy, inline or share storage
when every observable part is preserved — including GADT evidence and the
identity of any referenced mutable cells (`Ref`, `RcRef`, `ScopedRef`, `Atom`)
and foreign values. Source equality (`==`) does not license substituting one
value for another (`0.0 == -0.0`, while `Float.same_value` and `show`
distinguish them). Explicit mutable cells and foreign values retain identity
by design.

## Patterns

A `match` must cover every value; `FLICK-T009` shows one that no arm matches.
Arms with a `when` guard cover nothing. An arm that can never run is the
warning `FLICK-T010`. A constructor pattern takes exactly the constructor's
arguments (`FLICK-T018`). Patterns in plain `let` and in parameters must match every
value. A record pattern lists some of the fields.

For an ordinary variant type such as `type State = Done Bool | Waiting`,
Flick tracks the constructor of an immutable local. After `let s = Done flag`,
you can write `let Done b = s` or match just `Done b`. The same applies
inside a `Done _` arm of `match s`, including an alias bound with `as`,
and after a successful `let Done _ = s else …`. A branch result keeps its
constructor when all branches agree. A mutable binding can change, so it
still needs both cases.

Only the outer constructor is known. Even after `let s = Done true`, an
arm for `Done true` alone misses `Done false`. A `Waiting` arm here
triggers `FLICK-T010`.

A list pattern `[a, b]` matches only lists of that length, and `[a, b, ...rest]`
only lists of at least that length, so `[] | [x, ...rest]` covers every list.
The pattern `[...all]` works in a plain `let` because it accepts any length.
In a local binding, handle a possible mismatch with `let … else` or `match`.
For example, `let [x, ..._] = xs else None` returns `None` from the current
block for an empty list. The `match` fix for `FLICK-T009` moves the rest of the
block into the matching arm. Replace each `todo` it adds with the missing
case's result. For a list literal of fixed length the compiler can also
suggest a tuple. It never suggests inserting `let assert`.

Flick rejects `let assert` in blocks by default (`FLICK-T027`). To check an
internal invariant, a project can set `no-let-assert = false` under `[lint]`
in `flick.toml`. Then `let assert [x, ..._] = xs as "no items"` binds `x` on
a match. An empty list raises a defect with the location, message and value.
The function's error row does not include that defect. A pattern that always
matches gets a warning (`FLICK-T025`). At module level `let assert` is always
an error (`FLICK-T026`).

## GADTs

A constructor may name the type it builds after `:`. Its type variables are
its own, and those of its fields that the result does not mention are
existential: a value hides their types. A constructor without `: R` builds
`T a…` as usual, and both kinds mix in one type. [GADTs](../gadts/) walks
through what follows with examples.

```flick
type Expr a =
  | IntLit Int : Expr Int
  | BoolLit Bool : Expr Bool
  | Add (Expr Int) (Expr Int) : Expr Int
  | If (Expr Bool) (Expr a) (Expr a) : Expr a
  | Apply (Expr (b -> a)) (Expr b) : Expr a
  | Lit a

eval : forall a. Expr a -> a
let eval = fun
  | IntLit n -> n
  | BoolLit b -> b
  | Add x y -> eval x + eval y
  | If c t f -> if eval c then eval t else eval f
  | Apply f x -> (eval f) (eval x)
  | Lit x -> x
```

A branch learns what the type of the matched value is: in the `IntLit` branch
`a` is `Int`, so `n` is a result of type `a`, and an editor shows a value of
type `a` there as `Int (= a)`. The result of a constructor is its own type
applied to all of the type's parameters (`FLICK-T056`); an argument is a type,
a member of a `kind` or a `Symbol`, and parameters of regions and record rows are
passed as variables. [Service, error and capture row indices](../gadts/#row-indices)
can be fixed or related by the constructor.

A `match` needs no arm for a constructor that builds no value of the matched
type, and an arm for one is the warning `FLICK-T010`:

```flick
# type Expr a =
#   | IntLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
size : Expr Int -> Int
let size = fun
  | IntLit _ -> 1
  | Add x y -> size x + size y
```

What one constructor tells holds across the matched value: on `(x, y)` of type
`(Ty a, Ty a)`, a pair of different constructors of `Ty` needs no arm. A type
the constructor hides is not followed.

The checker learns from a branch only where the types are known
(`FLICK-T057`): the function has a complete signature, the type of the matched
value is known where it is matched, and nothing from outside the branch gets
its type from what the branch learned; such a type needs an annotation. A
`let` in the branch is not generalized. An existential type cannot leave its
branch (`FLICK-T007`). What a field holds, the value holds, so a scoped
resource hidden in a value cannot leave its scope either. A `match` arm or a
function clause can refine or hide types. Attempting this in a `let` pattern,
an ordinary parameter or an alternative of an or-pattern produces `FLICK-T058`. Regions retain their
identities; [row indices](../gadts/#row-indices) can be refined.

`TypeEq a b` of the core module `TypeEq` is evidence that two types are one:
`Refl : TypeEq a a`, and `TypeEq.cast : TypeEq a b -> a -> b`.

```flick
import TypeEq exposing (TypeEq(..))

type Ty a =
  | TInt : Ty Int
  | TStr : Ty String

equal_types : forall a b. Ty a -> Ty b -> Option (TypeEq a b)
let equal_types = fun
  | TInt, TInt -> Some Refl
  | TStr, TStr -> Some Refl
  | _, _ -> None

coerce : forall a b. Ty a -> Ty b -> a -> Option b
let coerce a b x =
  match equal_types a b with
  | Some eq -> Some (TypeEq.cast eq x)
  | None -> None
```

In a `.d.ts` file a GADT constructor whose result fixes a parameter to a
closed type is a case only of the instances that admit that type: `TInt` is a
`Ty<number>`, not a `Ty<string>`, and a `switch` on the `_tag` of a
`Ty<number>` needs no `TStr` branch. An index with a type variable, a row
index and a type without a TypeScript form are not checked, and a type a
constructor hides is `unknown`. A tag check narrows the value at a call site
and inside a generic function, where the parameter stays generic. `Int` and
`Float` are both `number`, and type equality such as `TypeEq a b` is not
expressed ([limits](../gadts/#limits)).

### Erased witnesses

A pure arrow parameter annotated `erased T` accepts a user-defined GADT or ADT
witness with a single statically determined, payload-free, constraint-free
constructor (`FLICK-T111` otherwise). Call sites may pass only that constructor
or forward an in-scope `erased` parameter; an erased parameter cannot be
returned, stored in runtime data, passed to a non-erased parameter, or branched
on at runtime. A single unguarded `match` arm refines indices during type
checking, and the parameter, call arguments, and match are omitted from IR
before optimization across VM, JS, Go, and WASM — including across module
interfaces (`.iface`).

```flick
kind BatchShape = Empty | Present

type Batch (s : BatchShape) a =
  | EmptyBatch : Batch Empty a
  | FilledBatch a (List a) : Batch Present a

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

head_value : erased (NonEmptyEvidence s) -> Batch s a -> a
let head_value evidence batch =
  match evidence with
  | PresentEvidence ->
    match batch with
    | FilledBatch first _ -> first
```
