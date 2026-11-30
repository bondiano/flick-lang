---
title: "GADTs"
---

In a generalized algebraic data type each constructor says which type it
builds. A `match` then learns that type in a branch: an evaluator returns
exactly what its input describes, and an expression that makes no sense does
not compile. Everything on this page runs on JavaScript and Go. The rules in
full are in [Kinds and types](../types/#gadts).

Reach for a GADT when:

1. Different constructors of one variant belong to distinct type-level states
   or capabilities.
2. A function's return type, or the type of another argument such as a
   callback, depends on which constructor was passed.
3. A container needs to hide different element types behind a witness and
   recover them dynamically without casts.

Ordinary variants are simpler and infer without extra annotations, so prefer
them when every constructor builds the same type `T a`.

## Declaring one

After `:`, a constructor names the type it builds:

```flick
type Expr a =
  | NatLit Int : Expr Int
  | BoolLit Bool : Expr Bool
  | Add (Expr Int) (Expr Int) : Expr Int
  | If (Expr Bool) (Expr a) (Expr a) : Expr a
```

`NatLit` builds an `Expr Int` and `BoolLit` an `Expr Bool`, while `If` builds
the type of its two branches. Every use is held to these types, so adding a
boolean to a number is `FLICK-T003` before anything runs:

```flick fail T003
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
bad : Expr Int
let bad = Add (NatLit 1) (BoolLit true)
```

## A branch learns the type

Matching a constructor tells the branch what `a` is, so one function returns a
different type for each input:

```flick
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
eval : forall a. Expr a -> a
let rec eval e =
  match e with
  | NatLit n -> n
  | BoolLit b -> b
  | Add x y -> eval x + eval y
  | If c t f -> if eval c then eval t else eval f
```

In the `NatLit` branch `a` is `Int`, so `n` is a result of type `a`. In the
`BoolLit` branch `a` is `Bool`. An editor shows such a value as `Int (= a)`.
`eval (If (BoolLit true) (Add (NatLit 1) (NatLit 2)) (NatLit 0))` is `3`.

## Where a signature is needed

A branch learns only under a complete signature. A top-level function always
has one, and without it `eval` is `FLICK-T004`. That also holds when no branch
relies on what it could learn:

```flick
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
is_literal : Expr a -> Bool
let is_literal e =
  match e with
  | NatLit _ -> true
  | BoolLit _ -> true
  | Add _ _ -> false
  | If _ _ _ -> false
```

Other local functions need no signature, but one that matches a value of a GADT
does: without it the type of the value is not known in the `match`, which is
`FLICK-T057`.

## A type with structure

What a branch learns may be a type made of parts:

```flick
type Two a =
  | One Int : Two Int
  | Both (Two x) (Two y) : Two (x, y)

eval_two : forall a. Two a -> a
let rec eval_two t =
  match t with
  | One n -> n
  | Both l r -> (eval_two l, eval_two r)
```

In the `Both` branch `a` is the pair `(x, y)`, so a pair is what the branch
returns. `eval_two (Both (One 1) (One 2))` is `(1, 2)`.

## No arm for what cannot be

A function that takes an `Expr Int` needs no `BoolLit` arm:

```flick
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
is_nat_literal : Expr Int -> Bool
let is_nat_literal e =
  match e with
  | NatLit _ -> true
  | Add _ _ -> false
  | If _ _ _ -> false
```

An arm for `BoolLit` here is the warning `FLICK-T010`, since it is never
reached. The `If` arm is required, because an `If` can build an `Expr Int`, and
without it the `match` is `FLICK-T009`.

## Values that share a type

The check follows a type variable across the parts of the matched value:

```flick
type Tagged a =
  | IsNat : Tagged Int
  | IsBool : Tagged Bool

agree : Tagged a -> Tagged a -> Bool
let agree x y =
  match (x, y) with
  | (IsNat, IsNat) -> true
  | (IsBool, IsBool) -> true
```

Once `x` is `IsNat`, `a` is `Int` and `y` cannot be `IsBool`, so a mixed pair is
never built: it needs no arm, and an arm for it is `FLICK-T010`. With
`Tagged a -> Tagged b` the two types may differ, and the same `match` is
`FLICK-T009`. The same holds for an existential index shared by the fields of
one constructor: a `match` on `| Packed (Tagged x) (Tagged x) : Packed` needs
only `Packed IsNat IsNat` and `Packed IsBool IsBool`, while separate `Packed`
values keep independent indices.

## Evidence that two types are one

A constructor may require two types to be equal:

```flick
type Equ a b =
  | Refl : Equ a a

coerce : Equ a b -> a -> b
let coerce eq =
  match eq with
  | Refl -> fun x -> x
```

Matching `Refl` tells the branch that `a` is `b`, so the input is already the
result and nothing happens at run time. You need not declare this type: the
core module `TypeEq` has it, as `TypeEq a b`, `Refl` and
[`TypeEq.cast`](../types/#gadts).

## Distinguishing constructors

Suppose a timezone module models standard and daylight saving zones and needs a
function that converts only standard timezones to daylight saving time. With an
ordinary variant, every constructor builds the same `PlainTimezone`, so the
function still has to handle `PlainEdt` and `PlainCdt` at run time:

```flick
type PlainTimezone =
  | PlainEst
  | PlainEdt
  | PlainCst
  | PlainCdt

convert_plain : PlainTimezone -> Result String PlainTimezone
let convert_plain tz =
  match tz with
  | PlainEst -> Ok PlainEdt
  | PlainCst -> Ok PlainCdt
  | PlainEdt -> Err "already daylight"
  | PlainCdt -> Err "already daylight"
```

Wrapping `PlainTimezone` in a second variant such as
`Daylight PlainTimezone | Standard PlainTimezone` only shifts the problem:
callers must match two layers, and invalid combinations like
`Daylight PlainEst` still type-check.

Indexing `Timezone` by uninhabited marker types separates standard and daylight
constructors in the type system while keeping them in a single variant:

```flick
type Standard
type Daylight

type Timezone a =
  | Est : Timezone Standard
  | Edt : Timezone Daylight
  | Cst : Timezone Standard
  | Cdt : Timezone Daylight

convert_to_daylight : Timezone Standard -> Timezone Daylight
let convert_to_daylight tz =
  match tz with
  | Est -> Edt
  | Cst -> Cdt
```

`convert_to_daylight` accepts only `Timezone Standard`, needs no arms for `Edt`
or `Cdt`, and rejects passing `Edt` or returning a standard timezone with
`FLICK-T003`:

```flick fail T003
# type Standard
# type Daylight
# type Timezone a =
#   | Est : Timezone Standard
#   | Edt : Timezone Daylight
#   | Cst : Timezone Standard
#   | Cdt : Timezone Daylight
bad_convert : Timezone Standard -> Timezone Daylight
let bad_convert tz =
  match tz with
  | Est -> Edt
  | Cst -> Cst
```

When a function genuinely accepts both standard and daylight zones, quantify
the index in its signature with `forall a.` (or leave `a` polymorphic in
`Timezone a -> Timezone Daylight`). Each arm refines `a` independently while
checking its result against `Timezone Daylight`:

```flick
# type Standard
# type Daylight
# type Timezone a =
#   | Est : Timezone Standard
#   | Edt : Timezone Daylight
#   | Cst : Timezone Standard
#   | Cdt : Timezone Daylight
to_daylight : forall a. Timezone a -> Timezone Daylight
let to_daylight tz =
  match tz with
  | Est -> Edt
  | Edt -> Edt
  | Cst -> Cdt
  | Cdt -> Cdt
```

A local helper that matches all four constructors needs the same polymorphic
signature right above its `let`; without one, refining an unknown scrutinee
type is `FLICK-T057`.

## Varying the return type

A GADT constructor can act as a witness that selects a function's return type.
Here `Number a` pairs a numeric payload with the type `a` that `add_numbers`
returns:

```flick
type Number a =
  | IntNum Int : Number Int
  | FloatNum Float : Number Float

add_numbers : forall a. Number a -> Number a -> a
let add_numbers x y =
  match (x, y) with
  | (IntNum m, IntNum n) -> m + n
  | (FloatNum m, FloatNum n) -> m + n

sum_ints : Int
let sum_ints = add_numbers (IntNum 1) (IntNum 2)

sum_floats : Float
let sum_floats = add_numbers (FloatNum 1.0) (FloatNum 2.0)
```

Because both arguments share `a`, `sum_ints` has type `Int`, `sum_floats` has
type `Float`, mixed arms are unreachable, and mixing `IntNum` with `FloatNum`
at a call site is `FLICK-T003`:

```flick fail T003
# type Number a =
#   | IntNum Int : Number Int
#   | FloatNum Float : Number Float
# add_numbers : forall a. Number a -> Number a -> a
# let add_numbers x y =
#   match (x, y) with
#   | (IntNum m, IntNum n) -> m + n
#   | (FloatNum m, FloatNum n) -> m + n
mixed : Int
let mixed = add_numbers (IntNum 1) (FloatNum 2.0)
```

The same pattern lets callers choose how a search reports a missing element
without forcing every call site to unwrap an `Option`. `IfNotFound item out`
relates the element type `item` to the output type `out`:

```flick
type IfNotFound item out =
  | ReturnNone : IfNotFound item (Option item)
  | DefaultTo item : IfNotFound item item
  | FailWith err : IfNotFound item (Result err item)

flexible_find : (item -> Bool)^c -> IfNotFound item out -> List item -> out
let flexible_find pred on_missing xs =
  let found = List.find pred xs
  match on_missing with
  | ReturnNone -> found
  | DefaultTo fallback -> found orelse fallback
  | FailWith err ->
    match found with
    | Some x -> Ok x
    | None -> Err err

as_option : Option Int
let as_option = [1, 2, 3] |> flexible_find (fun n -> n > 10) ReturnNone

with_default : Int
let with_default = [1, 2, 3] |> flexible_find (fun n -> n > 10) (DefaultTo 0)

as_result : Result String Int
let as_result = [1, 2, 3] |> flexible_find (fun n -> n > 10) (FailWith "missing")
```

Passing `DefaultTo 0` gives an `Int` directly, `ReturnNone` gives `Option Int`,
and `FailWith "missing"` gives `Result String Int`, all from one implementation.

## Hiding and recovering types

When a type variable appears in a constructor's fields but not in the result
type after `:`, the constructor hides that type existentially. Pairing the
hidden value with a GADT witness lets heterogeneous values share one list and
recover their exact types when matched:

```flick
type NumTy a =
  | IntTy : NumTy Int
  | FloatTy : NumTy Float

type AnyNum =
  | AnyNum (NumTy a) a : AnyNum

type AnyNumList =
  | AnyNumList (NumTy a) (List a) : AnyNumList

batches : List AnyNumList
let batches = [
  AnyNumList IntTy [1, 2, 3],
  AnyNumList FloatTy [1.0, 2.5, 3.5],
]

sum_batch : AnyNumList -> AnyNum
let sum_batch batch =
  match batch with
  | AnyNumList IntTy xs ->
    AnyNum IntTy (List.fold_left (fun acc x -> acc + x) 0 xs)
  | AnyNumList FloatTy xs ->
    AnyNum FloatTy (List.fold_left (fun acc x -> acc + x) 0.0 xs)

format_num : AnyNum -> String
let format_num num =
  match num with
  | AnyNum IntTy n -> show n
  | AnyNum FloatTy n -> show n

totals : List String
let totals = batches |> List.map sum_batch |> List.map format_num
```

In `AnyNumList IntTy xs`, matching `IntTy` refines the hidden element type to
`Int`, so `xs` is a `List Int` and folds from `0`. In `AnyNumList FloatTy xs`,
`xs` is a `List Float` and folds from `0.0`. `sum_batch` packs the sum back
with its witness into `AnyNum`, and `format_num` recovers the type again to
format `["6", "7"]` without unsafe casts.

## Typed event bindings

Host APIs often multiplex distinct events and callback signatures through one
method such as `stream.on(event, handler)` (see [Foreign functions](../ffi/)).
Writing a separate wrapper per event works, but duplicates boilerplate for
every event name:

```flick
type Readable
type Writable
type Stream mode

untagged type Chunk =
  | Str String
  | Bytes (List Byte)

on_raw : Stream mode -> String -> (a ->{} Unit) ->{} Unit
foreign on_raw from "./stream.mjs" "on"
  arity 3
  this

on_pipe : (Stream Readable ->{} Unit) -> Stream Writable ->{} Unit
let on_pipe handler stream = on_raw stream "pipe" handler

on_end : (Unit ->{} Unit) -> Stream Readable ->{} Unit
let on_end handler stream = on_raw stream "end" handler

on_data : (Chunk ->{} Unit) -> Stream Readable ->{} Unit
let on_data handler stream = on_raw stream "data" handler
```

A two-parameter GADT `Event mode callback` ties each event both to the stream
capability (`Readable` or `Writable`) that emits it and to the exact callback
type its listener receives, collapsing the public API to one `on` function:

```flick
type Readable
type Writable
type Stream mode

untagged type Chunk =
  | Str String
  | Bytes (List Byte)

type Event mode callback =
  | Pipe : Event Writable (Stream Readable ->{} Unit)
  | End : Event Readable (Unit ->{} Unit)
  | Data : Event Readable (Chunk ->{} Unit)

on_raw : Stream mode -> String -> (a ->{} Unit) ->{} Unit
foreign on_raw from "./stream.mjs" "on"
  arity 3
  this

pipe_to : Stream Writable -> Stream Readable ->{} Unit
foreign pipe_to from "./stream.mjs" "pipeTo"
  arity 2

on : forall mode callback. Event mode callback -> callback -> Stream mode ->{} Unit
let on ev handler stream =
  match ev with
  | Pipe -> on_raw stream "pipe" handler
  | End -> on_raw stream "end" handler
  | Data -> on_raw stream "data" handler

chunk_text : Chunk -> String
let chunk_text chunk =
  match chunk with
  | Str text -> text
  | Bytes bytes -> show (List.length bytes) ++ " bytes"

connect : (String ->{} Unit) -> Stream Readable -> Stream Writable ->{} Unit
let connect log reader writer =
  writer |> on Pipe (fun src -> src |> on End (fun () -> log "ended"))
  reader |> on Data (fun chunk -> log (chunk_text chunk))
  reader |> pipe_to writer
```

`Pipe` demands a `Stream Writable` and types `src` in its callback as
`Stream Readable`, so `src |> on End …` checks without annotations. Subscribing
a `Stream Writable` to `Data` (or supplying a callback with the wrong
parameter type) fails at compile time with `FLICK-T003`:

```flick fail T003
# type Readable
# type Writable
# type Stream mode
# untagged type Chunk =
#   | Str String
#   | Bytes (List Byte)
# type Event mode callback =
#   | Pipe : Event Writable (Stream Readable ->{} Unit)
#   | End : Event Readable (Unit ->{} Unit)
#   | Data : Event Readable (Chunk ->{} Unit)
# on_raw : Stream mode -> String -> (a ->{} Unit) ->{} Unit
# foreign on_raw from "./stream.mjs" "on"
#   arity 3
#   this
# on : forall mode callback. Event mode callback -> callback -> Stream mode ->{} Unit
# let on ev handler stream =
#   match ev with
#   | Pipe -> on_raw stream "pipe" handler
#   | End -> on_raw stream "end" handler
#   | Data -> on_raw stream "data" handler
wrong_stream : Stream Writable ->{} Unit
let wrong_stream writer = writer |> on Data (fun _ -> ())
```

## Type equality

Row expressions are compared by their meaning throughout a type, including
inside invariant containers. Reordering services, repeating the same service
or grouping unions differently preserves the type.

```flick
service Log =
  line : String ->{} Unit

service Clock =
  now : Unit ->{} Int

same : Ref (Eff {Log, Clock} none Unit) -> Ref (Eff {Clock, Log} none Unit)
let same cell = cell
```

The reference still has one content type. Equality does not allow widening
the requirements or errors of a computation stored in it:

```flick fail T003
# service Log =
#   line : String ->{} Unit
# service Clock =
#   now : Unit ->{} Int
widen : Ref (Eff {Log} none Unit) -> Ref (Eff {Log, Clock} none Unit)
let widen cell = cell
```

The same distinction applies to nominal arguments and record fields. Type equality preserves service identities and their type
arguments, pure/runtime stages, regions and foreign contracts. It does not
make different nominal declarations interchangeable. See [kinds and types](../types/) and
[effects](../effects/).

A GADT branch's unification problem also uses type equality: a different
presentation of the same row cannot make a branch impossible. Patterns can
also [refine service, error and capture row indices](#row-indices).
Region identities remain rigid.

These are shared language rules for JS and Go. A backend receives the checked
program; its output representation does not choose a different type equality.

## Row indices

A constructor result can fix or relate indices of kind `ServiceRow`,
`ErrorRow` or `CaptureRow`. A `match` branch checks its body under those
equations. The function still needs a complete signature.

```flick
service Db =
  get : Int ->{} Int

type Cmd (r : ServiceRow) a =
  | Value a : Cmd none a
  | Read Int : Cmd {Db} Int

run : Cmd r a ->{r} a
let run command =
  match command with
  | Value value -> value
  | Read key -> Db.get key
```

The equation in the `Read` branch permits `Db`. It preserves the runtime
stage: even a call whose requirements become empty remains a runtime call.
Refinement cannot make the same implementation a pure function.

```flick fail E001
# service Db =
#   get : Int ->{} Int
# type Cmd (r : ServiceRow) =
#   | Read Int : Cmd {Db}
pure : Cmd r -> Int
let pure command =
  match command with
  | Read key -> Db.get key
```

An equation can have several residuals. In this example `s` may be empty
or contain `Db`; the branch proves that every allowed `s` fits `{Db}`.
It does not choose an empty residual.

```flick
# service Db =
#   get : Int ->{} Int
type Packed (r : ServiceRow) =
  | Packed (Eff s none Int) : Packed {Db | s}

unpack : Packed {Db} ->{Db} Int
let unpack packed =
  match packed with
  | Packed work -> await work
```

Exhaustiveness keeps these equations while checking the other parts of a
tuple. Here the first part proves that `r` contains `Db`, so `Empty` cannot
occur in the second part:

```flick
# service Db =
#   get : Int ->{} Int
type Includes (r : ServiceRow) (s : ServiceRow) =
  | Includes : Includes r {Db | r}

type RowCmd (r : ServiceRow) =
  | Empty : RowCmd none
  | WithDb Int : RowCmd {Db}

read_value : (Includes r r, RowCmd r) -> Int
let read_value pair =
  match pair with
  | (Includes, WithDb value) -> value
```

Hidden residuals of separate constructor occurrences remain independent.
Only their shared outer indices relate the parts of the value.

The same reasoning applies to error rows. Local handlers remove the
requirements they cover before the surrounding signature is checked.
Equations stay inside the branch, including checks deferred until the
declaration ends. Service and error arguments remain invariant: knowing
that a row contains `Store String` never permits `Store Int`.

Capture indices can relate the permitted captures of values:

```flick
type Share (c : CaptureRow) (d : CaptureRow) =
  | Share : Share c c

share : Share c d -> (Unit -> Int)^c -> (Unit -> Int)^d
let share proof callback =
  match proof with
  | Share -> callback
```

This does not identify distinct regions. Parameters of kind `Region` and
record-row parameters must still be passed as variables, and patterns do
not learn a new region identity. Refinement also preserves the existing
rules for handlers, foreign calls and mutable references.

These rules are shared by JS and Go. [Type equality](#type-equality)
and the [limits](#limits) below are the other constraints on a refining branch.

## Limits

- Only an arm of a `match` learns a type. The pattern of a `let`, of a parameter
  or an alternative of an or-pattern does not, and each is `FLICK-T058`.
- Patterns do not identify different regions (`FLICK-T058`).
  [Service, error and capture row indices](#row-indices) can be refined.
- In a `.d.ts` file a constructor whose result fixes a parameter to a closed
  type, such as `NatLit Int : Expr Int`, is a case only of the instances that
  admit that type: `Expr<boolean>` is not an `Expr<number>`, and a `switch` on
  the `_tag` of an `Expr<number>` is exhaustive without `BoolLit`. An index with
  a type variable, such as `If … : Expr a`, a row index and a type without a
  TypeScript form are not checked, and a type a constructor hides is `unknown`.
  At a call site TypeScript infers `number` for `eval$(NatLit(1))`. Inside a
  generic function a tag check narrows the value and its fields, but the
  parameter stays generic, so a branch casts its result. `Int` and `Float` are
  both `number`, so `Expr<number>` also admits a case that fixes `Float`, and
  equality such as `Refl : Equ a a` is not expressed.
- Lean proves the row-index rules by examples
  (`formal/Formal/GadtRowExamples.lean`): membership from absorption,
  inclusion for every residual, exclusion by subtraction, transport of capture
  equality, and that choosing the empty residual would lose a solution. There
  is no general soundness proof for parameterized row indices, and the
  examples do not certify the checker's algorithm, which tests compare with
  the reference model (`docs/formal/gadt-rows.md`).
