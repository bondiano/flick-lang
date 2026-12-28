---
title: Flick in Y Minutes
description: Read a Flick program, follow its types and effects, and explore the tools and libraries through short examples.
---

From a list of stations to a command-line app, one example at a time.
Try expressions in the [REPL](../../repl/) and modules in the
[playground](../../play/). For examples with extra packages, [start a project](../getting-started/#a-project).

[1–7. Basics](#1-read-a-flick-file) · [8–13. Types and modules](#8-data-types-and-their-representation) · [14–20. Effects and resources](#14-dependent-and-independent-steps) · [21–27. Interop and tools](#21-foreign-functions)

## 1. Read a Flick file

```flick
module App.Trip exposing (route)
import String as S exposing (trim)

/// route [" Oslo ", "Bergen"] == "Oslo → Bergen"
route : List String -> String
let route stops =
  let names = List.map trim stops   // ["Oslo", "Bergen"]
  S.join " → " names
```

In `src/App/Trip.fl`, the header exports `route`. The import gives `String` a short name and makes `trim` available on its own.

Names like `route` and `_count` start with a lowercase letter or underscore. Modules, types and constructors start with a capital. Write top-level declarations in column one and indent blocks with spaces. Write a function’s signature above its definition. The last expression in the body supplies the result.

Use `//` to comment a line, `///` for `flick doc` and `/* … /* … */ … */` for nested comments.

[Imports](../../reference/modules/#imports) · [Names](../../reference/syntax/#names) · [Layout](../../reference/syntax/#layout) · [Signatures](../../reference/types/#signatures) · [Comments](../../reference/syntax/#whitespace-and-comments) · [Exports](../../reference/modules/#exports)

## 2. Literals and operators

Without a more specific context, `3` is an `Int` and `3.0` a `Float`. Suffixes fix the type. Fixed-width integers wrap on overflow.

```flick
let seats = 1_000 + 0x10 + 0o10 + 0b10   // 1026
let wide = 10n ** 20n                    // BigInt
let metres = (3 : Float) * 1.5           // 4.5
let bytes = 255u8 + 1u8                  // 0u8
let scale = (1e-3, 0.5f32, -2i64)
let fare = 2 + 3 * 2 ** 2                // 14
let share = (fare / 3, fare % 3)         // (4, 2)
let sold = false
let valid = not sold && (fare <= 20 || seats >= 2_000)   // true
let same = (fare == 14, fare != 0)       // (true, true)
let inverted = List.map not [true, false]  // [false, true]
```

Signed and unsigned widths are 8, 16, 32 and 64 bits (`i8` through `i64`, `u8` through `u64`). Use explicit conversions between numeric types. A single-line string interpolates values via `Display`. Raw strings keep backslashes, and triple quotes strip common indentation.

```flick
let stop = "Oslo"
let ticket = "\{stop} " ++ "\{2 + 1}\n"   // "Oslo 3\n"
let arrow = "\u{2192}"                    // "→"
let path = r"C:\trips"
let quoted = r#"say "hi""#
let board = """
  Oslo
  Bergen
  """
```

[Numbers and conversions](../../reference/numbers/#numeric-types) · [Strings](../../reference/syntax/#string-literals) · [Precedence](../../reference/syntax/#operator-table)

## 3. Bindings and branches

A plain `let` must match. With `else`, a mismatch supplies the result of the current block. Here the outer function still runs the final line.

```flick
seat_label : Option Int -> String
let seat_label seat =
  let label : String =
    let Some n = seat else "?"
    let pad x = if x < 10 then "0" ++ show x else show x
    pad n
  "A" ++ label

let labels = (seat_label None, seat_label (Some 4))   // ("A?", "A04")
```

A statement before the result must return `Unit` (`()`). Without `else`, an `if` must also return `Unit`. Use `ignore` to discard a value.

A route can have no stops. The result type `Option String` tells callers to expect that case. Here `else` returns `None` from the function itself. The standard library provides the same operation as `List.head`.

```flick
first : List String -> Option String
let first stops =
  let [name, ..._] = stops else None
  Some name

let starts = (first [], first ["Oslo", "Bergen"])   // (None, Some "Oslo")
```

[Blocks](../../reference/bindings/#blocks) · [Early fallback](../../reference/bindings/#pattern-matching-with-let--else) · [Patterns](../../reference/types/#patterns)

## 4. Functions and callbacks

Arguments follow the function, separated by spaces. Supply fewer arguments to get a function back. In a `.fl` file, put one `_` in a call to leave a particular argument open. In the [REPL](../../reference/repl/#phrases-declarations-and-let), `_` in that position asks for the missing argument’s type.

```flick
tag : String -> String -> String -> String
let tag left text right = left ++ text ++ right

open_tag : String -> String -> String
let open_tag = tag "["
let code = open_tag "4A" "]"            // "[4A]"

let seat = "4A" |> tag "[" _ "]"     // "[4A]"
let gate = tag "(" _ ")" <| "12"     // "(12)"
```

Parentheses turn operators and expressions with holes into functions. Numbered parameters start at `_1`, with no gaps. Repeat a number to reuse the same argument. `(- x)` negates `x`. To subtract `x` from another value, write `(_ - x)`. In a composition, `>>` runs the left function first and `<<` the right one.

```flick
let prices =
  let double = (* 2)
  let next = (+ 1)
  let after = double >> next
  let before = double << next
  (after 3, before 3)                  // (7, 8)

let totals = List.map (fun (x, y) -> x + y) [(1, 2)]  // [3]
let sections = ((-) 8 3, (8 -) 3, (/ 2) 8)   // (5, 5, 4)
let signs = ((- 3), (_ - 3) 8)            // (-3, 5)
let gaps = ((_2 - _1) 3 8, (_1 * _1) 4)      // (5, 16)
let point = (_, 0) 7                        // (7, 0)
```

With `use`, the rest of the block becomes the callback. Use `use a b <- f` for two parameters or `use <- f` for a callback that takes `()`. Mark self-recursion with `let rec` and put mutually recursive functions in one `rec` group. Polymorphic recursion needs an explicit `forall` binding every type variable.

```flick
with_stop : (String -> a) -> a
let with_stop f = f "Oslo"

greet : Unit -> String
let greet () =
  use stop <- with_stop
  "Hello, " ++ stop           // "Hello, Oslo"

sum : List Int -> Int
let rec sum xs =
  match xs with
  | [] -> 0
  | [x, ...rest] -> x + sum rest

rec {
  even : List a -> Bool
  let even = fun
    | [] -> true
    | [_, ...xs] -> odd xs

  odd : List a -> Bool
  let odd = fun
    | [] -> false
    | [_, ...xs] -> even xs
}
```

An immediately applied lambda can infer its parameter type from the argument, as in `(fun h -> h ()) greet`. By default, [`FLICK-T097`](../../reference/errors/flick-t097/) requires a shorter equivalent form when one exists. For example, `fun x -> x` becomes `identity`.

[Application, sections and `use`](../../reference/syntax/#expressions) · [Pipes and composition](../../reference/numbers/#operators) · [Recursion](../../reference/bindings/#recursion)

## 5. Collections, tuples and records

A range gives a lazy `Seq Int`. Brackets collect a finite range into a `List`. A tuple can mix types.

```flick
let legs = [1..3] ++ [4, 5]               // [1, 2, 3, 4, 5]
let seats = [0..<3]                       // [0, 1, 2]
let more = Seq.take 2 (6..) |> Seq.to_list // [6, 7]
let row = ("Oslo", 3, true)
let (city, (number : Int), _) = row
```

Record spread copies fields. In an ordinary record, a later spread or field can override a field, even changing its type. Writing a label explicitly twice is an error. A leading dot builds an accessor. A `.?` step reads through `Some` or makes the whole path `None`.

```flick
let trip = { id = 1; stop = Some { name = "Oslo" } }
let copy = { ...trip; id = "IC1"; seats = 20 }

let ids = (trip.id, copy.id)              // (1, "IC1")
let city = trip.stop.?name                // Some "Oslo"
let names = List.map .stop.?name [trip]   // [Some "Oslo"]
let count = (_.seats + 1) copy            // 21
```

[Ranges](../../reference/syntax/#operator-table) · [Records and optional paths](../../reference/types/#records) · [Collections](../../reference/collections/)

## 6. Variants and patterns

`match` tries branches in order. Alternatives separated by `|` must bind the same names. A guard (`when`) can fail, so unguarded branches must cover all inputs.

```flick
type Ride = Train { line : String; seats : Int } | Bus Int | Walk

describe : Ride -> String
let describe ride =
  match ride with
  | Train { seats = 0 } | Bus 0 -> "full"
  | Train { line; seats = n } when n < 5 -> line ++ "!"
  | Train { line } -> line
  | Bus _ -> "bus"
  | Walk -> "walk"

let alert = describe (Train { line = "IC"; seats = 2 })  // "IC!"
```

In a `fun` clause, `x, y` matches two curried arguments and `(x, y)` matches one pair. List patterns can require an exact length or capture a tail.

```flick
pick : List (Option String) -> String -> String
let pick = fun
  | [Some name], _ -> name
  | [None, Some name, ..._], _ -> name
  | _, fallback -> fallback

let chosen = pick [None, Some "Bergen"] "Oslo"   // "Bergen"
```

[Patterns](../../reference/syntax/#patterns) · [Function clauses](../../reference/syntax/#functions-with-pattern-matching-clauses) · [Exhaustiveness](../../reference/types/#patterns)

## 7. Iteration and loops

`for … yield` builds a lazy sequence. Put it in brackets for an eager list. An input that misses the pattern skips the iteration.

```flick
let squares = for {
  n <- 1..5
  let square = n * n
  if square > 9
} yield square

let values = Seq.to_list squares                              // [16, 25]
let found = [for Some x <- [None, Some 2] yield x]           // [2]
let pairs = [for a <- 1..2; b <- 1..2 if a < b yield (a, b)] // [(1, 2)]
```

`for … do` and `while` run in place and return `()`. A `loop` takes its result from `break`. A label lets an inner loop exit an enclosing loop with `break 'rows` or advance it with `continue 'rows`.

```flick
first_open : List (List Int) -> Option Int
let first_open rows =
  let mut found = None
  'rows: for row <- rows do
    for n <- row do
      if n <= 0 then continue
      found = Some n
      break 'rows
  found

let available = first_open [[0], [3, 5]]    // Some 3

countdown : Int -> Int
let countdown start =
  let mut n = start
  while n > 0 do n = n - 1
  n

digits : Int -> Int
let digits value =
  let mut n = value
  let mut count = 1
  loop {
    if n > -10 && n < 10 then break count
    n = n / 10
    count = count + 1
  }
```

[Comprehensions](../../spec/04-higher-order/#do-for-and-comprehensions) · [Variables](../../reference/bindings/#variables) · [Loops and labels](../../reference/bindings/#local-loops)

## 8. Data types and their representation

An alias gives a shape another name. A constructor creates a value of a distinct type. A recursive type can contain smaller values of itself.

```flick
type alias Point = { x : Int; y : Int }
type Path = End | Step Point Path
  deriving Eq, Show

origin : Point
let origin = { x = 0; y = 0 }
let path = Step origin End            // Path

opaque type Secret = Secret String
opaque type alias Key = { raw : String }
type Handle

@label gauge
unboxed type Seconds = Seconds Float
untagged type Lookup = ByName String | ByNumber Float
untagged type Method = Get = "GET" | Post = "POST"
untagged type Level = Low = 1 | High = 2

let verb = Method.value Get           // "GET"
let methods = Method.all              // [Get, Post]
let parsed = Level.parse 2            // Ok High
```

Outside its module, `opaque` hides the representation. `Handle` declares a type without constructors. In JS, `Seconds` is its one field. An untagged union needs distinguishable representations, and a literal enum uses distinct strings or integers. The `@label` attribute lets top-level values of that type keep their `Module.name` at runtime. It does not apply to functions.

[Declarations](../../reference/syntax/#declarations) · [Representations and enums](../../reference/codegen/#values) · [Attributes](../../reference/syntax/#attributes)

## 9. Polymorphism and record rows

An exported function needs a signature (private top-level helpers infer their types unless `[lint] require-signatures = "all"` is set). Only pure bindings can be generalized. The result of an effectful call and the contents of a single cell each keep one type. Try one function at two types in the same expression.

```flick
pair : (forall a. a -> a) -> (Int, Bool)
let pair = (_1 7, _1 true)

example : Unit -> (Int, Bool)
let example () =
  let keep = identity
  pair keep                          // (7, true)

name : forall r. { name : String | r } -> String
let name person = person.name

type alias User = { name : String; id : Int }
let who = name { id = 2; name = "Ada" }  // "Ada"

by_label : Record.HasField "name" r String => r -> String
let by_label = Record.get (Record.label : Record.Label "name") _

type Patch : Type -> Type
type let Patch = Row.MapTypes Option

patch : Patch User
let patch = { name = Some "Ada"; id = None }
```

A closed record requires exactly its fields. The tail `r` accepts the rest. `Record.HasField` expresses a requirement on one field. `Row.MapTypes` transforms each field type while keeping the labels.

During editing, `_` in a signature asks for the inferred type. For instance, `swap : (Int, Bool) -> _` lets the body determine the result. A type-level `todo` blocks the build.

[Signatures](../../reference/types/#signatures) · [Generalization](../../reference/bindings/#generalization) · [Higher rank](../../reference/types/#functions-and-higher-rank) · [Records](../../reference/types/#records) · [Row constraints](../../reference/classes/#row-primitives) · [Row functions](../../reference/classes/#computing-a-record-type)

## 10. Kinds, computation on types and GADTs

A kind describes what a type expression can stand for. `List` takes a type, while `Tag` takes a natural number.

```flick
type alias Wrapped (f : Type -> Type) a = { value : f a }
kind Tree k = Leaf k | Fork (Tree k) (Tree k)
type Glyph : (Char, Symbol)
type let Glyph = ('λ', "lambda")
type Next : Int -> Int
type let Next n = (n + 1) % 4        // Next (-2) = 3

type Tag (n : Nat) = Tag

type Size : forall k. List k -> Nat
type let rec Size xs =
  match xs with
  | [] -> 0
  | [_, ...rest] -> 1 + Size rest

limit : Tag (Size ["red", "blue"]) -> Tag 2
let limit = identity

kind Truth = Yes | No
type Storage : Nat -> Type
type let Storage n =
  let fits = fun x -> x <= 255
  if fits n then UInt8 else Int
```

Each recursive call to `Size` consumes a shorter list. The checker reduces `Storage 9` to `UInt8`. A GADT constructor can fix a result index. Here `Ready` excludes `Missing`, so the second match needs just one arm. The compiler drops the `erased` witness and its match before execution.

```flick
kind State = Empty | Full
type Slot (s : State) a =
  | Missing : Slot Empty a
  | Filled a : Slot Full a
type Ready (s : State) =
  | Yes : Ready Full

read : erased (Ready s) -> Slot s a -> a
let read evidence slot =
  match evidence with
  | Yes ->
    match slot with
    | Filled x -> x

let answer = read Yes (Filled 42)      // 42
```

[`Refl`](../../reference/gadts/#evidence-that-two-types-are-one) tells the checker that `a` and `b` are the same type. A GADT can also refine [row indices](../../reference/gadts/#row-indices) of kind `ServiceRow`, `ErrorRow` or `CaptureRow`.

```flick
import TypeEq exposing (TypeEq(..))

convert : TypeEq a b -> a -> b
let convert = fun
  | Refl -> identity
```

[Kinds](../../reference/types/#kinds) · [Type-level functions](../../reference/syntax/#types-rows-and-kinds) · [GADT refinement](../../reference/gadts/#a-branch-learns-the-type) · [Erased witnesses](../../reference/types/#erased-witnesses)

## 11. Classes, instances and dictionaries

The dependency `c -> a` means a container determines its element type. A superclass supplies an existing operation. An instance can use or replace a default method.

```flick
class Eq a => Sample c a | c -> a =
  first : c -> a
  begins : c -> a -> Bool
  let begins xs x = first xs == x

type Duo a = Duo a a
instance Eq a => Sample (Duo a) a =
  let first (Duo x _) = x

let matched = begins (Duo 3 4) 3      // true

same : (forall x. Eq x => Eq (f x), Eq a) =>
  f (Option a) -> f (Option a) -> Bool
let same = (==)

type Printable =
  | Show a => Print a : Printable

render : Printable -> String
let render = fun
  | Print x -> show x
```

The constraint on `same` says that `f` preserves equality for every element type with `Eq`. A `Print` value stores the `Show` dictionary with the hidden value, so the branch can call `show`.

```flick
unboxed type Seconds = Seconds Int
unboxed type Minutes = Minutes Int
  deriving Eq, Show

@implicit
instance Into Minutes Seconds =
  let into (Minutes n) = Seconds (60 * n)

wait : Seconds
let wait = Minutes 2                  // Seconds 120

unboxed type Total = Total Int
instance Semigroup Total =
  let combine (Total a) (Total b) = Total (a + b)

unboxed type Visits = Visits Int
  deriving Eq, Show
  deriving Semigroup via Total

let sum = combine (Visits 1) (Visits 2)   // Visits 3
```

`@implicit` allows one unambiguous conversion when both types are known. `via` reuses a strategy with a compatible representation. An instance must be unique and belong to the package of its class or a qualifying type. For a structural representation, `deriving Generic` supplies `to_rep` and `from_rep`.

If two quantified constraints fix different element types for the same container, resolution fails with `FLICK-C003`. Reordering the constraints has no effect.

A second signature can constrain just the default method. Here `Show` is needed only when an instance takes the default. [`CallSite`](../../reference/classes/#call-sites) supplies the caller's location.

```flick
import CallSite exposing (CallSite)

class Label a =
  label : a -> String
  label : Show a => a -> String
  let label = show

instance Label Int

trace : (CallSite, Label a) => a -> String
let trace x = CallSite.place ++ " " ++ label x
```

[Dependencies](../../reference/classes/#classes) · [Defaults](../../reference/classes/#instances) · [Quantified constraints](../../reference/classes/#quantified-constraints) · [Resolution](../../reference/classes/#resolution) · [Conversions](../../reference/classes/#implicit-conversions) · [Deriving](../../reference/classes/#deriving) · [Strategies](../../reference/classes/#deriving-via-a-strategy) · [Dictionaries](../../reference/classes/#dictionaries-in-values)

## 12. Contracts, proofs and laws

`flick check` rejects `spend 10 12` because `12 <= 10` is false. To [verify the contract](../../reference/proofs/#function-contracts) for all allowed inputs, run `flick prove`. Neither clause adds a runtime check.

```flick
spend : Int -> Int -> Int
let spend balance cost
where
  require (0 <= cost && cost <= balance)
  ensure (fun left -> 0 <= left && left <= balance)
=
  balance - cost

type Coins (n : Nat) = Coins
proof change where same_type (Coins (1 + 2)) (Coins 3) = refl
proof certain where holds true = refl

proof lift (x : a) (y : a) (h : equal x y)
where equal (Some x) (Some y) = cong (fun z -> Some z) h
```

A premise such as `h` lets `cong` lift an equality through a function. A class law states a goal. To certify an instance, prove its laws and name the lemmas in a `lawful` bundle. The compiler checks and erases proofs. A proof applies to the definitions it checked. It gives no guarantee about the runtime itself.

```flick
class Flip a =
  flip : a -> a
  law twice (x : a) where equal (flip (flip x)) x

type Side = Heads | Tails
instance Flip Side =
  let flip = fun
    | Heads -> Tails
    | Tails -> Heads

proof back (s : Side) where equal (flip (flip s)) s =
  match s with
  | Heads -> refl
  | Tails -> refl

proof sides where lawful Flip Side = { twice = back }

still : Flip.Dict Side
let still = Flip.dictionary { flip = identity }

proof fixed (x : Side) where equal (identity (identity x)) x = refl
proof still_law where lawful Flip Side from still = { twice = fixed }
```

The two bundles certify different implementations. The first uses the instance, the second the explicit dictionary `still`. Use `symm` to reverse an equality, `trans` to chain two, and `funext` to prove that functions agree on every input.

[Contracts](../../reference/syntax/#declarations) · [Computed indices](../../reference/proofs/#computed-indices) · [Proof rules](../../reference/proofs/#rules) · [Laws](../../reference/proofs/#laws-and-bundles) · [Named dictionaries](../../reference/proofs/#named-dictionaries) · [Proof modules](../../reference/proofs/#proof-modules-and-flick-prove)

## 13. Modules and abstract types

`src/App/Keys.fl` defines `App.Keys`. The header lists its exports. An inline module sees earlier definitions in its parent. Other files cannot import the child.

```flick
module App.Keys exposing (Source, packed, item, answer)

type module Source =
  type Key
  value : Key
  size : Key -> Int

module Local exposing (Key, value, size) =
  type alias Key = String
  value : Key
  let value = "Ada"
  size : Key -> Int
  let size = String.length

packed : Module Source
let packed = pack Local as Source

item : exists K : Source. K.Key
let item = unpack packed as K in K.value

answer : Int
let answer = unpack item as K, x in K.size x   // 3
```

Each `unpack` opens a fresh abstract type. The existential `item` keeps the witness alongside the value, so its own `size` still accepts it.

```flick
module App.Facade exposing (module App.Keys, Factory, Input, Output)
import App.Keys

type module Input =
  type Key

type module Output =
  type Value
  value : Value

type module Factory =
  (S : Input) -> Output with type Value = S.Key
```

Use `private module` to restrict imports to the package. Use `import App.Keys as K` for a short name, `exposing (Side(..))` for a type and its exported constructors or `exposing (..)` for all exports. Re-export a module by its original path.

Loading a module evaluates top-level values. Their initializers must be pure. A local binding can shadow an imported name. Qualify an ambiguous name with its module.

A parameterized file can start with `module App.Make(S : App.Keys.Source) : Output` and declare its result contract `Output` in the same file. A named application such as `module A = App.Make(App.Input)` is static. A second application gets fresh abstract result types. `with type` makes an equality visible to clients.

`(A : Input, B : Input)` takes both modules at once. Separate groups `(A : Input)(B : Input)` allow partial application. An anonymous module function looks like `module (K : Input) -> Make(K)`. An alias `module Narrow : Factory = F` exposes only the members of `Factory`.

A contract can require an existing class or service by name, as in `class Eq = Prelude.Eq` or `service Clock = Time.Clock`. Here `Table` requires a nested module, a local dictionary for its keys and a proof about that very dictionary.

```flick
class KeyEq a =
  equal_key : a -> a -> Bool
  law reflexive (x : a) where holds (equal_key x x)

type module Keys =
  type Key
  eq : KeyEq.Dict Key
  instance KeyEq Key from eq
  proof laws where lawful KeyEq Key from eq

type module Table =
  module K : Keys
  lookup : K.Key -> Option String
```

If a syntax error leaves a module [incomplete](../../reference/modules/#incomplete-modules), its valid exports still have types. The error still prevents a build.

[Imports](../../reference/modules/#imports) · [Exports](../../reference/modules/#exports) · [Inline modules](../../reference/modules/#inline-modules) · [Parameters](../../reference/modules/#module-contracts-and-parameterized-modules) · [Higher-order signatures](../../reference/modules/#higher-order-module-signatures) · [Packing](../../reference/modules/#packed-modules-and-existential-results) · [Initialization](../../reference/modules/#initialization-and-entry-modules) · [Names in scope](../../reference/modules/#shadowing-and-ambiguity)

## 14. Dependent and independent steps

In a `do` block, `<-` passes the value inside the context to the next step. The pattern must always match. The `if` guard uses `Alternative` to skip the rest. With `Option`, either a missing seat or a failed guard gives `None`.

```flick
seat_index : Option Int -> Option Int
let seat_index requested = do {
  seat <- requested
  if seat > 0
  pure (seat - 1)
}

let aisle = seat_index (Some 4)   // Some 3
let lobby = seat_index (Some 0)   // None
```

With `and`, neither binding can use the other. The group below only needs `Applicative` because `pure` comes next. A step that depends on the pair needs `Monad`. Independence alone doesn't start parallel work.

```flick
pair : Applicative f => f a -> f b -> f (a, b)
let pair left right = do {
  x <- left and y <- right
  pure (x, y)
}

let ticket = pair (Some "A") (Some 4)    // Some ("A", 4)
let rows = pair ["A", "B"] [1, 2]
// [("A", 1), ("A", 2), ("B", 1), ("B", 2)]
```

[Bindings and guards](../../reference/syntax/#expressions) · [`do`, `for` and comprehensions](../../spec/04-higher-order/#do-for-and-comprehensions)

## 15. When does the work run?

Each arrow marks one stage. `a -> b` is pure. Calling `a ->{r; e} b` needs services `r` and can raise errors `e`. `none` is an empty row. A call through `->{}` is still effectful.

```flick
import Ref

next : Ref Int -> Unit ->{State} Int
let next cell () =
  Ref.set cell (Ref.get cell + 1)
  Ref.get cell

twice : ~(Eff r e Int)^c ->{r; e} (Int, Int)
let twice = (await _1, await _1)

readings : Unit ->{State} ((Int, Int), Int, Int)
let readings () =
  let lazy mut seed = 100
  seed = 0
  let tick = next (Ref.make (await seed))
  let pair = twice (tick ())          // (1, 2)
  let cached = lazy { tick () }
  (pair, await cached, await cached)   // ((1, 2), 3, 3)
```

When you call `twice` by name, `~` wraps `tick ()` in `task { … }`. Each `await` runs that task again. A `lazy` cell shares the first settled outcome. Interruption resets it. `let lazy x = …` keeps the cell local to this function. With `let lazy mut x = …`, assigning before the first read skips the initializer.

```flick
force : Awaitable t r e a => t ->{r; e} a
let force value = await value

sequence : Eff r e a -> Eff s f b ->{r + s; e + f} (a, b)
let sequence a b = (await a, await b)
```

`a ->{Atom.Read} b` runs synchronously. An explicit wait such as `Fiber.join` needs `Async`. `await` dispatches through `Awaitable` for `Eff`, `Lazy` and your own instances. `+` joins rows, counting duplicates once.

[Stages](../../reference/effects/#stages) · [Sync](../../spec/01-direct-calls/#sync-stages) · [Suspended arguments](../../reference/effects/#task-and-await) · [Awaitable](../../reference/effects/#awaitable) · [Lazy cells](../../reference/effects/#lazy) · [Async](../../reference/effects/#what-may-suspend-async)

## 16. Missing values and typed errors

On an `Option`, `?` returns `None` early from an option-returning function. `orelse` evaluates the fallback only for `None`.

```flick
add : Option Int -> Option Int -> Option Int
let add a b = Some (a? + b?)

let total = add (Some 3) None orelse 0    // 0
```

A `Result` stores success or failure as data. Here `?` on a `Result` raises its `Err` as a typed failure, like `from_result`. `result` runs the block now and turns typed failures back into data.

```flick
type error Empty
type error Short = Short Int

check : String ->{; Empty, Short} String
let check text =
  let input : Result Empty String = if text == "" then Err Empty else Ok text
  let name = input?
  if String.length name < 3 then Fail.fail (Short 3) else name

inspect : String ->{} Result (Errors {Empty, Short}) String
let inspect text = result { check text }

guest : String ->{; Short} String
let guest text = check text catch
  | Empty -> "guest"

label : String ->{} String
let label text =
  try guest text with
  | Short n -> "min: \{n}"
```

An unguarded arm covering an entire error removes it from the row. `catch` handles only typed errors. Defects and interruption pass through `result` and `catch`. An `Exit` records the full outcome, including a `Failure` on an unsuccessful run.

[Postfix `?`](../../reference/syntax/#expressions) · [Expected errors](../../reference/effects/#expected-errors) · [Result blocks](../../reference/effects/#result---) · [Failure and Exit](../../spec/05-errors-and-concurrency/#error-as-data-and-error-as-an-execution-failure)

## 17. Services, layers and handlers

Give a service an implementation directly or build it with a layer. `...` includes a named set, `-` removes an entry and `| r` keeps the row open. `{-Clock | r}` removes `Clock` from whatever `r` contains.

```flick
service Clock =
  now : Unit ->{} Int

type alias Env = {Clock, Async}
type alias LocalEnv = {...Env, -Async}
type WithoutClock : ServiceRow -> ServiceRow
type let WithoutClock r = {-Clock | r}

fixed : Clock.Impl
let fixed = { now = fun () -> 42 }

layer : Layer none none {Clock}
let layer = Layer.succeed Clock fixed

with_clock : Eff {Clock | r} e a ->{r; e} a
let with_clock job = provide layer { await job }

test_time : Unit ->{} Int
let test_time () = provide Clock fixed { Clock.now () }  // 42
```

`tail` supplies the operation's value. `abort` exits to the handler. `control` gets the rest of the computation as `resume`, callable at most once. `return` handles normal completion.

```flick
effect Log a =
  tail enabled : Unit ->{} Bool
  control emit : a ->{} Unit
  abort stop : forall b. Unit ->{} b

collect : (Unit ->{Log a} Unit) ->{} List a
let collect body =
  try body () with
  | Log.enabled () -> true
  | Log.emit item -> [item] ++ resume ()
  | Log.stop () -> []
  | return () -> []

example : Unit ->{} List Int
let example () = collect (fun () -> Log.emit 7)  // [7]
```

A `control` handler needs a runtime that supports continuations, such as Go or the JS `rt` runtime. The JS Effect adapter rejects it.

Use `type let` to compute [service rows](../../reference/effects/#rows-computed-by-type-let) and [error rows](../../reference/effects/#error-rows-computed-by-type-let). A function that needs fewer services or raises fewer errors can fill a wider signature.

[Service sets](../../reference/services/#sets-of-services-and-errors) · [Layers](../../reference/services/#layers-and-provide) · [Handlers](../../reference/effects/#effects-and-handlers)

## 18. Local state, regions and captures

`let mut` lets you reassign a local name. To share mutable storage with a helper, open a fresh region with `mut`. Return a snapshot, keeping the cell inside.

```flick
type alias Counter = { mut n : Int }
type alias Stats = { mut n : Int; atomic hits : Int }

reset : Local s Stats ->{mut s} Local s Stats
let reset old = { ...old; n = 0 }

bump : Local s Counter ->{mut s} Unit
let bump c = c.n = c.n + 1

count : List Bool -> Int
let count flags = mut s {
  let c : Local s Counter = { n = 0 }
  for flag <- flags do { if flag then bump c }
  c.n
}

count_local : List Bool -> Int
let count_local flags =
  let mut n = 0
  for flag <- flags do { if flag then n = n + 1 }
  n
```

`reset` allocates a fresh record with separate writable slots. A storage record allows one leading spread. Only fields that permit duplication can be copied. An [`atomic` field](../../reference/types/#records) is copied with an atomic load per slot. Copying an entire record does not take a single atomic snapshot.

`mut { … }` leaves the region unnamed. `Local.Array` stores a fixed number of elements there. An access outside its bounds raises `Local.Array.IndexError`.

```flick
import Arena

later : Arena.Value s String -> (Eff {State} none String)^{s}
let later view = task { Arena.get view }

copy : Unit ->{State} String
let copy () = scope {
  let pool = Arena.make ()
  let view = Arena.alloc pool "hello"
  await (later view)
}
```

`^{s}` says that running the task needs `s` to be live. `^c` names a capture row and `^(c + d)` combines two. The string can leave the scope. Using the view after it closes is forbidden. The checker infers variance from how a parameter occurs. `List` can widen its elements, `Ref` keeps its payload type fixed.

[Local storage](../../reference/regions/#private-mutable-storage) · [Arrays](../../reference/regions/#local-arrays) · [Arenas](../../reference/regions/#scoped-arenas) · [Captures](../../reference/regions/#qualifiers) · [Variance](../../reference/regions/#data-variance)

## 19. Ownership and cleanup

`Dup` permits reuse, `Discard` permits dropping a value. An `affine` value may be consumed at most once. A `linear` one must be consumed exactly once on each continuing path. A type parameter can record the phase of a protocol.

```flick
affine type Coupon = Coupon Int
type Open = Open
type Paid = Paid
type Uncertain = Uncertain
linear type Bill phase = Bill Int
type Payment = Accepted (Bill Paid) | Pending (Bill Uncertain)

swap : forall (linear a) (linear b). (a, b) -> (b, a)
let swap (x, y) = (y, x)

pay : Bill Open -> Bill Paid
let pay (Bill n) = Bill n

receipt : Bill Paid ->{} Int
let receipt bill =
  let job : Once (Eff none none Int) = task {
    let (Bill n) = bill
    n
  }
  await job
```

If the payment status is unknown, `Pending` returns ownership of a bill that still needs reconciliation. Only `Bill Paid` can enter `receipt`. The `linear` binders let `swap` accept two linear owners. Use `forall (affine a).` when the function may discard its argument.

Capturing `bill` makes the task single-use. To lend out mutable storage temporarily, `borrow_owned` gives exclusive access and `borrow_read` reads immutable fields. Neither loan may escape the callback or span a suspension.

```flick
type alias Stock = { sku : Int; mut left : Int }

sell : Unit ->{State} (Int, Int)
let sell () =
  let item : Owned Stock = { sku = 7; left = 2 }
  let id = borrow_read item .sku
  let left = borrow_owned item (fun x ->
    x.left = x.left - 1
    x.left
  )
  (id, left)                             // (7, 1)
```

`scope` runs cleanups in reverse registration order after its children finish. `defer` always runs, `errdefer` only on an escaping failure, defect or cancellation. Returning `Err` as data counts as success.

```flick
service Tx =
  close : Unit ->{} Unit
  rollback : Unit ->{} Unit

transaction : Eff r e a ->{Tx | r; e} a
let transaction job = scope {
  defer { Tx.close () }
  errdefer { Tx.rollback () }
  await job
}
```

An owner passed to `defer` moves immediately. `errdefer` leaves it available on success. Use `Resource.own` for a value with `Close`, `Resource.make` for a pair of acquire and release actions, and `ScopedRef.use` for a temporary lease.

[Ownership](../../reference/ownership/#linear-affine-dup-and-discard) · [Protocols](../../reference/ownership/#typestate-protocols-with-uncertain-recovery) · [Once](../../reference/ownership/#callable-task-and-lazy-cardinality-once) · [Borrows](../../reference/ownership/#bounded-synchronous-borrows-borrow_owned-borrow_read) · [Cleanup](../../reference/resources/#scope-owned-defer-and-errdefer) · [Resource ownership](../../reference/resources/#owning-a-value) · [Leases](../../reference/regions/#leases)

## 20. Running work concurrently

`parallel` runs two tasks. `parallel_all` takes a positive integer limit and preserves input order. When a branch fails, the group interrupts its siblings and waits for them. `parallel_results` collects typed outcomes, `parallel_exits` collects every `Exit`.

```flick
batch : Unit ->{} List Int
let batch () = parallel_all 2 [task { 1 }, task { 2 }, task { 3 }]

fastest : (Detached r, Send c, Send a, Send e) => (Eff r e a)^c -> (Eff r e a)^c ->{r; e} Option a
let fastest a b = timeout_option 500 (race_success a b)
```

`race_success` takes the first success, `race_first` the first completion. A timeout gives `None` here or raises `TimeoutError` with `timeout`. Cleanup of interrupted tasks may extend the wait beyond 500 ms.

```flick
import Queue

relay : Unit ->{Alloc, Async} Option Int
let relay () = scope owner {
  let q : Queue.Queue none Int = Queue.bounded 1
  let producer = Fiber.spawn owner (fun _ -> ()) (task { Queue.offer 42 q })
  ignore (Fiber.join producer)
  Queue.take q                           // Some 42
}
```

`Fiber.spawn` takes an owner and a supervisor for failures. `Fiber.join` waits and propagates failure, `Fiber.interrupt` cancels and waits. The owner cancels remaining children on close. `Detached r` excludes `control` and `abort` across fibers. A `lazy` initializer only needs `NoControl r`. Use `Channel.from_queue` to process a queue as a pipeline. `Queue.offer_owned` and `Fiber.spawn_once` can transfer ownership.

[Parallel work](../../spec/05-errors-and-concurrency/#concurrent-operations-with-different-contracts) · [Races and timeouts](../../spec/05-errors-and-concurrency/#race-and-timeout) · [Children](../../reference/regions/#children) · [Ownership transfer](../../reference/ownership/#channels-fibers-and-standard-library-support) · [Queue](../../api/queue/#bounded) · [Channel](../../api/channel/#from_queue)

## 21. Foreign functions

In a JS binding, `from` names a global, an export of a module or inline code. `pure` is a promise you make to the compiler. For an ordinary effectful call, the signature says whether the result arrives as a promise. `arity 0` drops the `()` argument.

```flick
@when "js && node"
module App.Departures exposing (square, now_ms, departures, refresh)

square : Float -> Float
foreign pure square from inline "(x) => x * x"

now_ms : Unit ->{IO} Float
foreign now_ms from global "Date.now"
  arity 0

departures : String ->{Async} List String
foreign departures from "./board.mjs" "departures"
  cancel signal

refresh : Unit ->{Async} Unit
foreign effect refresh from "./board.mjs" "refresh"

foreign blocked reserve "needs policy: callback lifetime"
```

[`@when`](../../reference/ffi/#environment-conditions-and-host-packages) restricts this module to Node.js. The `Async` row on `departures` tells Flick to wait for a promise. `cancel signal` adds an `AbortSignal`. Supply both exports in `./board.mjs`.

A shared [`foreign module inline` preamble](../../reference/ffi/#inline-foreign-code) can define helpers for several bindings. Use `foreign effect` for a host Effect factory. This requires the [Effect adapter](../../reference/backends/#javascript-runtime-modes) on JS. A generated `foreign blocked` declaration preserves an unsupported name and rejects calls to it.

For an argument carrying a region or `^c`, specify how long the host may keep it. With `retention call` the host can use it only during the foreign call. With `retention owner` it may keep it until the owner closes.

`passes r` promises that the binding only invokes its arguments at row `r`. `reviewed` pins a checked declaration for `flick ffi check`. The adapter can pass a receiver (`this`), spread a final list (`variadic`) or forward cancellation to Go (`cancel context`).

`owned 0` transfers ownership of argument zero. `nullable` decodes an absent result as `None`, `optional 0` handles an absent argument, and `catch f` maps a host failure to a typed error. A `FuncRef` can only carry a function with no captured local state.

```flick
twice : FuncRef (Int -> Int)
let twice = (* 2)
let four = FuncRef.fun twice 2   // 4

@export "distance"
distance : Float -> Float -> Float
let distance x y = Float.sqrt (x * x + y * y)
  @native "Math.hypot" when js
  @native "math.Hypot" when go
```

`@export` gives the host a name. `@native` selects a binding by target, with a Flick body as the fallback. On a type, `@native when js` lets the backend own its representation. `@ts` and `@go` describe external types. The [native VM](../../reference/ffi/#the-vm-target) also accepts C bindings such as `@c "struct"`. Check the [value ABI](../../reference/ffi/#value-abi) before sharing data with a host.

[Call modes](../../reference/ffi/#modes) · [Metadata](../../reference/ffi/#metadata) · [Callbacks](../../reference/ffi/#callbacks) · [Native overrides](../../reference/ffi/#native-overrides) · [Host exports](../../reference/codegen/#host-exports-and-libraries) · [Import .d.ts](../../reference/ffi/#importing-a-packages-dts) · [Import Go](../../reference/ffi/#importing-a-go-package-goffi)

## 22. The standard library

Every module sees `Prelude`. Standalone files also get `std`. In projects, declare `std` and any optional packages you use in `flick.toml`. With the default `std` prelude, `List`, `String`, `Option`, `Result`, `Int`, `Float` and `Seq` are already in scope. Import other library modules by name. Here we turn station names into the bytes to send over a connection.

```flick
import Bytes

let stops = [" Oslo", "Voss "]
let line = stops |> List.map String.trim |> String.join "/"
let wire = Bytes.encode_utf8 line
let size = Bytes.length wire   // 9
let first = Bytes.get 0 wire   // Some 79
```

Use `HashMap` to look up a stop by code, `Chunk` to join batches, and `Buffer m n a` when capacity belongs in the type. The `stream` package consumes a source one batch at a time. On JS, check the [Effect adapter settings](../../reference/backends/#2-switching-between-rt-and-effect). This function takes only the first two names before collecting them.

```flick
import Stream

preview : List String ->{} List String
let preview names =
  Stream.from_list names
  |> Stream.map String.trim
  |> Stream.take 2
  |> Stream.run_collect
```

[Prelude and packages](../../reference/stdlib/#language-and-std) · [Collections](../../reference/collections/) · [Buffers](../../reference/buffers/) · [Bytes](../../api/bytes/) · [Streams](../../api/stream/) · [File I/O](../../api/file/) · [Child processes](../../reference/stdlib/#child-processes) · [All modules](../../api/)

## 23. Plugins and generated code

The compiler expands a plugin block into Flick code. In a project, declare the package that supplies it under `[dependencies]` in `flick.toml`. Standard blocks such as `sql { … }` need no explicit plugin import. A third-party block needs one, as in this example with the [Pairs plugin](../../reference/plugins/#using-a-plugin).

```flick
module App.Board exposing (point)

import Pairs exposing (Pair, plugin pairs)

point : { x : Float; label : String; blocks : Float }
let point = pairs { x = 2.0; label : String = "gate" }
```

A plugin can read the tokens of the block, check calls and derive class instances. `@derive` designates a class for the package's plugin. A derivation can take arguments, as in `deriving Arbitrary { depth = 3 }`. Use `flick expand` to inspect the generated code.

```flick
module Pairs exposing (..)

@derive
class Arbitrary a =
  arbitrary : a
```

In the application, derive an instance for a local declaration or for a type imported from another module of the same package.

```flick
module App.Examples exposing (..)
import Pairs
import App.Shapes

type Point = Point Float Float
  deriving Pairs.Arbitrary

deriving instance Pairs.Arbitrary (App.Shapes.Shape)
```

Plugins can declare attributes such as `@my.prefix`. The built-in tags `@cell`, `@maker` and `@owner` help plugins [check calls](../../reference/plugins/#checks-of-calls). `@stores` records that a type retains callbacks. Only built-in modules can use `@lang` and `@sync`.

[Plugin syntax](../../reference/plugins/#using-a-plugin) · [Derives](../../reference/plugins/#derives) · [Attributes](../../reference/syntax/#attributes) · [Writing plugins](../../reference/plugins/#writing-one-in-flick) · [Project dependencies](../../reference/project/#flick-dependencies)

## 24. Schemas, codecs and SQL

Give the train number a type of its own. `Train.parse n` validates dynamic input. An invalid constant gives `FLICK-D006`. `Train.check n` returns a `Bool` and `Train.value` unwraps a valid number. Inside the positive branch the compiler can prove the same condition, so `Train.prove n` returns a `Train` directly. A schema describes the record. The codec chooses its JSON field names.

```flick
import Codec

refined type Train = Int where fun n -> n > 0
  deriving Eq, Schema

train : Int -> Option Train
let train n = if n > 0 then Some (Train.prove n) else None

type alias Trip = { number : Train; stop : String }
  deriving Schema

trip_json : PureCodec Json Trip
let trip_json = codec Trip.schema {
  number = field "train_id" Train.json
  stop = field "station" String.json
}
```

[Refinements](../../reference/schema/#refined-types) · [Proofs](../../reference/schema/#proving-a-refinement) · [Deriving schemas](../../reference/schema/#deriving) · [Codec fields](../../reference/schema/#the-codec-dsl) · [FLN](../../reference/schema/#fln-codecs-and-runtime-entities)

A typed query is a value. Here the PostgreSQL table fixes `p.code` as a string, and a nullable column becomes an `Option`. Only executing the query needs a connection.

```flick
import Sql exposing (Pg)

sql table Stops "stops" {
  code : text primary key as String
  platform : text as String
}

lookup : Sql.Template Pg { code : String } { platform : Option String }
let lookup = sql p {
  from stop in Stops
  where stop.code == p.code
  select { platform = stop.platform }
}
```

Alternatively, let the compiler reconstruct the table from the migration history. Choose PostgreSQL or SQLite in `[sql]` in `flick.toml`.

```flick
sql migration 1 "stops" {
  create table stops (code text primary key, platform text);
}
```

[Tables](../../reference/sql/#tables) · [Queries and joins](../../reference/sql/#queries) · [Transactions](../../reference/sql/#transactions) · [Migrations](../../reference/sql/#migrations) · [SQLite](../../reference/sql/#sqlite)

## 25. Components and server functions

The `ui` package targets JavaScript. Setup runs once per component instance. The `ui` block reads the current state on each render. `Action.exhaust` ignores new clicks while the previous action is running.

```flick
import Action
import Atom
import Ui exposing (plugin component, plugin ui)

component tickets (initial : Int) =
  let count = Atom.local initial
  let add = Action.exhaust (fun _ -> task { Atom.update count (+ 1) })
  ui {
    let n = Atom.value count
    button { on_click = add; disabled = false } (text "Tickets: \{n}")
  }
```

Derive `Url` to parse and print routes and `Form` to validate text fields against a record's schema.

For `Form` and the `server fn` below, add `@flick-lang/effect-ts` to `package.json` and [configure the JS runtime](../../reference/backends/#2-switching-between-rt-and-effect).

```flick
# import Form
type Page = Home | Station String
  deriving Eq, Show, Schema, Url

type alias Booking = { passenger : String; stop : String }
  deriving Schema, Form
```

[Components](../../reference/ui/#components) · [Actions](../../reference/ui/#actions) · [Server rendering](../../reference/ui/#server-rendered-initial-views) · [Routes](../../reference/route/) · [Forms](../../reference/form/)

With `rpc`, a `server fn` declaration generates both sides of the call. The browser calls `stops ()`. On the server, `server stops` selects the implementation for `Server.handler`.

```flick
module App.Board exposing (stops, load)

import Server
import Rpc

stops : Unit ->{Server.Server} List String
server fn stops () = ["Oslo", "Voss"]

load : Unit ->{Async; Rpc.ClientError} List String
let load = stops
```

Use `Rpc` for named operations and `HttpApi` for routes with HTTP methods, status codes and OpenAPI. Logs, spans and metrics can follow the same request through the service.

[Server functions](../../reference/server-fn/) · [RPC](../../reference/rpc/) · [HTTP APIs](../../reference/http-api/) · [Observability](../../reference/observability/)

## 26. Commands and tests

The `cli` package turns arguments and flags into a record. `Cli.run` parses the command line and calls the handler. For this Node.js example, [enable the Effect adapter](../../reference/cli-dsl/#running). Run `flick run --target js --runtime effect -- --loud Oslo` to print `OSLO`.

```flick
module App.Main exposing (main)
import App
import Cli
import Host
import Platform

board : Cli.Command {Host.Console} none
let board = cli "board" {
  flag loud : Bool
  arg stop : String
  handle fun { loud; stop } ->
    Platform.stdout_line (if loud then String.to_upper stop else stop)
}

main : Unit ->{Host.Environment, Host.Arguments, Host.Console, Async; AppError} Unit
let main () =
  try Cli.run board (Platform.args ()) with
  | Cli.CliError message -> App.fail message
```

The VM currently reports `expected a CLI multiplicity` for this example. Use `--target js` as shown above.

Use `description "…"` for help, `///` to document a flag and `subcommand board` to nest the command. A flag can have an alias and a default, as in `flag times "n" : Int = 1`. For a choice of names, declare `type Mode = Local | Express` with `deriving Cli.Value`.

In the project's test directory, `suite` groups cases, `test.each` creates a case per row and `await` obtains the fixture for the current case. Use `before_each` and `after_each` for repeated setup and cleanup.

Run this suite with `flick test --target js --runtime effect`.

```flick
module App.BoardTest
import Test exposing (expect, to)

suite "board" {
  fixture label = "Oslo"

  test "uppercase" {
    expect (String.to_upper (await label)) |> to.equal "OSLO"
  }

  test.each [(" A ", "A"), (" B", "B")] "trim {0}" (raw, stop) {
    expect (String.trim raw) |> to.equal stop
  }
}
```

`before_all` and `after_all` run once per suite. `fixture shared` creates one value for the suite. A `suite parallel` may share only a `fixture shared concurrent`. Use [`.skip` or `.only`](../../reference/testing/#full-names-skip-and-only) on a test or suite to select cases and [`timeout 500`](../../reference/testing/#timeouts) after a name to set a time limit in milliseconds.

[CLI clauses](../../reference/cli-dsl/#clauses) · [Running a command](../../reference/cli-dsl/#running) · [Assertions](../../reference/testing/#assertions) · [Fixtures](../../reference/testing/#fixtures) · [Hooks](../../reference/testing/#hooks) · [Table tests](../../reference/testing/#a-case-for-each-row)

## 27. Projects, the REPL and debugging

Run a single expression without creating a project. In the REPL, `let!` runs the right-hand side once and binds its result. In a `.fl` file, write `let seat = await (task { 4 })` inside an effectful function.

```sh
flick repl --eval 'let! seat = task { 4 }' --eval 'seat + 1'
# 5 : Int
```

Both `echo code` and `code |> echo` write the value and its location to `stderr` and return the value unchanged. A `todo` in an expression stops execution if reached. Both raise warnings and prevent packaging. In the REPL, a [typed hole `_`](../../reference/repl/#phrases-declarations-and-let) asks the checker which values fit.

```flick
platform : String -> String
let platform code =
  match echo code with
  | "OSL" -> "2"
  | _ -> todo "read the departures board"
```

In a new app, `flick.toml` declares the entry point, dependencies and build target. Try the same program in the VM or compile it for a backend that supports its imports. The JS backend can also produce TypeScript. Check the target matrix before using Go or WebAssembly.

```sh
flick new timetable
cd timetable
flick install
flick check
flick fmt --check
flick test
flick run
```

[Project setup](../getting-started/#a-project) · [Compiler commands](../../reference/cli/#commands) · [REPL](../../reference/repl/#repl-only-let) · [Diagnostics](../../reference/errors/) · [Debug expressions](../../reference/syntax/#debugging) · [Editor tools](../../reference/editor/) · [Backends](../../reference/backends/#support-and-version-matrix) · [VM](../../reference/vm/)
