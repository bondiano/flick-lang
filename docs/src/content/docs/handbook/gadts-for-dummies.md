---
title: "GADTs for dummies"
description: "Build intuition for GADTs step by step — from type aliases through type-level functions and type classes to constructors that pick their own result type."
---

Generalized algebraic data types (GADTs) can seem mysterious at first: people
who already understand them treat them as obvious, while the syntax on its own
rarely explains *why* it works. Once you view a `type` declaration as a
function from types to data constructors, the whole mechanism becomes plain.

This guide adapts the mental model of the classic
[GADTs for dummies](https://wiki.haskell.org/GADTs_for_dummies) tutorial to
Flick. It builds the intuition step by step, from ordinary type aliases through
type-level functions and type classes to GADTs. For day-to-day patterns such as
phantom state markers, return-type witnesses, existential containers, typed FFI
events and row indices, see the [GADTs reference](../../reference/gadts/).

## Type functions

A `type` declaration defines both a **type constructor** and one or more
**data constructors**. For example:

```flick
type Either a b =
  | Left a
  | Right b
```

This declares the type constructor `Either` and two data constructors, `Left`
and `Right`. Ordinary functions operate on values built from data constructors:

```flick
# type Either a b =
#   | Left a
#   | Right b
is_left : Either a b -> Bool
let is_left = fun
  | Left _ -> true
  | Right _ -> false
```

There is an analogous way to operate on type constructors. A `type alias`
declares a simple **type function**:

```flick
# type Either a b =
#   | Left a
#   | Right b
type alias Both a = Either a a
```

`Both` takes a type `a` as its argument and returns a type `Either a a`. You
cannot pass a runtime value to `Both`, only a type. At the type level, type
constructors such as `Either`, `List` and `Option` play the role of basic data,
and type functions transform them into new types.

On its own, `type alias` is very limited compared to ordinary functions: it
has no pattern matching on its argument, no multiple branches and no recursion.

## Full-featured type functions

In the original Haskell tutorial, the next step is a *hypothetical* extension
that gives type functions the same tools as ordinary functions: pattern
matching, multiple branches, recursion, guards and predicates. In Flick, none
of that is hypothetical — `type let` and `type let rec` are part of the
language (see [Types, rows and kinds](../../reference/syntax/#types-rows-and-kinds)).

### Pattern matching and multiple branches

A `type let` function can inspect its type argument with `match`. Here `ToSet`
turns any `List a` into `Set a` and leaves other types alone:

```flick
type Set a = Set (List a)

type ToSet : Type -> Type
type let ToSet t =
  match t with
  | List a -> Set a
  | other -> other

as_set : ToSet (List Int) -> Set Int
let as_set s = s
```

With pattern matching, multiple branches fall right out:

```flick
type SwapPrimitive : Type -> Type
type let SwapPrimitive t =
  match t with
  | Bool -> Float
  | String -> Int
  | other -> other

bool_to_float : SwapPrimitive Bool -> Float
let bool_to_float x = x

str_to_int : SwapPrimitive String -> Int
let str_to_int n = n
```

### Recursion

Add `rec`, and a type-level function can walk arbitrarily nested types.
`BaseType` peels away any combination of `List`, `Map` and `Set` layers to
recover the underlying element type:

```flick
type Set a = Set (List a)
type Map k v = Map (List (k, v))

type BaseType : Type -> Type
type let rec BaseType t =
  match t with
  | List a -> BaseType a
  | Map _ v -> BaseType v
  | Set a -> BaseType a
  | other -> other

deep_base : BaseType (List (List (List (Set Int)))) -> Int
let deep_base n = n
```

During type checking, the compiler reduces the call step by step:

```text
BaseType (List (List (List (Set Int))))
= BaseType (List (List (Set Int)))
= BaseType (List (Set Int))
= BaseType (Set Int)
= BaseType Int
= Int
```

Every recursive call passes a strictly smaller part unpacked from `t` (`a` or
`v`), so the checker admits `BaseType` as terminating.

### Type predicates and guards

A type-level function can also return a type-level boolean — `Truth` (`Yes` or
`No`) from `Row` — and act as a **type predicate**. `IsSimple` recognizes
scalar types, and `OnlySimple` uses it in an `if`:

```flick
import Row exposing (Truth(..))

type IsSimple : Type -> Truth
type let IsSimple t =
  match t with
  | Bool -> Yes
  | Int -> Yes
  | Float -> Yes
  | _ -> No

type OnlySimple : Type -> Type
type let OnlySimple t =
  if IsSimple t then t else Never

simple_int : OnlySimple Int -> Int
let simple_int n = n
```

Using recursion and `||`, we can write a predicate `HasInt` that searches a
nested type to decide whether `Int` appears anywhere inside it:

```flick
import Row exposing (Truth(..))

type Set a = Set (List a)
type Map k v = Map (List (k, v))

type HasInt : Type -> Truth
type let rec HasInt t =
  match t with
  | Int -> Yes
  | List a -> HasInt a
  | Set a -> HasInt a
  | Map k v -> HasInt k || HasInt v
  | _ -> No

type Verdict (t : Truth) = Verdict

contains_int : Verdict (HasInt (List (Map String (Set Int)))) -> Verdict Yes
let contains_int v = v

no_int : Verdict (HasInt (List (Map String (Set Bool)))) -> Verdict No
let no_int v = v
```

Or a recursive function `Replace` that substitutes every occurrence of one
type with another inside nested collections:

```flick
import Row exposing (Truth(..))

type Set a = Set (List a)
type Map k v = Map (List (k, v))

type Replace : Type -> Type -> Type -> Type
type let rec Replace t from_ty to_ty =
  if t == from_ty then
    to_ty
  else
    match t with
    | List inner -> List (Replace inner from_ty to_ty)
    | Set inner -> Set (Replace inner from_ty to_ty)
    | Map k v -> Map (Replace k from_ty to_ty) (Replace v from_ty to_ty)
    | other -> other

replaced :
  Replace (List (Map String (Set Int))) Int Float ->
  List (Map String (Set Float))
let replaced x = x
```

`type let` checks its `match` arms in order and waits whenever the input type
is still unknown, so the fallback `other -> other` never fires too early.

## Multi-valued type functions

Every `type let` above returns **one** result for each input. Now imagine a
hypothetical extension: a type function that can return **multiple** types for
the same input:

```text
// Hypothetical multi-valued type function
Collection a = List a
Collection a = Set a
Collection a = Map k a
```

Under this reading, `Collection Int` has `List Int`, `Set Int`,
`Map String Int`, `Map Bool Int` and so on as its values — every container type
holding elements of type `Int`. Notice the variable `k` on the right-hand side
of the last line: it does not appear on the left, because a multi-valued
function is free to produce an answer for every choice of key type `k`.

A multi-valued function cannot stand in for a concrete field type, because
there is no single type to store. It becomes useful as soon as we read it as a
**relation** (or predicate) between a container type and its element type:

```text
// The same idea as a two-place relation
Collection (List a) a
Collection (Set a) a
Collection (Map k a) a
```

Like a predicate in Prolog, a relation links its arguments in either
direction. You can constrain a function to accept any collection whose element
type is `Int`, or deduce the element type `a` from a collection type `c` —
for example, to pair a collection `c` with a default element of type `a`.

## Relations in real Flick: type classes

Flick already has multi-valued type relations — they are **type classes**.

A single-parameter class expresses a type predicate like `IsSimple`:

```flick
class Simple a
instance Simple Bool
instance Simple Int
instance Simple Float
```

A multi-parameter class expresses a relation like `Collection`, complete with
pattern matching, multiple clauses, recursion and guards (constraints in the
instance context). Adding the functional dependency `| c -> a` tells the
checker that the collection type `c` determines its element type `a`:

```flick
# class Simple a
# instance Simple Bool
# instance Simple Int
# instance Simple Float
type Set a = Set (List a)
type Map k v = Map (List (k, v))
type Box c = Box c
type PackedArray a = PackedArray (List a)

class Collection c a | c -> a

instance Collection (List a) a
instance Collection (Set a) a
instance Collection (Map k a) a
instance Collection c a => Collection (Box c) a
instance Simple a => Collection (PackedArray a) a
```

Here `List a`, `Set a` and `Map k a` give pattern matching and multiple
clauses; `Box c` adds recursion; and `Simple a =>` acts as a guard in the
instance context.

Unlike `type let`, type class instances are **not** tried in declaration
order: Flick requires instance heads to be non-overlapping (`FLICK-C003`).
That gives each tool a clear role:

- Use `type let` / `type let rec` for closed, ordered pattern matching that
  computes one type (`BaseType`, `HasInt`, `Replace`).
- Use `class` / `instance` for open relations that new types can join —
  especially when those relations carry **methods**.

Adding a method turns `Collection` from a pure type relation into reusable
code:

```flick
type Set a = Set (List a)
type Map k v = Map (List (k, v))
type Box c = Box c

class Collection c a | c -> a =
  fold1 : (a -> a -> a) -> c -> Option a

instance Collection (List a) a =
  let fold1 f xs =
    match xs with
    | [] -> None
    | [x, ...rest] -> Some (List.fold_left f x rest)

instance Collection (Set a) a =
  let fold1 f (Set xs) = fold1 f xs

instance Collection (Map k a) a =
  let fold1 f (Map pairs) =
    match pairs with
    | [] -> None
    | [(_, v), ...rest] ->
      Some (List.fold_left (fun acc (_, x) -> f acc x) v rest)

instance Collection c a => Collection (Box c) a =
  let fold1 f (Box inner) = fold1 f inner

class Addable a =
  add : a -> a -> a

instance Addable Int =
  let add x y = x + y

sum_collection : (Addable a, Collection c a) => c -> Option a
let sum_collection = fold1 add

total : Option Int
let total = sum_collection (Box (Set [1, 2, 3]))
```

Notice how `sum_collection` works for `List Int`, `Set Int`, `Map String Int`,
and `Box (Set Int)` without changing a line of its body.

## Back to GADTs

Now look at the whole picture:

| Feature | Maps |
| - | - |
| `let` functions | values to values |
| `type alias`, `type let` | types to one type |
| `class` / `instance` | types to open relations (and method dictionaries) |
| `type` declarations | types to **data constructors** |

That last line is the key. A `type` declaration defines a **multi-valued
function from types to data constructors**. Take `Maybe` (Flick's built-in
`Option` has the same shape):

```flick
type Maybe a =
  | Just a
  | Nothing
```

For any type `a`, `Maybe a` produces two possible data constructors: `Just a`
and `Nothing`. Written in the same hypothetical multi-valued style we used for
`Collection`:

```text
type Maybe a = Just a
     Maybe a = Nothing
```

The same holds for a recursive list or `Either`:

```text
type MyList a = Cons a (MyList a)
     MyList a = Nil

type Either a b = Left a
     Either a b = Right b
```

Now ask what ordinary `type` declarations support when viewed as functions:

- They support **multiple clauses** (multiple constructors), **multiple
  results** and **recursion** (as in `MyList`).
- They do **not** support **pattern matching or concrete types on the
  left-hand side**.

Because the left-hand side of an ordinary `type` declaration can contain only
free type variables (`a`, `b`), every clause has the exact same left-hand side
(`Either a b`). That is why the repeated left-hand side is factored out once:

```flick
type Either a b =
  | Left a
  | Right b
```

**And here we arrive at GADTs.** A GADT is simply a `type` declaration that
allows pattern matching and concrete types on the left-hand side.

Suppose we want to write:

```text
// Hypothetical left-hand-side pattern matching on `type`
type T String   = D1 Int
     T Bool     = D2
     T (List a) = D3 (a, a)
```

An ordinary `type` declaration cannot express this, because each constructor
belongs to a different instantiation of `T`. With a GADT, each constructor
states the exact result type it builds after `:`:

```flick
type T a =
  | D1 Int : T String
  | D2 : T Bool
  | D3 (a, a) : T (List a)
```

Read each constructor from right to left and it says the exact same thing:

- `T String` is built by `D1 Int`
- `T Bool` is built by `D2`
- `T (List a)` is built by `D3 (a, a)`

That is all a GADT declaration is: a data type whose constructors choose their
own result type instead of all sharing the same `T a`.

## What pattern matching learns

Because each constructor fixes the result type it builds, pattern matching on
a GADT value reveals **type information** as well as value information.

Consider a small expression language `Term a` whose type parameter `a` is the
result type of evaluating the expression:

```flick
type Term a =
  | Lit Int : Term Int
  | IsZero (Term Int) : Term Bool
  | Pair (Term x) (Term y) : Term (x, y)
  | If (Term Bool) (Term a) (Term a) : Term a

eval : forall a. Term a -> a
let rec eval = fun
  | Lit n -> n
  | IsZero x -> eval x == 0
  | Pair x y -> (eval x, eval y)
  | If cond yes no -> if eval cond then eval yes else eval no

answer : (Int, Bool)
let answer = eval (Pair (Lit 42) (IsZero (Lit 0)))
```

Look at what the checker learns in each branch of `eval`:

- In `Lit n`, the argument must have been built by `Lit`, so `a` must be
  `Int`. Returning `n : Int` therefore has type `a`.
- In `IsZero x`, `a` must be `Bool`, so returning `eval x == 0 : Bool` has
  type `a`.
- In `Pair x y`, `a` must be the tuple `(x, y)`, so returning
  `(eval x, eval y)` has type `a`.
- In `If cond yes no`, `cond` is a `Term Bool`, and `yes` and `no` both
  evaluate to `a`.

Two consequences follow right away:

1. **Ill-typed terms are rejected at compile time.** Passing a `Term Bool`
   where `IsZero` expects a `Term Int` is `FLICK-T003`:

```flick fail T003
# type Term a =
#   | Lit Int : Term Int
#   | IsZero (Term Int) : Term Bool
#   | Pair (Term x) (Term y) : Term (x, y)
#   | If (Term Bool) (Term a) (Term a) : Term a
bad : Term Bool
let bad = IsZero (IsZero (Lit 0))
```

2. **Impossible branches disappear.** A function that takes `Term Int` only
   needs arms for constructors that can produce `Term Int` (`Lit` and `If`);
   `IsZero` and `Pair` can never occur here:

```flick
# type Term a =
#   | Lit Int : Term Int
#   | IsZero (Term Int) : Term Bool
#   | Pair (Term x) (Term y) : Term (x, y)
#   | If (Term Bool) (Term a) (Term a) : Term a
# eval : forall a. Term a -> a
# let rec eval = fun
#   | Lit n -> n
#   | IsZero x -> eval x == 0
#   | Pair x y -> (eval x, eval y)
#   | If cond yes no -> if eval cond then eval yes else eval no
eval_int : Term Int -> Int
let rec eval_int = fun
  | Lit n -> n
  | If cond yes no -> if eval cond then eval_int yes else eval_int no
```

## Storing type-class constraints in a GADT

Remember the collection-with-default idea from earlier — pairing a collection
`c` with a value of its element type `a` while checking `Collection c a`? In
the original HaskellWiki tutorial, the author wished for a way to write that
constraint right on a data constructor (`data Safe c = (Collection c a) => Safe c a`).

In Flick, GADT constructors can hold type-class dictionaries directly (see
[Dictionaries in values](../../reference/classes/#dictionaries-in-values)).
Here `Safe c` hides the element type `a` while carrying both `Collection c a`
and `Show a` inside the value:

```flick
# class Collection c a | c -> a =
#   fold1 : (a -> a -> a) -> c -> Option a
# instance Collection (List a) a =
#   let fold1 f xs =
#     match xs with
#     | [] -> None
#     | [x, ...rest] -> Some (List.fold_left f x rest)
type Safe c =
  | (Collection c a, Show a) => Safe c a : Safe c

show_first : Safe c -> String
let show_first = fun
  | Safe xs fallback ->
    match fold1 (fun acc _ -> acc) xs with
    | Some x -> show x
    | None -> show fallback

first_text : String
let first_text = show_first (Safe [1, 2, 3] 0)
```

Matching `Safe xs fallback` brings both stored dictionaries into scope for that
branch, so `fold1` and `show` work even though `show_first` knows nothing about
`a`. And trying to construct `Safe` with a mismatched fallback fails at the
construction site with `FLICK-C001`:

```flick fail C001
# class Collection c a | c -> a =
#   fold1 : (a -> a -> a) -> c -> Option a
# instance Collection (List a) a =
#   let fold1 f xs =
#     match xs with
#     | [] -> None
#     | [x, ...rest] -> Some (List.fold_left f x rest)
# type Safe c =
#   | (Collection c a, Show a) => Safe c a : Safe c
bad_safe : Safe (List Int)
let bad_safe = Safe [1, 2, 3] "oops"
```

## Next steps and further reading

- [GADTs reference](../../reference/gadts/) — practical GADT patterns in Flick
  (phantom markers, varying return types, existential containers, typed FFI
  event bindings, `TypeEq`, service/error/capture row indices and limits).
- [Classes and instances](../../reference/classes/) — functional dependencies,
  quantified constraints and dictionaries stored in values.
- [Type-level examples](../type-level-examples/) — runnable projects using
  `type let`, `type let rec`, `SNat`, `Vec` and checked proofs.
- [GADTs for dummies](https://wiki.haskell.org/GADTs_for_dummies) — the
  HaskellWiki tutorial this guide adapts.
- Ralf Hinze, ["Fun with phantom types"](https://www.cs.ox.ac.uk/ralf.hinze/publications/With.pdf) —
  practical examples of GADTs, including generic binary compression and a
  type-safe `printf`.
- Conor McBride, ["Faking It: Simulating Dependent Types in Haskell"](https://www.cambridge.org/core/journals/journal-of-functional-programming/article/faking-it-simulating-dependent-types-in-haskell/A90B21790886B1785B8E1C1A9A7820A0) —
  a classic paper on type-level programming with type classes.
