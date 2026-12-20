---
title: "Peano numbers"
description: "Represent natural numbers with Zero and Succ at the value level, with bidirectional type-class relations, with type let rec and proofs, and lazily over sequences."
---

**Peano numbers** represent the natural numbers using only a zero value and a
successor constructor. This guide adapts the HaskellWiki article
[Peano numbers](https://wiki.haskell.org/Peano_numbers) to Flick, showing unary
arithmetic at the value level, as relational type classes with functional
dependencies, as terminating type-level functions with checked proofs, and as
explicitly lazy counters over sequences.

## Peano number values

Define an algebraic data type with two constructors:

```flick
type Peano =
  | Zero
  | Succ Peano
  deriving Eq, Ord, Show

add : Peano -> Peano -> Peano
let rec add a b =
  match a with
  | Zero -> b
  | Succ n -> Succ (add n b)

mul : Peano -> Peano -> Peano
let rec mul a b =
  match a with
  | Zero -> Zero
  | Succ n -> add b (mul n b)

sub : Peano -> Peano -> Option Peano
let rec sub a b =
  match (a, b) with
  | (n, Zero) -> Some n
  | (Zero, Succ _) -> None
  | (Succ m, Succ n) -> sub m n

to_int : Peano -> Int
let rec to_int = fun
  | Zero -> 0
  | Succ n -> 1 + to_int n

from_int : Int -> Peano
let rec from_int n = if n <= 0 then Zero else Succ (from_int (n - 1))

two : Peano
let two = Succ (Succ Zero)

three : Peano
let three = Succ two

five : Int
let five = to_int (add two three)
```

Here `Zero` has type `Peano` and `Succ` has type `Peano -> Peano`. Zero is
`Zero`, one is `Succ Zero`, two is `Succ (Succ Zero)` and so on. Unary values
are simple to reason about by structural induction, though inefficient for
everyday arithmetic compared to `Int` or `BigInt` — which is why Peano
encodings shine most at the **type level**.

## Peano number types

Flick gives you two complementary ways to do Peano arithmetic at the type
level: open **type-class relations** (just like Haskell with functional
dependencies) and closed **type-level functions** (`kind` + `type let rec` +
built-in `Nat`).

### Relational arithmetic with functional dependencies

Declare empty-payload nominal types `Z` (zero) and `S a` (successor), then
relate them with a multi-parameter type class:

```flick
type Z = Z
type S a = S a

class Add a b ab | a b -> ab =
  add_peano : a -> b -> ab

instance Add Z b b =
  let add_peano Z b = b

instance Add a b ab => Add (S a) b (S ab) =
  let add_peano (S a) b = S (add_peano a b)

one : S Z
let one = S Z

two : S (S Z)
let two = S (S Z)

three : S (S (S Z))
let three = add_peano one two
```

The functional dependency `| a b -> ab` tells the checker that `a` and `b`
uniquely determine their sum `ab`.

Because a type class expresses a **relation** rather than a one-way function,
adding a second functional dependency `a ab -> b` gives **type-level
subtraction** from the exact same two instances:

```flick
type Z = Z
type S a = S a

class Add a b ab | a b -> ab, a ab -> b =
  add_peano : a -> b -> ab

instance Add Z b b =
  let add_peano Z b = b

instance Add a b ab => Add (S a) b (S ab) =
  let add_peano (S a) b = S (add_peano a b)

// Knowing `a` and `ab`, the checker deduces `b` uniquely!
type Proxy a = Proxy

diff_proxy : Add a b ab => Proxy a -> Proxy ab -> Proxy b
let diff_proxy _ _ = Proxy

// 3 - 1 = 2 at the type level
three_minus_one : Proxy (S (S Z))
let three_minus_one = diff_proxy (Proxy : Proxy (S Z)) (Proxy : Proxy (S (S (S Z))))
```

Asking for an impossible subtraction such as `1 - 3` has no instance and fails
at compile time with `FLICK-C001`:

```flick fail C001
# type Z = Z
# type S a = S a
# class Add a b ab | a b -> ab, a ab -> b =
#   add_peano : a -> b -> ab
# instance Add Z b b =
#   let add_peano Z b = b
# instance Add a b ab => Add (S a) b (S ab) =
#   let add_peano (S a) b = S (add_peano a b)
# type Proxy a = Proxy
# diff_proxy : Add a b ab => Proxy a -> Proxy ab -> Proxy b
# let diff_proxy _ _ = Proxy
impossible_sub : Proxy Z
let impossible_sub = diff_proxy (Proxy : Proxy (S (S (S Z)))) (Proxy : Proxy (S Z))
```

### Functional Peano arithmetic with `kind`, `type let rec` and `proof`

In Flick you do not have to encode type-level natural numbers as `Type`s when
you want direct computation. A custom `kind` separates Peano indices from
value types, `type let rec` computes on them directly, and `proof` verifies
equalities in the proof kernel:

```flick
kind PNat = PZ | PS PNat

type PAdd : PNat -> PNat -> PNat
type let rec PAdd a b =
  match a with
  | PZ -> b
  | PS n -> PS (PAdd n b)

type PMul : PNat -> PNat -> PNat
type let rec PMul a b =
  match a with
  | PZ -> PZ
  | PS n -> PAdd b (PMul n b)

type Tag (n : PNat) = Tag

type P2 : PNat
type let P2 = PS (PS PZ)

type P3 : PNat
type let P3 = PS (PS (PS PZ))

type P6 : PNat
type let P6 = PS (PS (PS (PS (PS (PS PZ)))))

proof two_times_three where same_type (Tag (PMul P2 P3)) (Tag P6) = refl
```

For day-to-day indexed types, Flick also builds Peano-structured `Nat` right
into the kind system (`0` and `Succ m`, plus `+`, `*` and `-`), which pairs
cleanly with length-indexed GADTs such as `Vec`:

```flick
type Vec (n : Nat) a =
  | VNil : Vec 0 a
  | VCons a (Vec m a) : Vec (Succ m) a

head_vec : forall n a. Vec (Succ n) a -> a
let head_vec = fun
  | VCons x _ -> x

three_items : Vec 3 Int
let three_items = VCons 1 (VCons 2 (VCons 3 VNil))

first_item : Int
let first_item = head_vec three_items
```

Passing `VNil` to `head_vec` is a compile-time type error (`FLICK-T003`),
because `0` cannot match `Succ n`:

```flick fail T003
# type Vec (n : Nat) a =
#   | VNil : Vec 0 a
#   | VCons a (Vec m a) : Vec (Succ m) a
# head_vec : forall n a. Vec (Succ n) a -> a
# let head_vec = fun
#   | VCons x _ -> x
bad_head : Int
let bad_head = head_vec VNil
```

## Applications

### Lazy counting

In Haskell, computing `length xs == 0` traverses an entire linked list even
though inspecting the first node already proves the list is non-empty, and
comparing `length xs == length ys` forces both lists to completion even when
one has two elements and the other is infinite. Lazy Peano numbers solve both
problems: comparing two lazy Peano lengths advances them in lockstep and stops
as soon as the shorter one reaches `Zero`.

In Flick, `List` is a dense array whose `List.length` is already `O(1)`, so
the problem arises instead on **lazy sequences** (`Seq a`), which may be
arbitrarily long or infinite. Making the successor constructor hold a thunk
gives an explicit `LazyPeano` that pulls only as many elements as needed:

```flick
type LazyPeano =
  | LZero
  | LSucc (Unit -> LazyPeano)

// Count a sequence lazily, pulling one element per LSucc forced.
// Here we step via a small lazy cursor over a List or Seq prefix.
type Cursor a =
  | Done
  | Next a (Unit -> Cursor a)

cursor_from_list : List a -> Cursor a
let rec cursor_from_list = fun
  | [] -> Done
  | [x, ...rest] -> Next x (fun () -> cursor_from_list rest)

lazy_length : Cursor a -> LazyPeano
let rec lazy_length = fun
  | Done -> LZero
  | Next _ rest -> LSucc (fun () -> lazy_length (rest ()))

// Equality stops as soon as the shorter Peano reaches LZero!
eq_lazy : LazyPeano -> LazyPeano -> Bool
let rec eq_lazy a b =
  match (a, b) with
  | (LZero, LZero) -> true
  | (LSucc next_a, LSucc next_b) -> eq_lazy (next_a ()) (next_b ())
  | _ -> false

// Check whether a lazy count is at least `n` without counting further
at_least : Int -> LazyPeano -> Bool
let rec at_least n count =
  if n <= 0 then
    true
  else
    match count with
    | LZero -> false
    | LSucc next -> at_least (n - 1) (next ())

// An infinite sequence of ones still has a valid LazyPeano length:
ones_cursor : Unit -> Cursor Int
let rec ones_cursor () = Next 1 ones_cursor

// Terminates after inspecting only 3 elements!
not_length_two : Bool
let not_length_two =
  eq_lazy (lazy_length (cursor_from_list [10, 20])) (lazy_length (ones_cursor ()))

has_at_least_five : Bool
let has_at_least_five = at_least 5 (lazy_length (ones_cursor ()))
```

`not_length_two` returns `false` after pulling only three elements from the
infinite `ones_cursor ()`, and `has_at_least_five` returns `true` after five
steps.

### Equation solving and incremental thresholds

The same "count only up to a small bound" idea appears in constraint and
equation solvers (such as Haskell's `unique-logic` library): an equation with
several variables becomes solvable as soon as the number of *unknown* variables
drops to **one** (`Succ Zero`). Checking `unknowns == Succ Zero` on a lazy
Peano count stops as soon as two unknowns are found — it never needs to count
all remaining variables in a large constraint.

In Flick, the same bound check can be written directly with `at_least 2` on a
`LazyPeano` or by scanning a lazy `Seq` with `Seq.take 2`:

```flick
has_single_unknown : Seq Bool -> Bool
let has_single_unknown is_unknown =
  let first_two =
    is_unknown
    |> Seq.filter identity
    |> Seq.take 2
    |> Seq.to_list
  List.length first_two == 1
```

## See also

- [GADTs for dummies](../gadts-for-dummies/) — how `type let`, type classes and
  GADTs fit together.
- [Type-level examples](../type-level-examples/) — runnable projects with
  `SNat`, `Vec` and checked proofs.
- [Proofs](../../reference/proofs/) — `proof`, `same_type` and `refl`.
- [Peano numbers](https://wiki.haskell.org/Peano_numbers) — the HaskellWiki
  article this guide adapts.
