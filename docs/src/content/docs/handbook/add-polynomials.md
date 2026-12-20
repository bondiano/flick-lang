---
title: "Polynomial algebra"
description: "Represent sparse polynomials as sorted (exponent, coefficient) pairs, merge them in linear time, and combine collections with Monoid."
---

This short guide adapts the HaskellWiki note
[Add polynomials](https://wiki.haskell.org/Add_polynomials) to Flick. While
[Idioms that blow your mind](../blow-your-mind/#polynomials) stores a **dense**
list of coefficients `[c0, c1, c2, ...]` (ideal for small degrees such as
`(1 + x)^n`), high-degree polynomials like `1 + x^1000` are far better
represented in **sparse** form: a list of `(exponent, coefficient)` pairs
sorted by strictly ascending exponent.

## Adding two sparse polynomials

Each term `(e, c)` stands for `c * x^e`. Assuming both input lists are
sorted by ascending exponent, adding two polynomials is a single linear merge:

- if one list is empty, return the other;
- if both leading terms share the same exponent, add their coefficients (and
  drop the term if the sum cancels to zero);
- otherwise keep the term with the smaller exponent and continue merging.

```flick
type alias SparsePoly = List (Int, Int)

// Assumes terms are sorted by strictly ascending exponent.
add_poly : SparsePoly -> SparsePoly -> SparsePoly
let rec add_poly xs ys =
  match (xs, ys) with
  | ([], right) -> right
  | (left, []) -> left
  | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
    if e1 == e2 then
      let sum = c1 + c2
      if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
    else if e1 < e2 then
      [(e1, c1)] ++ add_poly rest_x ys
    else
      [(e2, c2)] ++ add_poly xs rest_y

// (1 + x^2) + (1 - x^2 + 3x^5) = 2 + 3x^5
example_sum : SparsePoly
let example_sum = add_poly [(0, 1), (2, 1)] [(0, 1), (2, -1), (5, 3)]
```

Notice the cancellation branch (`if sum == 0 then add_poly rest_x rest_y`):
dropping zero coefficients keeps every representation canonical, so two equal
polynomials have the same list of terms and equality works structurally.

## The empty polynomial and `Monoid`

An observation from the original HaskellWiki note is how the **empty
polynomial** `[]` behaves as the additive identity `0`:

- under addition, `add_poly [] p == p` and `add_poly p [] == p`;
- under multiplication, `[(0, 1)]` (the constant `1 * x^0`) is the
  multiplicative identity, while `[]` absorbs every product to `[]`.

Folding a list of polynomials with `add_poly` starts from the empty polynomial
`[]`:

```flick
# type alias SparsePoly = List (Int, Int)
# add_poly : SparsePoly -> SparsePoly -> SparsePoly
# let rec add_poly xs ys =
#   match (xs, ys) with
#   | ([], right) -> right
#   | (left, []) -> left
#   | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
#     if e1 == e2 then
#       let sum = c1 + c2
#       if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
#     else if e1 < e2 then
#       [(e1, c1)] ++ add_poly rest_x ys
#     else
#       [(e2, c2)] ++ add_poly xs rest_y
add_many_polys : List SparsePoly -> SparsePoly
let add_many_polys = List.fold_left add_poly [] _
```

Wrapping the term list in a nominal type lets us give sparse polynomials
Flick's standard `Semigroup` and `Monoid` instances so generic `Foldable`
helpers such as `fold_map` work directly:

```flick
# type alias SparsePoly = List (Int, Int)
# add_poly : SparsePoly -> SparsePoly -> SparsePoly
# let rec add_poly xs ys =
#   match (xs, ys) with
#   | ([], right) -> right
#   | (left, []) -> left
#   | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
#     if e1 == e2 then
#       let sum = c1 + c2
#       if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
#     else if e1 < e2 then
#       [(e1, c1)] ++ add_poly rest_x ys
#     else
#       [(e2, c2)] ++ add_poly xs rest_y
type Poly = Poly SparsePoly
  deriving Eq, Show

instance Semigroup Poly =
  let combine (Poly a) (Poly b) = Poly (add_poly a b)

instance Monoid Poly =
  let empty = Poly []

sum_polys : List Poly -> Poly
let sum_polys = fold_map identity _
```

## Multiplication, evaluation and formatting

Once `add_poly` is in place, sparse multiplication distributes each term of the
first polynomial across the second and sums the shifted products — reusing the
exact same additive monoid:

```flick
# type alias SparsePoly = List (Int, Int)
# add_poly : SparsePoly -> SparsePoly -> SparsePoly
# let rec add_poly xs ys =
#   match (xs, ys) with
#   | ([], right) -> right
#   | (left, []) -> left
#   | ([(e1, c1), ...rest_x], [(e2, c2), ...rest_y]) ->
#     if e1 == e2 then
#       let sum = c1 + c2
#       if sum == 0 then add_poly rest_x rest_y else [(e1, sum)] ++ add_poly rest_x rest_y
#     else if e1 < e2 then
#       [(e1, c1)] ++ add_poly rest_x ys
#     else
#       [(e2, c2)] ++ add_poly xs rest_y
mul_term : (Int, Int) -> SparsePoly -> SparsePoly
let mul_term (e1, c1) ys =
  if c1 == 0 then
    []
  else
    List.filter_map
      (fun (e2, c2) ->
        let c = c1 * c2
        if c == 0 then None else Some (e1 + e2, c)
      )
      ys

mul_poly : SparsePoly -> SparsePoly -> SparsePoly
let mul_poly xs ys =
  List.fold_left (fun acc term -> add_poly acc (mul_term term ys)) [] xs

int_pow : Int -> Int -> Int
let rec int_pow base exp =
  if exp <= 0 then
    1
  else if exp % 2 == 0 then
    let half = int_pow base (exp / 2)
    half * half
  else
    base * int_pow base (exp - 1)

eval_poly : Int -> SparsePoly -> Int
let eval_poly x terms =
  List.fold_left (fun acc (e, c) -> acc + c * int_pow x e) 0 terms

format_term : (Int, Int) -> String
let format_term (e, c) =
  if e == 0 then
    "\{c}"
  else if e == 1 then
    if c == 1 then "x" else "\{c}x"
  else if c == 1 then
    "x^\{e}"
  else
    "\{c}x^\{e}"

format_poly : SparsePoly -> String
let format_poly terms =
  match terms with
  | [] -> "0"
  | _ -> String.join " + " (List.map format_term terms)

// (1 + x^10) * (1 + x^10) = 1 + 2x^10 + x^20
squared_text : String
let squared_text = format_poly (mul_poly [(0, 1), (10, 1)] [(0, 1), (10, 1)])
```

## Dense vs sparse representations

| Aspect | Dense `List a` ([Blow your mind](../blow-your-mind/#polynomials)) | Sparse `List (Int, Int)` (this page) |
| - | - | - |
| Representation | `[c0, c1, c2, ...]` by position | Sorted `[(e0, c0), (e1, c1), ...]` |
| `1 + x^1000` | 1,001 entries (999 zeros) | 2 entries: `[(0, 1), (1000, 1)]` |
| Addition | Zip elementwise | Linear merge on exponents |
| Multiplication | Algebraic recurrence, no indices | Sum of shifted term products |
| Best fit | Low-degree or dense series | High-degree sparse polynomials |

## See also

- [Idioms that blow your mind — Polynomials](../blow-your-mind/#polynomials) —
  dense polynomial arithmetic through a `Ring` type class.
- [Classes and instances](../../reference/classes/) — `Semigroup`, `Monoid` and
  `Foldable` in Flick.
- [Add polynomials](https://wiki.haskell.org/Add_polynomials) — the original
  HaskellWiki note.
