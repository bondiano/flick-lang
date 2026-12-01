---
title: "FLICK-S023"
---

An operator section gives one operand of a binary operator and leaves the
other one to its argument: `(/ 10.0)` divides its argument by ten and
`(10.0 /)` divides ten by it. `(+)` is the operator as a function of two
arguments. The sections exist for `+ - * / % ** ++ == != < <= > >=`;
`(- x)` stays a negation, so subtracting a constant is `(_ - x)`.

The section's operator must be the root of the expression its missing
operand completes, so the given operand binds tighter than the operator:
`(+ 10 * 2)` and `(10 * 2 +)` are sections, `(* 10 + 2)` and `(10 + 2 *)`
are not. `&&`, `||`, `orelse`, pipes and composition have no section.

```flick fail S023
module App.Example exposing (scaled)

scaled : List Int -> List Int
let scaled xs = List.map (* 10 + 2) xs
```

Parenthesize the operand, or write a `fun`:

```flick
module App.Example exposing (scaled)

scaled : List Int -> List Int
let scaled xs = List.map (fun x -> x * (10 + 2)) xs
```
