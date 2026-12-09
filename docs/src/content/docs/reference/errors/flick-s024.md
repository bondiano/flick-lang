---
title: "FLICK-S024"
---

Parentheses or a tuple that hold `_` or the numbered placeholders `_1`,
`_2`, … of their own expression are an expression section: a function of
those holes. `(_.price * 0.9)` takes one argument, `(_2 - _1)` takes two in
the order of their numbers, and both uses in `(_1 + _1)` are one parameter.

A section names a function only when its holes say how many parameters it
has and in which order:

- it has one `_`, or numbered placeholders from `_1` without gaps, never
  both;
- a hole alone, `(_)` or `(_1)`, is no function: write `fun x -> x`, or
  `identity` with `std`;
- an operator section `(+ 1)` or a type annotation `(e : T)` owns no hole.

A hole belongs to the innermost parentheses around it: `(_1 + (_2 * 2))`
has two sections, and the inner one lacks `_1`.

```flick fail S024
module App.Example exposing (sum)

sum : Int -> Int -> Int
let sum = (_ + _)
```

Number the parameters:

```flick keep
module App.Example exposing (sum)

sum : Int -> Int -> Int
let sum = (_1 + _2)
```
