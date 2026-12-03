---
title: "FLICK-T099"
---

The arms of a type-level `match` cover every index of the scrutinee's kind.
Each member of a `kind` needs an arm, `0` and `Succ n` cover `Nat`, `[]` and
`[x, ...rest]` cover a list, and numbers, characters, symbols and types need
an arm with a variable or `_`.

```flick fail T099
kind Tree k = Leaf k | Fork (Tree k) (Tree k)

type Leftmost : forall k. Tree k -> k
type let rec Leftmost t =
  match t with
  | Leaf x -> x
```

Add the missing arm:

```flick
kind Tree k = Leaf k | Fork (Tree k) (Tree k)

type Leftmost : forall k. Tree k -> k
type let rec Leftmost t =
  match t with
  | Leaf x -> x
  | Fork l _ -> Leftmost l
```
