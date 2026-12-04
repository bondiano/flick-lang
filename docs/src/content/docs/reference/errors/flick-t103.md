---
title: "FLICK-T103"
---

A `type let rec` is kept to reduce only when every call of itself passes,
at one and the same parameter, a part that a `match` takes from it: `rest`
of `[x, ...rest]`, `m` of `Succ m`, a field of a kind member, or the rest
`Symbol.Uncons` gives of a symbol. Such a part is smaller, so reduction
ends; the other parameters may grow. A refused body keeps its calls
waiting.

```flick fail T103
type Loop : Nat -> Nat
type let rec Loop n = Loop n
```

Call the function on a part of the parameter:

```flick
type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m
```
