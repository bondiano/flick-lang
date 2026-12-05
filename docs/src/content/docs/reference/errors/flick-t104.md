---
title: "FLICK-T104"
---

A `type let rec` may only call itself, with all its parameters: it may not
pass itself to another function, keep itself in a value, apply itself
partly, or reach itself through other declarations of its module. Once it
is checked, its callers may pass it on, as in `Map (Map Not)`.

```flick fail T104
type Apply : forall k l. (k -> l) -> k -> l
type let Apply f x = f x

type Hidden : Nat -> Nat
type let rec Hidden n = Apply Hidden n
```

Call it directly on a part of a parameter:

```flick
type Hidden : Nat -> Nat
type let rec Hidden n =
  match n with
  | 0 -> 0
  | Succ m -> Hidden m
```
