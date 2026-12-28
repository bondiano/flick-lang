---
title: "FLICK-T101"
---

A type-level call equals a type only once it reduces. When the call waits
for a type that is not known yet, as `ElemOrSelf t` waits for `t`, the
checker keeps the equality and decides it when `t` is known. A call is
never taken apart: `F a ~ F b` says nothing of `a` and `b`, since a function
may give one answer for many arguments. Two calls that wait are equal when
they call one function and their arguments reduce to the same types, so
`Pick b (1 + 1)` is `Pick b 2`; `n + 1` and `1 + n` with `n` unknown are not
the same. An equality still waiting at the end of the definition is this
error.

```flick fail T101
type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

first : ElemOrSelf t -> Int
let first x = x
```

Give the call what it needs to reduce, here a known `t`:

```flick
type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

first : ElemOrSelf (List Int) -> Int
let first x = x
```
