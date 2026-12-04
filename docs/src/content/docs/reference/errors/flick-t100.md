---
title: "FLICK-T100"
---

Reducing a type-level computation takes a bounded number of steps, and its
calls nest a bounded depth outside tail position. A computation that needs
more is reported where its type is written, rather than slowing the checker
or the editor down without end. A call that no branch selects costs nothing:
its argument is computed only when the body uses it.

```flick fail T100
type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m

type Tag (n : Nat) = Tag

slow : Tag (Count 1000000) -> Unit
let slow _ = ()
```

Compute less, or let a branch that is not taken hold the expensive call:

```flick
kind Truth = Yes | No

type If : forall k. Truth -> k -> k -> k
type let If b yes no = if b then yes else no

type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m

type Tag (n : Nat) = Tag

fast : Tag (If Yes 3 (Count 1000000)) -> Unit
let fast _ = ()
```
