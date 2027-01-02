---
title: "FLICK-T100"
---

Reducing a type-level computation takes a bounded number of steps, and its
calls nest a bounded depth outside tail position. The type nodes it builds,
the bytes of its symbols and the size of its numbers are bounded too. A
computation that needs more is reported where its type is written, rather
than slowing the checker or the editor down without end, and the message
names the limit that ran out. A call that no branch selects costs nothing:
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

The notes of the error point at the calls that spent most of that limit.
Here a note at `Count m` says that this call takes 99998 of the 100000
steps: the recursion is what to change, not the first call. A call is
charged for the work of its own body, not for the calls written there, and
an argument is charged where it is written, not where it is first needed. A
repeated call with the same arguments may reuse the result: it then costs
one step and the size of the result. Calls inside a function of another
module are reported together, at the name of that function.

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
