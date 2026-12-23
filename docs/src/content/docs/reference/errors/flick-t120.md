---
title: "FLICK-T120"
---

A value that moves to another execution owner must not leave behind state
that its old owner can still reach. `Send a` holds when every part of a
value of `a` can move: immutable data, `atomic` fields whose payload is
`Share`, and exclusive owners (`Owned`) whose fields are `Send`. An
ordinary mutable record, a `Ref` cell and a `Local` handle stay with their
owner, so a value that reaches one is not `Send`. A function or a
computation is `Send` only under the qualifier `^{}`, which rules out such
captures. When a closure written in a call such as `Fiber.spawn` captures
one, the error points at the captured name. A type without a body has the capabilities its module publishes.
The compiler derives `Send`; a program cannot declare an instance of it
(`FLICK-C012`). The error names the path from the value to the part that
cannot move.

```flick fail T120
module App.SendCell exposing (..)

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

type alias Job = { id : Int; cell : Ref Int }

hand : Job -> Unit
let hand job = need_send job
```

Move the state into an exclusive owner, which takes its fields with it:

```flick
module App.SendOwner exposing (..)

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

type alias Counter = { id : Int; mut count : Int }

hand : Owned Counter -> Unit
let hand counter = need_send counter
```
