---
title: "FLICK-T111"
---

An `erased` annotation marks a pure function parameter (`->`, not `->{…}`) whose
value is a compile-time witness: a user-defined ADT or GADT with a single
statically determined constructor, no payload fields, and no class constraints.
Because the parameter is omitted from runtime signatures, calls, and single-arm
matches before optimization, the compiler rejects invalid witness types,
non-witness call arguments, runtime escapes (returning it, placing it in data
structures, or passing it to a non-erased parameter), and runtime branching on
erased data (multiple arms, `when` guards, or or-patterns).

```flick fail T111
module App.ErasedWitness exposing (..)

kind BatchShape = Empty | Present

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

bad : erased (NonEmptyEvidence s) -> NonEmptyEvidence s
let bad ev = ev
```

Use an `erased` witness only to refine indices in a single unguarded `match`
arm or forward it to another `erased` parameter:

```flick
module App.ErasedWitness exposing (..)

kind BatchShape = Empty | Present

type Batch (s : BatchShape) a =
  | EmptyBatch : Batch Empty a
  | FilledBatch a (List a) : Batch Present a

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

head_value : erased (NonEmptyEvidence s) -> Batch s a -> a
let head_value ev batch =
  match ev with
  | PresentEvidence ->
    match batch with
    | FilledBatch first _ -> first
```
