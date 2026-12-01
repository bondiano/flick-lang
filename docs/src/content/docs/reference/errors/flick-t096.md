---
title: "FLICK-T096"
---

A type here must be a type the checker can compare, but it is a type-level
computation that does not reduce to one: an application of a `type let`, a
literal index, a list, an operator, `fun`, `if` or `match`. This compiler
parses and checks the declarations of type-level functions, but does not
reduce their applications yet.

```flick fail T096
type Id : Type -> Type
type let Id t = t

f : Id Int -> Int
let f x = x
```

Write the type the computation stands for:

```flick
f : Int -> Int
let f x = x
```
