---
title: "FLICK-T112"
---

A top-level function takes one `@inline` hint. A hint before the signature
and one before the `let` belong to the same function, so they are reported
as a duplicate when they are the same and as a conflict when they differ,
as `@inline always` and `@inline never`.

```flick fail T112
module App.Example exposing (double)

@inline always
double : Int -> Int
@inline never
let double x = x * 2
```

Keep one hint, before the signature or before the `let`:

```flick
module App.Example exposing (double)

@inline always
double : Int -> Int
let double x = x * 2
```
