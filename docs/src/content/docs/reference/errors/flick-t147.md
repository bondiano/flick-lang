---
title: "FLICK-T147"
---

Only a top-level Flick function with a body can have an `@optimize` hint.
The signature and the definition belong to the same function, so use the
hint once. With `@optimize(none)`, the function must stay out of line.

```flick fail T147
module App.Example exposing (double)

@optimize(none)
@inline always
double : Int -> Int
let double x = x * 2
```

Remove `@inline` or `@inline always`. You can keep `@inline never`.

```flick
module App.Example exposing (double)

@optimize(none)
double : Int -> Int
let double x = x * 2
```
