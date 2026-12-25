---
title: "FLICK-S034"
---

Write one optimization mode before the signature or the `let` of a top-level
function. The available modes are `speed`, `size` and `none`.

```flick fail S034
module App.Example exposing (double)

@optimize(fast)
double : Int -> Int
let double x = x * 2
```

To favor faster execution, use `@optimize(speed)` or `@optimize speed`.

```flick
module App.Example exposing (double)

@optimize(speed)
double : Int -> Int
let double x = x * 2
```
