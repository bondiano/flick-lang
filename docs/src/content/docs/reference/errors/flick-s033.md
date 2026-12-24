---
title: "FLICK-S033"
---

`@no_alloc` asks the compiler to confirm that the top-level function declared
after it allocates no memory while it runs. It stands before the function's
signature or its `let`. It takes nothing, or `when` and a condition over
environment tags, written as in `@native`. Anything else after the name, or an
attribute that no top-level declaration follows, as inside a class, an instance
or a service, or before the module header, an import or a module, is reported.

```flick fail S033
module App.Example exposing (double)

@no_alloc always
double : Int -> Int
let double x = x + x
```

Write `@no_alloc`, or name the targets that have to confirm it:

```flick
module App.Example exposing (double)

@no_alloc when wasm
double : Int -> Int
let double x = x + x
```
