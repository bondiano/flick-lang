---
title: "FLICK-S032"
---

`@inline` is a hint for the top-level function declared after it, written
before the function's signature or its `let`. It takes `always`, `never` or
no argument. Any other argument, more than one, or a hint that no top-level
declaration follows, as inside a class, an instance or a service, or before
the module header, an import or a module, is reported.

```flick fail S032
module App.Example exposing (double)

@inline sometimes
double : Int -> Int
let double x = x * 2
```

Write `@inline`, `@inline always` or `@inline never`:

```flick
module App.Example exposing (double)

@inline always
double : Int -> Int
let double x = x * 2
```
