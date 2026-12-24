---
title: "FLICK-T144"
---

`@no_alloc` belongs to one top-level Flick function with a body. A function
takes it once, and it cannot also ask to be expanded with `@inline`: the
compiler checks the function as it stays in the program. A type, a class, a
`foreign` declaration or a value that is no function does not take it.

```flick fail T144
module App.Example exposing (limit)

@no_alloc
limit : Int
let limit = 10
```

Put it before a function, and join several conditions with `||`:

```flick
module App.Example exposing (square)

@no_alloc when wasm || vm
square : Int -> Int
let square x = x * x
```
