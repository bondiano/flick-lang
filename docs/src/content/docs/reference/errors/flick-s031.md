---
title: "FLICK-S031"
---

In a `do` block and in the clauses of `for`, `p <- e` already binds: it
takes the value out of `e` through `Monad.flat_map`. There `use p <- e`
would mean something else than in an ordinary block, so it is not allowed.
Bind with `p <- e`, or pass a function to `e` with `fun`.

```flick fail S031
module App.Example exposing (next)

next : Option Int -> Option Int
let next a =
  do {
    use x <- a
    pure 1
  }
```

Bind with `<-`:

```flick
module App.Example exposing (next)

next : Option Int -> Option Int
let next a =
  do {
    x <- a
    pure (x + 1)
  }
```
