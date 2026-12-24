---
title: "FLICK-T107"
---

A value whose type does not implement `Discard` (such as a `linear` type or
`Once`) must be transferred or explicitly consumed along every continuing path.
Leaving it unused at scope exit, binding it to `_`, omitting it in a record
pattern, overwriting it in a `let mut` variable, or consuming it in only one
branch of an `if` or `match` would silently drop the obligation.

```flick fail T107
module App.Unconsumed exposing (..)

linear type Ticket = Ticket Int

bad : Ticket -> Int
let bad t = 0
```

A foreign function with `retention call` borrows the value and consumes
nothing. Bind the value to a name, lend it in a direct call and consume it
afterwards; a temporary, or an argument of the function used as a value, would
be lost when the call returns.

Consume or return the linear value on every path:

```flick
module App.Unconsumed exposing (..)

linear type Ticket = Ticket Int

good : Ticket -> Int
let good (Ticket n) = n
```
