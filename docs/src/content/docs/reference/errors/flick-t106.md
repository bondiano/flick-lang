---
title: "FLICK-T106"
---

A value whose type does not implement `Dup` (such as a `linear` or `affine`
type, `Owned`, or `Once`) is moved on its first use. Using the same binding a
second time — including on two arms of a single expression, through a repeated
section placeholder such as `(_1, _1)`, or across iterations of a loop — would
duplicate it.

```flick fail T106
module App.Moved exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

bad : Ticket -> (Int, Int)
let bad t = (use_ticket t, use_ticket t)
```

Consume the value once, or return a new owner from the first step:

```flick
module App.Moved exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

good : Ticket -> Int
let good t = use_ticket t
```
