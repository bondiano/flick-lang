---
title: "FLICK-T110"
---

A `control` handler captures the rest of its `try` body as `resume`, and an
`abort` handler discards that continuation. When a non-duplicable (`!Dup`) value
is live across the handled operation, resuming more than once would duplicate
it; when a linear (`!Discard`) value is live, dropping `resume` or aborting
would lose its obligation.

```flick fail T110
module App.ResumeOwnership exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

effect Step =
  control step : Unit ->{} Int

bad : Ticket ->{} Int
let bad t =
  try
    let n = Step.step ()
    n + use_ticket t
  with
  | Step.step () -> resume 1 + resume 2
```

Resume exactly once when live linear obligations cross a `control` operation:

```flick
module App.ResumeOwnership exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

effect Step =
  control step : Unit ->{} Int

good : Ticket ->{} Int
let good t =
  try
    let n = Step.step ()
    n + use_ticket t
  with
  | Step.step () -> resume 1
```
