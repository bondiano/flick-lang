---
title: "FLICK-T108"
---

A closure or partial application that captures a non-duplicable (`!Dup`) value
moves that owner into its environment when created, so it can run at most once
and has type `Once (...)`. It cannot be passed where a reusable function is
expected, nor converted from `Once` back to a reusable function.

```flick fail T108
module App.OneShot exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

run_reusable : (Unit -> Int) -> Int
let run_reusable f = f ()

bad : Ticket -> Int
let bad t = run_reusable (fun () -> use_ticket t)
```

Accept a `Once` callable when the closure runs at most once:

```flick
module App.OneShot exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

run_once : Once (Unit -> Int) -> Int
let run_once f = f ()

good : Ticket -> Int
let good t = run_once (fun () -> use_ticket t)
```
