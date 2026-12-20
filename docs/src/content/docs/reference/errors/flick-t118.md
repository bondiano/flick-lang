---
title: "FLICK-T118"
---

A callback loan lends an `Owned` record to a synchronous callback as a view
of type `Local s r`. The region `s` exists only while the callback runs, and
the owner is usable again once it returns. So nothing that reaches the view
may outlive the callback: not the view itself, not a record, tuple or
constructor holding it, and not a closure or task that reads or writes it.
Any of these would leave a second path to the owner's storage beside the
owner. The diagnostic points at the value that leaves and at the call where
the loan starts.

```flick fail T118
module App.LeakedReader exposing (..)

type alias Counter = { id : Int; mut count : Int }

peek_later : Owned Counter ->{State} Int
let peek_later c =
  let read = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  read ()
```

Do the work inside the callback and return a plain value:

```flick
module App.ReadNow exposing (..)

type alias Counter = { id : Int; mut count : Int }

bump : Owned Counter ->{State} Int
let bump c =
  let n =
    borrow_owned c (fun loc ->
      loc.count = loc.count + 1
      loc.count
    )
  ignore c
  n
```
