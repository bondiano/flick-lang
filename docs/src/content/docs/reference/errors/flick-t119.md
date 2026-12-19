---
title: "FLICK-T119"
---

While an `Owned` record is lent to a callback, the callback's view is the only
path to the record. The owner binding is frozen until the callback returns.
Using it, moving it or starting another loan of it inside the callback is
rejected, because each would give a second path to storage the view may be
changing. Shared loans (`borrow_read`) of the same owner may nest; an
exclusive loan (`borrow_owned`) conflicts with any other loan of that owner.
The diagnostic points at the conflicting use and at the call where the loan
starts.

```flick fail T119
module App.Frozen exposing (..)

type alias Counter = { id : Int; mut count : Int }

take : Owned Counter -> Int
let take c =
  ignore c
  0

bump_and_take : Owned Counter ->{} Int
let bump_and_take c =
  borrow_owned c (fun loc ->
    loc.count = loc.count + 1
    take c
  )
```

Use the view inside the callback and the owner after it returns:

```flick
module App.AfterLoan exposing (..)

type alias Counter = { id : Int; mut count : Int }

take : Owned Counter -> Int
let take c =
  ignore c
  0

bump_then_take : Owned Counter ->{} Int
let bump_then_take c =
  let n =
    borrow_owned c (fun loc ->
      loc.count = loc.count + 1
      loc.count
    )
  n + take c
```
