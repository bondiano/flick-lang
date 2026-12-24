---
title: "FLICK-T119"
---

While an `Owned` record is lent to a callback, the callback's view is the only
path to the record. The owner binding is frozen until the callback returns.
Using it, moving it or starting another loan of it inside the callback is
rejected, because each would give a second path to storage the view may be
changing. This holds at any depth, inside the callbacks of loans of other
owners too. Shared loans (`borrow_read`) of the same owner may nest; an
exclusive loan (`borrow_owned`) conflicts with any other loan of that owner.
A shared loan's callback is pure, so no exclusive loan may start inside it,
whatever owner it lends. Inside exclusive loans it may read the mutable fields
of their views, but an assignment to one of them, or a call of a `->{mut s}`
helper on it, is rejected too. An exclusive loan of a view's field,
`borrow_owned lo.inner (...)`, freezes the view `lo` in the same way: naming
it, or stepping its region through a closure, is rejected until the field's
callback returns. The diagnostic points at the conflicting use, loan or write
and at the call where the enclosing loan starts.

A foreign function with `retention call` borrows a value that cannot be
duplicated in the same way: until the call returns, its other arguments cannot
use the value or lend it again.

```flick fail T119
module App.Frozen exposing (..)

type alias Counter = { id : Int; mut count : Int }

take : Owned Counter -> Int
let take c =
  ignore c
  0

bump_and_take : Owned Counter ->{State} Int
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

bump_then_take : Owned Counter ->{State} Int
let bump_then_take c =
  let n =
    borrow_owned c (fun loc ->
      loc.count = loc.count + 1
      loc.count
    )
  n + take c
```
