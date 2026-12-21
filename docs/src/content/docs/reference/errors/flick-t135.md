---
title: "FLICK-T135"
---

While a lease lends its slot to a callback, the slot is the only path to its
elements. The lease binding is frozen until the callback returns. Using it
inside the callback, whether releasing it, handing it on or lending it again,
is rejected: the slot could go back to the pool and on to another holder
while the callback still writes it. This holds at any depth, inside the
callbacks of other loans too. The diagnostic points at the conflicting use
and at the call where the loan starts.

```flick fail T135
module App.LentTwice exposing (..)

import Buffer
import BufferPool exposing (Lease)

clear : Lease t Buffer.Managed 4 UInt8 ->{State} Unit
let clear lease =
  BufferPool.borrow lease (fun slot ->
    BufferPool.fill 0 slot
    BufferPool.borrow lease (BufferPool.fill 1 _)
  )
  BufferPool.release lease
```

Use the slot inside the callback and the lease after it returns:

```flick
module App.ReleasedAfter exposing (..)

import Buffer
import BufferPool exposing (Lease)

clear : Lease t Buffer.Managed 4 UInt8 ->{State} Unit
let clear lease =
  BufferPool.borrow lease (BufferPool.fill 0 _)
  BufferPool.release lease
```
