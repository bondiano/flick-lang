---
title: "FLICK-T134"
---

`BufferPool.borrow` lends a lease's slot to a synchronous callback as a value
of type `Slot u n a`. The region `u` exists only while the callback runs, and
the lease is usable again once it returns. So nothing that reaches the slot
may outlive the callback: not the slot itself, not a record, tuple or
constructor holding it, and not a closure or task that reads or writes it.
Any of these would keep a path to the slot's elements after the lease is
released and the slot is lent to its next holder. The diagnostic points at
the value that leaves and at the call where the loan starts.

```flick fail T134
module App.LeakedSlot exposing (..)

import Buffer
import BufferPool exposing (Lease)

peek_later : Lease t Buffer.Managed 4 UInt8 ->{State} Lease t Buffer.Managed 4 UInt8
let peek_later lease =
  let kept = BufferPool.borrow lease (fun slot -> (slot, BufferPool.capacity slot))
  ignore kept
  lease
```

Do the work inside the callback and return a plain value:

```flick
module App.CopyNow exposing (..)

import Buffer
import BufferPool exposing (Lease)

copy : Lease t Buffer.Managed 4 UInt8 ->{State} (List UInt8, Lease t Buffer.Managed 4 UInt8)
let copy lease =
  let elements = BufferPool.borrow lease (BufferPool.copy_out _)
  (elements, lease)
```
