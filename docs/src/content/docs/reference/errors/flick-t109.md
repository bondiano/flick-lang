---
title: "FLICK-T109"
---

Reading a field from mutable or shared storage leaves the value inside the
storage slot, so the read duplicates it. A field whose type does not implement
`Dup` cannot be copied out by an ordinary field read.

```flick fail T109
module App.StorageRead exposing (..)

affine type Lease = Lease Int

bad : Unit ->{State} Lease
let bad () =
  let box : Owned { mut lease : Lease } = { lease = Lease 1 }
  box.lease
```

Store `Dup` values in fields that are read by copy, or read a duplicable
projection instead:

```flick
module App.StorageRead exposing (..)

good : Unit ->{State} Int
let good () =
  let box : Owned { mut count : Int } = { count = 1 }
  box.count
```
