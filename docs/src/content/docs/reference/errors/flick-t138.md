---
title: "FLICK-T138"
---

`Static.area` and `Static.table` reserve storage before the program runs:
each instance of the program fills every reservation before `main` starts.
So a reservation can only be the whole body of a top-level `let` that takes
no parameters, and the compiler must know everything it reserves. The
location must be an `Arena` witness, and an area cannot be in read-only
flash. The layout must be a record written in place, with an `Arena`
element witness and an alignment that is a power of two no smaller than the
element. The type of the value must fix the element count. An area's fill
must be a constant number, and a table must list exactly that many constant
numbers. The diagnostic points at the part that is not known.

```flick fail T138
module App.ReservedPerCall exposing (..)

import Arena
import Buffer
import Static exposing (Area)

four : Buffer.Size 4
let four = Buffer.double (Buffer.double Buffer.one)

scratch : Unit -> Area Buffer.Managed 4 UInt8
let scratch () = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = four } 0
```

Reserve the storage once at the top level and claim it where it is needed:

```flick
module App.ReservedOnce exposing (..)

import Arena
import Buffer
import Static exposing (Area)

four : Buffer.Size 4
let four = Buffer.double (Buffer.double Buffer.one)

scratch : Area Buffer.Managed 4 UInt8
let scratch = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = four } 0
```
