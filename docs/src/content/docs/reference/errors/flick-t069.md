---
title: "FLICK-T069"
---

`name = value` assigns a `let mut` variable of the function it is in. A
name bound by plain `let`, a parameter, a pattern variable, a definition of
the module or an import cannot be assigned. Declare the variable with
`let mut` (the fix adds it where that declaration is valid), or bind a new name with
`let`.

`let mut` is not allowed directly in a `do` block or a `for` clause. Those
declarations receive no automatic insertion; use an ordinary function or loop body.
The fix is also withheld when mutation would cross a function, task, handler-arm
or comprehension boundary.

```flick
module App.Count exposing (next)

next : Int -> Int
let next n =
  let mut count = n
  count = count + 1
  count
```

A record field is assigned with `record.field = value` only when its type
declares it `mut`; the error leads to the declaration. An `atomic` field is
not assigned: `field = field + 1` would read it and write it back as two
accesses, and a write of another fiber can come between them. Use an operation
of `Atomic`, which is one access. No fix does it, because it changes what the
program does.

```flick fail T069
module App.Rename exposing (..)

type alias Counter = { id : Int; mut count : Int }

renumber : Counter ->{State} Unit
let renumber c = c.id = 5
```

```flick
module App.Hits exposing (..)

import Atomic
import Record

type alias Hits = { atomic hits : Int }

hit : Hits ->{State} Int
let hit h = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 h
```
