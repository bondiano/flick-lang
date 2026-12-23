---
title: "FLICK-T142"
---

`List.get_proven i xs` returns the element itself, not an `Option`, so the
code around it must prove that the index is within the list: `i >= 0` and
`i < List.length xs`. The facts come from the conditions the call runs under:
a branch of `if`, or the left side of `&&` and `||`. `Bytes.get_proven`,
`Chunk.get_proven` and `Buffer.get_proven` follow the same rule with
`Bytes.length`, `Chunk.size` and `Buffer.length`. The error names the
inequality that is missing.

```flick fail T142
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int
let pick i xs = if i < List.length xs then List.get_proven i xs else 0
```

Check both bounds, or use `List.get`, which returns `None` for an index
outside the list:

```flick
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int
let pick i xs =
  let n = List.length xs
  if i >= 0 && i < n then List.get_proven i xs else 0
```

A fact is about one value. The length of another list, an index bound again
to another value, a `let mut` variable and the capacity of a buffer prove
nothing here. Arithmetic is not read, because `Int` wraps: bind the result
with `let j = i + 1` and compare `j`. The body of a function or a task starts
without the facts around it, since it runs later.

The operation is not a function value: it cannot be passed, piped into or
applied to the index alone. The check of the bounds when the program runs is
still there; a proof changes the type of the result, not the speed.
