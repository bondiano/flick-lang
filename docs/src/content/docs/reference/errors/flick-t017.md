---
title: "FLICK-T017"
---

Retired. Flick now infers self-recursion and mutual recursion between
top-level functions. Existing `let rec` and `rec { … }` declarations
remain valid. See `FLICK-T149` for removing redundant markers.

```flick
is_even : Float -> Bool
let is_even n = if n == 0 then true else is_odd (n - 1)

is_odd : Float -> Bool
let is_odd n = if n == 0 then false else is_even (n - 1)
```
