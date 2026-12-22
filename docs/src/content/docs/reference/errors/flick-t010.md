---
title: "FLICK-T010"
---

No input reaches this arm or alternative. Earlier patterns may cover all
its values, or the input type may rule it out. If a single earlier pattern
covers it, the diagnostic points there. Put a more specific case first
if it needs its own result.

The editor can remove a redundant arm. When only one alternative of an
or-pattern is unreachable, the quick fix keeps the other alternatives
and their shared body.

```flick fail T010
sign : Float -> String
let sign n =
  match n with
  | _ -> "other"
  | 0 -> "zero"
```
