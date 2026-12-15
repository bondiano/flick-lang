---
title: "FLICK-T027"
---

Flick rejects `let assert` by default. A failed assertion raises a defect
that the function's error row does not show. If the pattern always matches,
use plain `let`. Otherwise handle the missing cases with `let … else` or
`match`. If you use the `match` fix, replace each `todo` with a result.

For an internal invariant, a project can allow assertions in blocks by
setting `no-let-assert = false` under `[lint]` in `flick.toml`.

```flick
module App.Config exposing (port)

port : List Float -> Float
let port ports =
  match ports with
  | [first, ..._] -> first
  | [] -> 8080
```
