---
title: "FLICK-T009"
---

A `match` must cover every possible input. The diagnostic shows up to eight
missing patterns and indicates when more remain. The quick fix can add
more arms than the message lists. Replace each `todo` with the intended result.
An arm with a `when` guard can fail, so cover its inputs with unguarded arms too.

A pattern in a `let` binding or a parameter must match every possible value.
Use `match` to handle a pattern that can fail.

```flick
describe : Option Float -> String
let describe value =
  match value with
  | Some 0 -> "zero"
  | Some _ -> "number"
  | None -> "nothing"
```
