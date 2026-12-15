---
title: "FLICK-T026"
---

A module evaluates its top-level bindings when it loads. Flick forbids
`let assert` there even when `no-let-assert = false`. Use `match` to handle
each case, or return an `Option` from a function when a value may be absent.

```flick
module App.Config exposing (port)

port : List Float -> Option Float
let port = List.head
```
