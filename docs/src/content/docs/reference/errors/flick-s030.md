---
title: "FLICK-S030"
---

`use p … <- e` passes the statements after it in its block to `e`, as the
body of a function of the patterns: it means `e (fun p … -> rest)`. A `use`
with nothing after it in its block has no body to pass. Write the
statements that use the bound names below it, at its column, or apply `e`
to a function yourself.

```flick fail S030
module App.Example exposing (greet)

with_name : (String -> String) -> String
let with_name f = f "Ada"

greet : Unit -> String
let greet () =
  use name <- with_name
```

Write the rest of the block after `use`:

```flick
module App.Example exposing (greet)

with_name : (String -> String) -> String
let with_name f = f "Ada"

greet : Unit -> String
let greet () =
  use name <- with_name
  "Hello, " ++ name
```
