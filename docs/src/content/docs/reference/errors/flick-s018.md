---
title: "FLICK-S018"
---

In an expression, `_` is a direct argument of an application (`f a _ c`,
meaning `fun h -> f a h c`) or a hole of the parentheses around it, which are
then an expression section (`(_ + 1)`, `(_.name)`). Outside both it stands for
nothing: alone, on either side of a pipe (`x |> _`), as a callee, in a list or
record literal, or as `_.name` without parentheses.

Put the expression in parentheses to make it a section, write a `fun`, or
`todo` for code not written yet. Wildcards in patterns (`| _ -> …`) and type
holes in signatures (`x : _`) are unchanged.

```flick fail S018
module App.Example exposing (pair)

pair : List String
let pair = [_, "world"]
```

Write a `fun` instead:

```flick
module App.Example exposing (with_world)

with_world : String -> List String
let with_world name = [name, "world"]
```
