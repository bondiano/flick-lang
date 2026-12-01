---
title: "FLICK-S022"
---

A numbered placeholder `_1`, `_2`, … stands for a parameter of the
expression section that encloses it, such as `(_2 - _1)`. Outside a section
it refers to nothing.

```flick fail S022
module App.Example exposing (twice)

twice : Int -> Int
let twice x = _1 * 2
```

Name the parameter:

```flick
module App.Example exposing (twice)

twice : Int -> Int
let twice x = x * 2
```
