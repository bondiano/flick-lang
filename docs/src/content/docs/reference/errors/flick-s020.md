---
title: "FLICK-S020"
---

A name made of `_` and ASCII digits is a numbered placeholder of an
expression section: `_1`, `_2`, … up to `_255`. An index starts at one and
has no leading zero, so `_0`, `_01` and `_002` are neither placeholders nor
names. `_1_value` and `value_1` stay ordinary names.

```flick fail S020
module App.Example exposing (count)

count : Int
let count =
  let _01 = 1
  _01 + 1
```

Give the binding an ordinary name:

```flick
module App.Example exposing (count)

count : Int
let count =
  let first = 1
  first + 1
```
