---
title: "FLICK-S021"
---

`_1`, `_2`, … are numbered placeholders, not names. They cannot name a
binding, a parameter, a record field, a type variable or a declaration.
Names such as `_1_value` and `value_1` are still allowed.

A project written before placeholders existed can rename its `_1` bindings
and their uses with `flick migrate numbered-placeholders`: it prints the
edits, writes them with `--write`, and reports exposed names and ambiguous
parentheses instead of rewriting them.

```flick fail S021
module App.Example exposing (sum)

sum : Int -> Int -> Int
let sum _1 _2 = _1 + _2
```

Use ordinary names:

```flick
module App.Example exposing (sum)

sum : Int -> Int -> Int
let sum a b = a + b
```
