---
title: "FLICK-T074"
---

# A record in the braces of an `if` branch

Braces right after `then` or `else` hold statements when they update in-scope
`let mut` variables, as the braces after `do` and `loop` do:
`if low > high then { low = b; high = a }`. Unambiguous records — record
spreads (`{ ...item; done = true }`) and record literals whose labels do not
name an in-scope `let mut` variable (`if ok then { a = 1; b = 2 } else { a = 0; b = 0 }`) —
work directly without parentheses. When a branch label collides with an
in-scope `let mut` variable in a record position, wrap the record in
parentheses (`then ({ a = 1; b = 2 })`) to disambiguate it.

```flick
module App.Order exposing (ordered, finish, pick)

ordered : Int -> Int -> (Int, Int)
let ordered a b =
  let mut low = a
  let mut high = b
  if low > high then {
    low = b
    high = a
  }
  (low, high)

type alias Item = { title : String; done : Bool }

finish : Item -> Item
let finish item = if item.done then item else { ...item; done = true }

pick : Bool -> { id : Int; name : String }
let pick yes =
  let mut id = 0
  ignore id
  if yes then ({ id = 1; name = "Ada" }) else ({ id = 2; name = "Bo" })
```

`flick check --fix --only T074` puts each ambiguous record in parentheses.
