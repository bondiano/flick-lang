---
title: "FLICK-T097"
---

A `fun` or a section that a shorter form spells the same is an error, with a
safe fix that writes that form; `[lint] short-functions = "warn"` in
`flick.toml` makes it a warning and `"off"` turns it off. The forms, from the most preferred:

- an accessor: `fun p -> p.price` is `.price`;
- an operator: `fun a b -> a + b` is `(+)`, and `fun b -> not b` is `not`;
- an operator section: `fun x -> x * 2` is `(* 2)`, `fun x -> 10 / x` is
  `(10 /)`;
- an anonymous section: `fun x -> x.price * 0.9` is `(_.price * 0.9)`;
- a numbered section: `fun a b -> b - a` is `(_2 - _1)`.

A replacement is offered only when it has fewer tokens, or as many and an
earlier form above. Each one is the same function: a section is checked
and run as the `fun` it stands for, so types, effects and the order of
evaluation do not change. A `fun` whose parameter is a pattern, is bound
again inside, sits under another owner of holes or a `task`, `lazy` or
`fun`, or carries a comment is left alone.

```flick keep
module App.Example exposing (prices)

prices : List { price : Float } -> List Float
let prices items = List.map (fun item -> item.price) items
```

The fix writes:

```flick keep
module App.Example exposing (prices)

prices : List { price : Float } -> List Float
let prices items = List.map .price items
```
