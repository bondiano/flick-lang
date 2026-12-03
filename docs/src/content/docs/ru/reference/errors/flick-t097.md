---
title: "FLICK-T097"
source_hash: "5deb0e255e8d2351"
---

`fun` или секция, которую более короткая форма записывает так же, — ошибка
с безопасным исправлением на эту форму; `[lint] short-functions = "warn"`
в `flick.toml` делает её предупреждением, а `"off"` отключает. Формы, от
самой предпочтительной:

- аксессор: `fun p -> p.price` — это `.price`;
- оператор: `fun a b -> a + b` — это `(+)`, а `fun b -> not b` — это `not`;
- секция оператора: `fun x -> x * 2` — это `(* 2)`, `fun x -> 10 / x` —
  `(10 /)`;
- анонимная секция: `fun x -> x.price * 0.9` — это `(_.price * 0.9)`;
- нумерованная секция: `fun a b -> b - a` — это `(_2 - _1)`.

Замена предлагается, только если в ней меньше токенов или столько же, но
форма стоит в списке выше. Каждая замена — та же функция: секция
проверяется и выполняется как `fun`, который она обозначает, поэтому типы,
эффекты и порядок вычисления не меняются. `fun`, у которого параметр —
образец, переопределён внутри, стоит под другим владельцем дырок или под
`task`, `lazy` или `fun` либо содержит комментарий, не трогается.

```flick keep
module App.Example exposing (prices)

prices : List { price : Float } -> List Float
let prices items = List.map (fun item -> item.price) items
```

Исправление записывает:

```flick keep
module App.Example exposing (prices)

prices : List { price : Float } -> List Float
let prices items = List.map .price items
```
