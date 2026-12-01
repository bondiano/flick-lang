---
title: "FLICK-S022"
source_hash: "ed1950b12d83a67c"
---

Нумерованный плейсхолдер `_1`, `_2`, … обозначает параметр охватывающей его
секции выражения, например `(_2 - _1)`. Вне секции он ни на что не ссылается.

```flick fail S022
module App.Example exposing (twice)

twice : Int -> Int
let twice x = _1 * 2
```

Назовите параметр:

```flick
module App.Example exposing (twice)

twice : Int -> Int
let twice x = x * 2
```
