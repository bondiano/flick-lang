---
title: "FLICK-T018"
source_hash: "93f9cba7ad81cd49"
---

Паттерн конструктора содержит другое количество аргументов, чем принимает конструктор. `Circle Point Float` принимает два аргумента; поле записи — это один аргумент.

```flick
type Shape = Circle Float Float | Empty

radius : Shape -> Float
let radius = fun
  | Circle _ r -> r
  | Empty -> 0
```
