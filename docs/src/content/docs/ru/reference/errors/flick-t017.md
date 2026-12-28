---
title: "FLICK-T017"
source_hash: "d25cb1bf009329f8"
---

Выведена из употребления. Flick распознаёт саморекурсию и взаимную
рекурсию функций верхнего уровня. Записи `let rec` и `rec { … }`
по-прежнему допустимы. Как убрать лишние пометки, см. `FLICK-T149`.

```flick
is_even : Float -> Bool
let is_even n = if n == 0 then true else is_odd (n - 1)

is_odd : Float -> Bool
let is_odd n = if n == 0 then false else is_even (n - 1)
```
