---
title: "FLICK-T026"
source_hash: "b3f746df65360d5b"
---

Модуль вычисляет значения верхнего уровня при загрузке. На этом уровне
Flick запрещает `let assert` даже при `no-let-assert = false`. Обработайте
все варианты через `match` или верните из функции `Option`, если значение
может отсутствовать.

```flick
module App.Config exposing (port)

port : List Float -> Option Float
let port = List.head
```
