---
title: "FLICK-T012"
source_hash: "86118b927e0c59d7"
---

Рекурсивными могут быть только функции. Если в цикле зависимостей участвует
значение, его пришлось бы вычислять во время собственного определения.

```flick
# countdown : Float -> List Float
let countdown n =
  if n <= 0 then [] else [n] ++ countdown (n - 1)
```
