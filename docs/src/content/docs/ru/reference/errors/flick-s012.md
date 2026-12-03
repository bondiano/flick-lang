---
title: "FLICK-S012"
source_hash: "bbddc5007ed46c27"
---

Шаблон связывает свои имена непоследовательно. Каждая альтернатива or-шаблона `p | q` должна связывать ровно одинаковые имена (проверяющий также требует одинаковые типы), чтобы тело ветви могло использовать их независимо от того, какая альтернатива совпала. Имя может быть связано только один раз одним шаблоном или параметрами одной функции.

```flick
# type Shape = Square Float | Circle Float | Rect Float Float
area : Shape -> Float
let area = fun
  | Square side | Circle side -> side * side
  | Rect width height when width == height -> width * width
  | Rect width height -> width * height
```
