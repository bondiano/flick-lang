---
title: "FLICK-T106"
source_hash: "7d0fb76693785f29"
---

Значение, чей тип не реализует `Dup` (например, тип `linear` или `affine`,
`Owned` или `Once`), перемещается при первом использовании. Повторное
обращение к тому же связыванию — в том числе дважды в одном выражении, через
повторяющийся нумерованный плейсхолдер вида `(_1, _1)` или на следующей
итерации цикла — привело бы к его дублированию.

```flick fail T106
module App.Moved exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

bad : Ticket -> (Int, Int)
let bad t = (use_ticket t, use_ticket t)
```

Потребите значение ровно один раз или верните нового владельца из первого шага:

```flick
module App.Moved exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

good : Ticket -> Int
let good t = use_ticket t
```
