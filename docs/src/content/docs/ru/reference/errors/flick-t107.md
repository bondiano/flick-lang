---
title: "FLICK-T107"
source_hash: "e8ab64ea53ff3333"
---

Значение, чей тип не реализует `Discard` (например, тип `linear` или `Once`),
должно быть передано или явно потреблено на каждом продолжающемся пути.
Оставить его неиспользованным при выходе из области видимости, связать с `_`,
опустить в шаблоне записи, перезаписать в переменной `let mut` или потребить
только в одной ветке `if` или `match` означает тихо потерять обязательство.

```flick fail T107
module App.Unconsumed exposing (..)

linear type Ticket = Ticket Int

bad : Ticket -> Int
let bad t = 0
```

Потребите или верните линейное значение на каждом пути:

```flick
module App.Unconsumed exposing (..)

linear type Ticket = Ticket Int

good : Ticket -> Int
let good (Ticket n) = n
```
