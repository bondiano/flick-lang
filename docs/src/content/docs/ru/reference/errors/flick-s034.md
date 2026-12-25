---
title: "FLICK-S034"
source_hash: "ea5fdf69b4cb62af"
---

Укажите один режим оптимизации перед сигнатурой или `let` функции верхнего
уровня. Доступны режимы `speed`, `size` и `none`.

```flick fail S034
module App.Example exposing (double)

@optimize(fast)
double : Int -> Int
let double x = x * 2
```

Чтобы отдать приоритет скорости выполнения, напишите `@optimize(speed)`
или `@optimize speed`.

```flick
module App.Example exposing (double)

@optimize(speed)
double : Int -> Int
let double x = x * 2
```
