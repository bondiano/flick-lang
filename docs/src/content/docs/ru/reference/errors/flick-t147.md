---
title: "FLICK-T147"
source_hash: "a058019b10e7e67e"
---

Атрибут `@optimize` можно задать только для функции Flick верхнего уровня
с телом. Сигнатура и определение относятся к одной функции, поэтому укажите
атрибут один раз. В режиме `@optimize(none)` компилятор сохраняет вызов
функции без встраивания.

```flick fail T147
module App.Example exposing (double)

@optimize(none)
@inline always
double : Int -> Int
let double x = x * 2
```

Уберите `@inline` или `@inline always`. Атрибут `@inline never` можно оставить.

```flick
module App.Example exposing (double)

@optimize(none)
double : Int -> Int
let double x = x * 2
```
