---
title: "FLICK-T144"
source_hash: "a76b6b61306f49e1"
---

`@no_alloc` относится к одной функции Flick верхнего уровня с телом. Функция
принимает его один раз и не может одновременно просить подстановку через
`@inline`: компилятор проверяет функцию в том виде, в котором она остаётся в
программе. Тип, класс, объявление `foreign` и значение, которое не является
функцией, этот атрибут не принимают.

```flick fail T144
module App.Example exposing (limit)

@no_alloc
limit : Int
let limit = 10
```

Поставьте его перед функцией, а несколько условий соедините через `||`:

```flick
module App.Example exposing (square)

@no_alloc when wasm || vm
square : Int -> Int
let square x = x * x
```
