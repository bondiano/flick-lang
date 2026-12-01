---
title: "FLICK-S021"
source_hash: "ddb305087af343bc"
---

`_1`, `_2`, … — нумерованные плейсхолдеры, а не имена. Ими нельзя назвать
связывание, параметр, поле записи, переменную типа или объявление. Имена
вроде `_1_value` и `value_1` по-прежнему допустимы.

Проект, написанный до появления плейсхолдеров, может переименовать свои
связывания `_1` и их использования командой
`flick migrate numbered-placeholders`.

```flick fail S021
module App.Example exposing (sum)

sum : Int -> Int -> Int
let sum _1 _2 = _1 + _2
```

Используйте обычные имена:

```flick
module App.Example exposing (sum)

sum : Int -> Int -> Int
let sum a b = a + b
```
