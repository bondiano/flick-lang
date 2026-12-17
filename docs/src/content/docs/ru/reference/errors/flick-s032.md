---
title: "FLICK-S032"
source_hash: "4875169bcb2adff7"
---

`@inline` — подсказка для функции верхнего уровня, объявленной следом; она
стоит перед сигнатурой функции или перед её `let`. Атрибут принимает `always`,
`never` или ничего. Сообщается о любом другом аргументе, о нескольких
аргументах и о подсказке, за которой не следует объявление верхнего уровня:
внутри класса, экземпляра или сервиса, перед заголовком модуля или перед
импортом.

```flick fail S032
module App.Example exposing (double)

@inline sometimes
double : Int -> Int
let double x = x * 2
```

Напишите `@inline`, `@inline always` или `@inline never`:

```flick
module App.Example exposing (double)

@inline always
double : Int -> Int
let double x = x * 2
```
