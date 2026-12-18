---
title: "FLICK-T112"
source_hash: "18b03dc89f44bb59"
---

У функции верхнего уровня одна подсказка `@inline`. Подсказка перед сигнатурой
и подсказка перед `let` относятся к одной функции, поэтому о них сообщается как
о повторе, если они одинаковы, и как о конфликте, если они различны, как
`@inline always` и `@inline never`.

```flick fail T112
module App.Example exposing (double)

@inline always
double : Int -> Int
@inline never
let double x = x * 2
```

Оставьте одну подсказку — перед сигнатурой или перед `let`:

```flick
module App.Example exposing (double)

@inline always
double : Int -> Int
let double x = x * 2
```
