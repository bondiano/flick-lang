---
title: "FLICK-T120"
source_hash: "3ca2d801b7b0f4f4"
---

Значение, которое переходит к другому владельцу выполнения, не должно
оставлять за собой состояние, до которого его прежний владелец ещё может
дотянуться. `Send a` выполняется, когда каждая часть значения типа `a` может
перейти: неизменяемые данные, поля `atomic`, чьё содержимое — `Share`, и
исключительные владельцы (`Owned`), чьи поля — `Send`. Обычная изменяемая
запись, ячейка `Ref` и дескриптор `Local` остаются у своего владельца, поэтому
значение, которое достигает одного из них, не `Send`. Функция или вычисление
тоже не `Send`: их тип не показывает, что они захватили. У типа без тела есть
только те возможности, которые публикует его модуль. `Send` выводит
компилятор; программа не может объявить его экземпляр (`FLICK-C012`). Ошибка
называет путь от значения к части, которая не может перейти.

```flick fail T120
module App.SendCell exposing (..)

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

type alias Job = { id : Int; cell : Ref Int }

hand : Job -> Unit
let hand job = need_send job
```

Перенесите состояние в исключительного владельца, который забирает свои поля
с собой:

```flick
module App.SendOwner exposing (..)

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

type alias Counter = { id : Int; mut count : Int }

hand : Owned Counter -> Unit
let hand counter = need_send counter
```
