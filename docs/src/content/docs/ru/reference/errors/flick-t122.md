---
title: "FLICK-T122"
source_hash: "a90f09d80ca24d36"
---

`DeepImmutable a` выполняется, когда ни одно значение типа `a` не достигает
изменяемого хранилища: ни поля `mut` или `atomic`, ни ячейки `Ref`, ни
дескриптора `Local`, ни записи `Owned` — ни напрямую, ни внутри списка,
кортежа, записи или конструктора. Функция или вычисление не `DeepImmutable`:
их тип не показывает, что они захватили. У типа без тела есть только те
возможности, которые публикует его модуль, а у непрозрачного типа — те, что
даёт его представление. `DeepImmutable` выводит компилятор; программа не
может объявить его экземпляр (`FLICK-C012`). Ошибка называет путь от
значения к изменяемой части.

```flick fail T122
module App.FrozenTree exposing (..)

need_frozen : DeepImmutable a => a -> Unit
let need_frozen _ = ()

type Tree = Leaf | Node Tree (Ref Int) Tree

freeze : Tree -> Unit
let freeze tree = need_frozen tree
```

Сохраняйте снимок неизменяемым и прочитайте ячейку до того, как строить
его:

```flick
module App.FrozenSnapshot exposing (..)

need_frozen : DeepImmutable a => a -> Unit
let need_frozen _ = ()

type Tree = Leaf | Node Tree Int Tree

freeze : Tree -> Unit
let freeze tree = need_frozen tree
```
