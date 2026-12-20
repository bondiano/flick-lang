---
title: "FLICK-T121"
source_hash: "548e8792a0b4a645"
---

Несколько владельцев выполнения могут держать одно значение сразу только
тогда, когда никто из них не может изменить то, что читает другой, кроме как
атомарной операцией. `Share a` выполняется, когда значение типа `a` можно
дублировать, а его единственное изменяемое состояние — поля `atomic`, чьё
содержимое — `Share`. Запись с обычным полем `mut` не `Share`, даже если
другое её поле атомарно. Запись `Owned` исключительна и вместо этого
перемещается, а ячейка `Ref` или дескриптор `Local` никогда не разделяются.
Функция или вычисление не `Share`: их тип не показывает, что они захватили.
`Share` выводит компилятор; программа не может объявить его экземпляр
(`FLICK-C012`). Ошибка называет путь от значения к части, которую нельзя
разделить.

```flick fail T121
module App.ShareMixed exposing (..)

need_share : Share a => a -> Unit
let need_share _ = ()

type alias Stats = { atomic hits : Int; mut last : String }

publish : Stats -> Unit
let publish stats = need_share stats
```

Держите состояние, которое обновляют несколько владельцев, в атомарных
полях:

```flick
module App.ShareAtomic exposing (..)

need_share : Share a => a -> Unit
let need_share _ = ()

type alias Stats = { atomic hits : Int; name : String }

publish : Stats -> Unit
let publish stats = need_share stats
```
