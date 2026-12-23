---
title: "FLICK-T069"
source_hash: "094f53ca7e915e1c"
---

`name = value` присваивает переменной `let mut` той функции, в которой стоит. Имя, связанное обычным `let`, параметр, переменная шаблона, определение модуля или импорт присвоить нельзя. Объявите переменную через `let mut` (исправление добавляет `mut` там, где такое объявление допустимо) или свяжите новое имя через `let`.

Непосредственно в блоке `do` и в секции условий `for` объявлять `let mut` нельзя.
Для этих объявлений автоматическая вставка не предлагается; используйте обычное тело функции или цикла.
Исправление также не предлагается, если мутация пересечёт границу функции,
задачи, ветки обработчика или comprehension.

```flick
module App.Count exposing (next)

next : Int -> Int
let next n =
  let mut count = n
  count = count + 1
  count
```

Полю записи присваивают через `record.field = value`, только если его тип
объявляет его `mut`; ошибка ведёт к объявлению. Полю `atomic` не присваивают:
`field = field + 1` прочитало бы его и записало обратно двумя обращениями,
между которыми может попасть запись другого файбера. Используйте операцию из
`Atomic`: это одно обращение. Автоматического исправления нет, потому что оно
изменило бы поведение программы.

```flick fail T069
module App.Rename exposing (..)

type alias Counter = { id : Int; mut count : Int }

renumber : Counter ->{State} Unit
let renumber c = c.id = 5
```

```flick
module App.Hits exposing (..)

import Atomic
import Record

type alias Hits = { atomic hits : Int }

hit : Hits ->{State} Int
let hit h = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 h
```
