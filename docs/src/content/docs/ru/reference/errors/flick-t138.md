---
title: "FLICK-T138"
source_hash: "a4c5737d46411d02"
---

`Static.area` и `Static.table` резервируют память до запуска программы:
каждый экземпляр программы заполняет все резервы до начала `main`. Поэтому
резерв может быть только всем телом `let` верхнего уровня без параметров,
и компилятор должен знать всё, что он резервирует. Расположение должно быть
свидетелем из `Arena`, а область не может лежать во флеш-памяти только для
чтения. Раскладка должна быть записью, написанной на месте, со свидетелем
элемента из `Arena` и выравниванием, которое является степенью двойки не
меньше элемента. Тип значения должен фиксировать число элементов. Заполнение
области должно быть константным числом, а таблица должна перечислять ровно
столько константных чисел. Диагностика указывает на часть, которая не
известна.

```flick fail T138
module App.ReservedPerCall exposing (..)

import Arena
import Buffer
import Static exposing (Area)

four : Buffer.Size 4
let four = Buffer.double (Buffer.double Buffer.one)

scratch : Unit -> Area Buffer.Managed 4 UInt8
let scratch () = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = four } 0
```

Зарезервируйте память один раз на верхнем уровне и захватывайте её там, где
она нужна:

```flick
module App.ReservedOnce exposing (..)

import Arena
import Buffer
import Static exposing (Area)

four : Buffer.Size 4
let four = Buffer.double (Buffer.double Buffer.one)

scratch : Area Buffer.Managed 4 UInt8
let scratch = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = four } 0
```
