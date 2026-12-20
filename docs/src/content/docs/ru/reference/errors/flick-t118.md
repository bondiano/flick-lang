---
title: "FLICK-T118"
source_hash: "0bfb005744916657"
---

Заём через функцию обратного вызова отдаёт запись `Owned` синхронному
обратному вызову как представление типа `Local s r`. Регион `s` существует,
только пока выполняется обратный вызов, а после его возврата владелец снова
доступен. Поэтому ничто, что достигает представления, не может пережить
обратный вызов: ни само представление, ни запись, кортеж или конструктор с
ним, ни замыкание или задача, которые его читают или пишут. Любое из них
оставило бы рядом с владельцем второй путь к его хранилищу. Диагностика
указывает на значение, которое уходит, и на вызов, где начинается заём.

```flick fail T118
module App.LeakedReader exposing (..)

type alias Counter = { id : Int; mut count : Int }

peek_later : Owned Counter ->{State} Int
let peek_later c =
  let read = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  read ()
```

Выполните работу внутри обратного вызова и верните обычное значение:

```flick
module App.ReadNow exposing (..)

type alias Counter = { id : Int; mut count : Int }

bump : Owned Counter ->{State} Int
let bump c =
  let n =
    borrow_owned c (fun loc ->
      loc.count = loc.count + 1
      loc.count
    )
  ignore c
  n
```
