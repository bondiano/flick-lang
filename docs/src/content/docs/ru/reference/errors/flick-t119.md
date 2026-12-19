---
title: "FLICK-T119"
source_hash: "edff6865870ed4d2"
---

Пока запись `Owned` одолжена обратному вызову, его представление — единственный
путь к записи. Переменная-владелец заморожена до возврата обратного вызова.
Использовать её, перемещать или начинать новый заём внутри обратного вызова
нельзя: каждое из этих действий дало бы второй путь к хранилищу, которое
представление может менять. Разделяемые займы (`borrow_read`) одного владельца
могут вкладываться друг в друга; исключительный заём (`borrow_owned`)
конфликтует с любым другим займом того же владельца. Диагностика указывает на
конфликтующее использование и на вызов, где начинается заём.

```flick fail T119
module App.Frozen exposing (..)

type alias Counter = { id : Int; mut count : Int }

take : Owned Counter -> Int
let take c =
  ignore c
  0

bump_and_take : Owned Counter ->{} Int
let bump_and_take c =
  borrow_owned c (fun loc ->
    loc.count = loc.count + 1
    take c
  )
```

Используйте представление внутри обратного вызова, а владельца — после
его возврата:

```flick
module App.AfterLoan exposing (..)

type alias Counter = { id : Int; mut count : Int }

take : Owned Counter -> Int
let take c =
  ignore c
  0

bump_then_take : Owned Counter ->{} Int
let bump_then_take c =
  let n =
    borrow_owned c (fun loc ->
      loc.count = loc.count + 1
      loc.count
    )
  n + take c
```
