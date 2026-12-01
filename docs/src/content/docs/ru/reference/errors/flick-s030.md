---
title: "FLICK-S030"
source_hash: "92eed8e9417327d9"
---

`use p … <- e` передаёт `e` инструкции, которые идут после него в его блоке,
как тело функции от образцов: запись означает `e (fun p … -> rest)`. У `use`,
за которым в блоке ничего нет, нет тела, которое можно передать. Напишите
инструкции, использующие связанные имена, ниже него, в его столбце, или
примените `e` к функции сами.

```flick fail S030
module App.Example exposing (greet)

with_name : (String -> String) -> String
let with_name f = f "Ada"

greet : Unit -> String
let greet () =
  use name <- with_name
```

Напишите остаток блока после `use`:

```flick
module App.Example exposing (greet)

with_name : (String -> String) -> String
let with_name f = f "Ada"

greet : Unit -> String
let greet () =
  use name <- with_name
  "Hello, " ++ name
```
