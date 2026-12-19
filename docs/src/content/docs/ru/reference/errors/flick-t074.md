---
title: "FLICK-T074"
source_hash: "94aa1e0751b5e3e3"
---

# Запись в фигурных скобках ветки `if`

Фигурные скобки сразу после `then` или `else` содержат инструкции, когда они
присваивают переменные `let mut` в области видимости, как скобки после `do` и
`loop`: `if low > high then { low = b; high = a }`. Однозначные записи —
обновления со спредом (`{ ...item; done = true }`) и литералы записей, метки
которых не совпадают с `let mut` в области видимости
(`if ok then { a = 1; b = 2 } else { a = 0; b = 0 }`) — работают напрямую без
круглых скобок. Когда имя поля совпадает с переменной `let mut` в контексте
записи, заключите запись в круглые скобки (`then ({ a = 1; b = 2 })`).

```flick
module App.Order exposing (ordered, finish, pick)

ordered : Int -> Int -> (Int, Int)
let ordered a b =
  let mut low = a
  let mut high = b
  if low > high then {
    low = b
    high = a
  }
  (low, high)

type alias Item = { title : String; done : Bool }

finish : Item -> Item
let finish item = if item.done then item else { ...item; done = true }

pick : Bool -> { id : Int; name : String }
let pick yes =
  let mut id = 0
  ignore id
  if yes then ({ id = 1; name = "Ada" }) else ({ id = 2; name = "Bo" })
```

`flick check --fix --only T074` заключает в круглые скобки каждую
неоднозначную запись.
