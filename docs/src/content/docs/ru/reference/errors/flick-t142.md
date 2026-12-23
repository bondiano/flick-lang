---
title: "FLICK-T142"
source_hash: "5fc5d3be1e3e00ec"
---

`List.get_proven i xs` возвращает сам элемент, а не `Option`, поэтому код
вокруг вызова должен доказать, что индекс попадает в список: `i >= 0` и
`i < List.length xs`. Факты дают условия, под которыми выполняется вызов:
ветка `if` или левая часть `&&` и `||`. `Bytes.get_proven`,
`Chunk.get_proven` и `Buffer.get_proven` следуют тому же правилу с
`Bytes.length`, `Chunk.size` и `Buffer.length`. Ошибка называет неравенство,
которого не хватает.

```flick fail T142
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int
let pick i xs = if i < List.length xs then List.get_proven i xs else 0
```

Проверьте обе границы или используйте `List.get`: для индекса вне списка он
возвращает `None`:

```flick
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int
let pick i xs =
  let n = List.length xs
  if i >= 0 && i < n then List.get_proven i xs else 0
```

`HashMap.get_proven key m` требует `HashMap.has key m` для того же ключа и той
же карты. `HashMap.remove key m` это другая карта, ей нужна своя проверка.
Карта должна иметь свидетельство `EqHash.Canonical`, его даёт
`HashMap.empty`; для карты, созданной через `EqHash.with`, используйте
`HashMap.get`.

Факт относится к одному значению. Длина другого списка, индекс, заново
связанный с другим значением, переменная `let mut` и ёмкость буфера здесь
ничего не доказывают. Арифметика не учитывается, потому что `Int`
переполняется: свяжите результат через `let j = i + 1` и сравните `j`. Тело
функции или задачи начинается без фактов вокруг него, поскольку выполняется
позже.

Операция не является значением-функцией: её нельзя передать, поставить после
`|>` или применить только к первому аргументу. Проверка во время выполнения
остаётся: доказательство меняет тип результата, а не скорость.
