---
title: "Буферы с заданной ёмкостью"
source_hash: e2bec8837b43fbaa
---

В типе `Buffer m n a` параметр `m` указывает, где хранятся данные, а `n : Nat`
задаёт ёмкость в элементах. Статическая ёмкость не гарантирует размещения
на стеке. `Buffer.from_list` принимает список длиной до `n` и инициализирует
начало буфера. `Buffer.exact` требует ровно `n` элементов. Обе функции
возвращают буфер с управляемой памятью.

```flick
import Buffer exposing (Buffer, Fin, Managed, Size)
import Buffer.Local as LocalBuffer

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

read_at : Buffer m n a -> Fin n -> Option a
let read_at = (Buffer.read _2 _1)

sample : Size n -> Option Int
let sample bound =
  match (Buffer.from_list bound [10, 20, 30], Buffer.fin bound 1) with
  | (Some b, Some i) ->
    match Buffer.slice 1 2 b with
    | Some view -> read_at view i
    | None -> None
  | _ -> None

fixed : Option Int
let fixed = sample four

dynamic : Int -> Option (Option Int)
let dynamic = (Buffer.with_size _ sample)

built : Option (Buffer Managed 4 Int)
let built = LocalBuffer.build four 0 0 (fun b -> ignore (LocalBuffer.fill b 0 2 7))
```

Здесь `fixed` даёт `Some 30`. Срез разделяет память с исходным буфером
и сохраняет его ёмкость 4 и число инициализированных элементов 3.
Смещение равно 1, видимая длина равна 2. Индексы отсчитываются от начала
среза. Даже для вложенных срезов функция проверяет запрошенную длину
по остатку до сложения смещений.

`Buffer.fin` проверяет `0 <= i < n`, поэтому получить `Fin 0` невозможно.
Даже при импорте из другого модуля `Buffer.read` в профилях debug и release
пропускает проверку знака из `Buffer.get`. Проверка видимой длины остаётся.
Индекс 3 укладывается в ёмкость, но ни в исходном буфере, ни в срезе по нему
нет доступного элемента. Список также сохраняет свои проверки границ.

`Buffer.with_size` отклоняет отрицательное значение и передаёт функции
новый размер. Например, `dynamic 4` даёт `Some (Some 30)`, а `dynamic 2`
даёт `Some None`. Если результат `next` или `double` выходит за пределы
`Int`, то `Buffer.size` и функции создания буфера возвращают `None`.

Внутри `mut` вызов `LocalBuffer.make four 0 0` резервирует четыре места.
Читать пока нечего. Для замены или добавления без пропусков используйте
`write` с индексом `Fin` или `set` с целым числом. Функции `fill` и `copy`
проверяют весь диапазон назначения до записи. `copy` переносит только видимую
часть источника. `freeze` возвращает независимую поверхностную копию
инициализированного начала в виде списка. `build` ограничивает запись
регионом и возвращает новый буфер с управляемой памятью. В примере
`built` содержит две семёрки при ёмкости четыре.
