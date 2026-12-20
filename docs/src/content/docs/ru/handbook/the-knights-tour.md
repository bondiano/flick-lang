---
title: "Задача о ходе коня"
description: "Три решения задачи о ходе коня во Flick: монада List с правилом Варнсдорфа, алгебраический эффект abort над локальным изменяемым состоянием и ленивый поиск с возвратом в Seq."
source_hash: "d7fd6b6acaa92dda"
---

В [задаче о ходе коня](https://ru.wikipedia.org/wiki/%D0%97%D0%B0%D0%B4%D0%B0%D1%87%D0%B0_%D0%BE_%D1%85%D0%BE%D0%B4%D0%B5_%D0%BA%D0%BE%D0%BD%D1%8F)
нужно найти на доске `N × N` маршрут из допустимых ходов шахматного коня,
который проходит через каждую клетку ровно один раз.

Эта глава переносит во Flick подборку решений с HaskellWiki
[The Knight's Tour](https://wiki.haskell.org/The_Knights_Tour) и сравнивает три
подхода к одной и той же задаче поиска с возвратом:

1. Чистый поиск в монаде `List` с эвристикой Варнсдорфа и персистентной картой
   `OrderedMap`.
2. Императивный поиск с локальной изменяемой доской и алгебраическим эффектом
   `abort`: прямой аналог связки `ContT r (ST s)` и `callCC` без трансформеров.
3. Ленивый поиск с возвратом в монаде `Seq`: встроенный во Flick аналог
   `LogicT` и `FBackTrack` Олега Киселёва.

Все три решения используют **правило Варнсдорфа**: кандидатов на следующий ход
из текущей клетки сортируют по числу доступных из них дальнейших ходов, чтобы
сначала проверять самые «тесные» клетки. На стандартной доске `8 × 8` и даже на
гораздо больших досках эта эвристика обычно находит маршрут почти без откатов.

## Первое решение: монада `List` и `OrderedMap`

Это адаптация классического решения из `#haskell`. Посещённые клетки хранятся в
персистентной карте `OrderedMap (Int, Int) Int`, которая сопоставляет `(x, y)`
номер хода `1 .. size * size`; восемь смещений коня строятся в монаде `List`, а
блок `do` с проверкой `if` (`Alternative`) отсекает неверные ходы:

```flick
import OrderedMap

type alias Square = (Int, Int)
type alias Board = OrderedMap.OrderedMap Square Int

in_bounds : Int -> Int -> Bool
let in_bounds size coord = coord >= 0 && coord < size

is_valid : Int -> Board -> Square -> Bool
let is_valid size board (x, y) =
  in_bounds size x && in_bounds size y && Option.is_none (OrderedMap.get (x, y) board)

knight_offsets : List (Int, Int)
let knight_offsets = do {
  sx <- [1, -1]
  sy <- [1, -1]
  (dx, dy) <- [(1, 2), (2, 1)]
  pure (sx * dx, sy * dy)
}

candidate_moves : Square -> List Square
let candidate_moves (x, y) = List.map (fun (dx, dy) -> (x + dx, y + dy)) knight_offsets

onward_degree : Int -> Board -> Square -> Int
let onward_degree size board sq =
  candidate_moves sq
  |> List.filter (is_valid size board)
  |> List.length

// Schwartzian transform: compute each onward degree once before sorting
sort_by_degree : Int -> Board -> List Square -> List Square
let sort_by_degree size board squares =
  squares
  |> List.map (fun sq -> (onward_degree size board sq, sq))
  |> List.sort_with (fun (deg, _) -> deg)
  |> List.map (fun (_, sq) -> sq)

solve_list : Int -> Board -> Int -> Square -> List Board
let rec solve_list size board step sq = do {
  if is_valid size board sq
  let next_board = OrderedMap.insert sq step board
  if step == size * size then
    pure next_board
  else
    do {
      next_sq <- sort_by_degree size next_board (candidate_moves sq)
      solve_list size next_board (step + 1) next_sq
    }
}
```

Функция форматирования рисует ASCII-сетку доски с выровненными номерами ходов:

```flick
# import OrderedMap
# type alias Square = (Int, Int)
# type alias Board = OrderedMap.OrderedMap Square Int
pad_left : Int -> String -> String
let pad_left width text =
  let deficit = width - String.length text
  if deficit <= 0 then text else String.join "" (List.repeat deficit " ") ++ text

wrap_intersperse : String -> List String -> List String
let wrap_intersperse sep items = [sep] ++ List.intersperse sep items ++ [sep]

format_board : Int -> Board -> String
let format_board size board =
  let width = String.length (show (size * size))
  let dash_cell = String.join "" (List.repeat width "-")
  let separator = String.join dash_cell (List.repeat (size + 1) "+")
  let coords = List.range 0 size
  let format_cell sq =
    match OrderedMap.get sq board with
    | Some n -> pad_left width (show n)
    | None -> pad_left width "."
  let format_row y =
    coords
    |> List.map (fun x -> format_cell (x, y))
    |> wrap_intersperse "|"
    |> String.join ""
  coords
  |> List.map format_row
  |> wrap_intersperse separator
  |> String.join "\n"
```

Поскольку `List` во Flick строгий (плотный массив, а не ленивый связный список),
`solve_list` перед возвратом вычисляет **все** достижимые решения. На маленькой
доске вроде `5 × 5` это не проблема, но на `8 × 8` маршрутов миллионы, и обычно
нужно остановиться сразу после **первого** найденного обхода. Два следующих
решения показывают, как сделать это во Flick.

## Второе решение: ранний выход через алгебраический эффект `abort`

На HaskellWiki быстрый императивный вариант соединяет `ST` (изменяемый массив
доски) с `ContT` и `callCC`, чтобы откатывать пометки в тупике и мгновенно
выходить, как только `step > size * size`.

Во Flick для раннего выхода не нужны ни `ContT`, ни `callCC`: алгебраический
эффект `effect` с операцией `abort` сразу раскручивает стек до ближайшего
обработчика `try ... with`, а локальная ячейка `Ref` хранит доску на время
поиска:

```flick
import Ref

type alias Square = (Int, Int)

effect Found =
  abort found : forall b. List Int ->{} b

index_of : Int -> Square -> Int
let index_of size (x, y) = y * size + x

is_open : Int -> List Int -> Square -> Bool
let is_open size cells (x, y) =
  if x < 0 || x >= size || y < 0 || y >= size then
    false
  else
    match List.get (index_of size (x, y)) cells with
    | Some 0 -> true
    | _ -> false

neighbors_of : Int -> List Int -> Square -> List Square
let neighbors_of size cells (x, y) =
  let offsets = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
  offsets
  |> List.map (fun (dx, dy) -> (x + dx, y + dy))
  |> List.filter (is_open size cells)

warnsdorff_moves : Int -> List Int -> Square -> List Square
let warnsdorff_moves size cells sq =
  neighbors_of size cells sq
  |> List.map (fun next -> (List.length (neighbors_of size cells next), next))
  |> List.sort_with (fun (deg, _) -> deg)
  |> List.map (fun (_, next) -> next)

mark : Int -> Ref (List Int) -> Square -> Int ->{State} Unit
let mark size board sq value =
  Ref.update board (List.set (index_of size sq) value)

search_abort : Int -> Ref (List Int) -> Int -> Square ->{State, Found} Unit
let rec search_abort size board step sq =
  if step > size * size then
    Found.found (Ref.get board)
  else
    let snapshot = Ref.get board
    let next_moves = warnsdorff_moves size snapshot sq
    for next <- next_moves do
      mark size board next step
      search_abort size board (step + 1) next
      // Backtrack: clear the square before trying the next candidate
      mark size board next 0

find_tour_abort : Int ->{State} Option (List Int)
let find_tour_abort size =
  let board = Ref.make (List.repeat (size * size) 0)
  mark size board (0, 0) 1
  try
    search_abort size board 2 (0, 0)
    None
  with
  | Found.found completed -> Some completed
```

В `search_abort` всё устроено прямолинейно:

- операция `Found.found (Ref.get board)` объявлена как `abort`, поэтому её вызов
  отбрасывает оставшиеся кадры поиска и сразу передаёт управление в ветвь
  `try ... with` внутри `find_tour_abort`;
- обработчик `try` удаляет `Found` из строки эффектов, оставляя в сигнатуре
  `find_tour_abort` только `{State}`;
- если ветвь заходит в тупик, цикл `for ... do` сбрасывает клетку обратно в `0`
  и переходит к следующему кандидату.

## Третье решение: ленивый поиск с возвратом в монаде `Seq`

На HaskellWiki решения на `LogicT` и `FBackTrack` Олега Киселёва используют
**ленивую монаду поиска с возвратом**, поэтому код остаётся коротким, чисто
функциональным и останавливается на первом маршруте.

Встроенный во Flick тип `Seq` уже реализует ленивую перезапускаемую `Monad` и
`Alternative` (`nothing` задаёт пустую последовательность, `or_else` лениво
дописывает ветви, а `flat_map` вытягивает элементы из каждой ветви только по
требованию). Достаточно заменить `List` на `Seq`, и перебор становится ленивым
поиском с возвратом, а `Seq.first` запрашивает только первую заполненную доску:

```flick
import OrderedMap

type alias Square = (Int, Int)
type alias Board = OrderedMap.OrderedMap Square Int

in_range : Int -> Square -> Bool
let in_range size (x, y) = x >= 0 && x < size && y >= 0 && y < size

open_neighbors : Int -> Board -> Square -> List Square
let open_neighbors size board (x, y) =
  let offsets = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
  [
    for {
      (dx, dy) <- offsets
      let next = (x + dx, y + dy)
      if in_range size next && Option.is_none (OrderedMap.get next board)
    } yield next
  ]

successors : Int -> Board -> Square -> List Square
let successors size board sq =
  open_neighbors size board sq
  |> List.map (fun next -> (List.length (open_neighbors size board next), next))
  |> List.sort_with (fun (deg, _) -> deg)
  |> List.map (fun (_, next) -> next)

tour_seq : Int -> Int -> Square -> Board -> Seq Board
let rec tour_seq size step sq board =
  if step > size * size then
    pure board
  else
    do {
      next <- Seq.of_list (successors size board sq)
      tour_seq size (step + 1) next (OrderedMap.insert next step board)
    }

first_tour : Int -> Option Board
let first_tour size =
  let initial = OrderedMap.insert (0, 0) 1 OrderedMap.empty
  Seq.first (tour_seq size 2 (0, 0) initial)
```

Весь решатель `tour_seq` занимает **семь строк** и остаётся полностью чистым
(`Int -> Option Board`, без `{State}` и изменяемой доски):

- `next <- Seq.of_list (successors size board sq)` лениво перебирает кандидатов в
  порядке Варнсдорфа;
- когда рекурсивный вызов даёт `Seq.empty`, `Seq.flat_map` сам откатывается к
  следующему кандидату, не создавая списков для тупиковых веток;
- `Seq.first` запрашивает одно решение и тут же останавливает поиск.

### Вложенные целочисленные карты (представление Олега Киселёва)

В своём решении на `FBackTrack` Олег Киселёв заменил единую двумерную карту с
ключами `(Int, Int)` на вложенную одномерную карту `Int -> Map Int Int`, чтобы
при поиске сравнивать целые числа, а не пары. Точно такое же представление во
Flick строится на `OrderedMap.OrderedMap Int (OrderedMap.OrderedMap Int Int)`:

```flick
import OrderedMap

type alias NestedBoard = OrderedMap.OrderedMap Int (OrderedMap.OrderedMap Int Int)

init_nested : Int -> NestedBoard
let init_nested size =
  let row0 = OrderedMap.insert 0 1 OrderedMap.empty
  List.fold_left
    (fun acc y -> OrderedMap.insert y OrderedMap.empty acc)
    (OrderedMap.insert 0 row0 OrderedMap.empty)
    (List.range 1 size)

is_unvisited : (Int, Int) -> NestedBoard -> Bool
let is_unvisited (x, y) board =
  match OrderedMap.get y board with
  | None -> true
  | Some row -> Option.is_none (OrderedMap.get x row)

insert_nested : (Int, Int) -> Int -> NestedBoard -> NestedBoard
let insert_nested (x, y) step board =
  let row = Option.with_default OrderedMap.empty (OrderedMap.get y board)
  OrderedMap.insert y (OrderedMap.insert x step row) board
```

## Как выбрать между тремя подходами

| Подход | Чистота | Остановка на первом решении | Когда подходит лучше |
| - | - | - | - |
| Монада `List` (`solve_list`) | Чистый | Нет (строгий список собирает все обходы) | Маленькие доски, когда нужны все решения |
| `Ref` + `effect Found` (`abort`) | `{State}` | Да (мгновенная раскрутка) | Быстрый поиск с изменением на месте и ранним выходом |
| Монада `Seq` (`tour_seq`) | Чистый | Да (`Seq.first` запрашивает один обход) | Короткий чистый поиск по требованию |

Для более сложного поиска с ограничениями переменной глубины и настраиваемыми
стратегиями отката посмотрите пример
[`monad-choice`](https://github.com/bondiano/flick-lang/tree/main/examples/monad-choice)
в репозитории.

## Что читать дальше

- [Эффекты и ошибки](../../reference/effects/#эффекты-и-handlers): `effect`,
  `abort`, `control` и обработчики `try ... with`.
- [Всё о монадах](../all-about-monads/): `List`, `Seq`, `Cont` и трансформеры
  монад.
- [Идиомы, которые взрывают мозг](../blow-your-mind/): `Seq`, нотация `do` и
  преобразование Шварца.
- [The Knight's Tour](https://wiki.haskell.org/The_Knights_Tour): оригинальная
  подборка на HaskellWiki.
