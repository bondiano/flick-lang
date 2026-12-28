---
title: Flick за несколько минут
description: От первой функции до эффектов, библиотек и инструментов Flick на коротких примерах.
source_hash: "5abf8f2b2a444380"
---

Начнём со списка станций и напишем приложение командной строки.
Каждый блок работает как отдельный пример. Выражения можно проверить в
[REPL](../../repl/), а модули — в [песочнице](../../play/). Для примеров с
дополнительными пакетами [создайте проект](../getting-started/#проект).

[1–7. Основы](#1-как-читать-файл-flick) · [8–13. Типы и модули](#8-типы-данных-и-их-представление) · [14–20. Эффекты и ресурсы](#14-зависимые-и-независимые-шаги) · [21–27. Внешний код и инструменты](#21-внешние-функции)

## 1. Как читать файл Flick

```flick
module App.Trip exposing (route)
import String as S exposing (trim)

/// route [" Oslo ", "Bergen"] == "Oslo → Bergen"
route : List String -> String
let route stops =
  let names = List.map trim stops   // ["Oslo", "Bergen"]
  S.join " → " names
```

Модуль `App.Trip` из файла `src/App/Trip.fl` экспортирует функцию `route`. К модулю `String` здесь обращаются по короткому имени `S`, а благодаря `exposing (trim)` функцию `trim` можно вызывать без префикса.

Имена значений и функций начинаются со строчной буквы или подчёркивания (как `route` и `_count`), а модулей, типов и конструкторов — с заглавной. Объявления верхнего уровня пишут с первой позиции в строке, а для отступов внутри блоков используют пробелы. Сигнатуру функции ставят над её определением. Функция возвращает значение последнего выражения в теле.

После `//` до конца строки идёт комментарий. Из комментариев `///` команда `flick doc` собирает документацию. Блочные комментарии можно вкладывать друг в друга, как в `/* … /* … */ … */`.

[Импорты](../../reference/modules/#импорты) · [Имена](../../reference/syntax/#имена) · [Отступы](../../reference/syntax/#правила-отступов) · [Сигнатуры](../../reference/types/#сигнатуры) · [Комментарии](../../reference/syntax/#пробельные-символы-и-комментарии) · [Экспорт](../../reference/modules/#экспорт)

## 2. Литералы и операторы

Если тип числа не задан контекстом, у `3` будет тип `Int`, а у `3.0` — `Float`. Суффикс задаёт тип явно. При переполнении целого числа фиксированной ширины старшие биты отбрасываются.

```flick
let seats = 1_000 + 0x10 + 0o10 + 0b10   // 1026
let wide = 10n ** 20n                    // BigInt
let metres = (3 : Float) * 1.5           // 4.5
let bytes = 255u8 + 1u8                  // 0u8
let scale = (1e-3, 0.5f32, -2i64)
let fare = 2 + 3 * 2 ** 2                // 14
let share = (fare / 3, fare % 3)         // (4, 2)
let sold = false
let valid = not sold && (fare <= 20 || seats >= 2_000)   // true
let same = (fare == 14, fare != 0)       // (true, true)
let inverted = List.map not [true, false]  // [false, true]
```

Целые числа со знаком и без знака могут занимать 8, 16, 32 или 64 бита. Им соответствуют суффиксы от `i8` до `i64` и от `u8` до `u64`. Преобразования между числовыми типами указывают явно. При подстановке значения в строку `"…"` Flick использует `Display`. В необработанной строке обратная косая черта сохраняется. В строке с тройными кавычками общий отступ убирается.

```flick
let stop = "Oslo"
let ticket = "\{stop} " ++ "\{2 + 1}\n"   // "Oslo 3\n"
let arrow = "\u{2192}"                    // "→"
let path = r"C:\trips"
let quoted = r#"say "hi""#
let board = """
  Oslo
  Bergen
  """
```

[Числа и преобразования](../../reference/numbers/#числовые-типы) · [Строки](../../reference/syntax/#строковые-литералы) · [Приоритеты](../../reference/syntax/#таблица-операторов)

## 3. Связывания и ветвления

В обычном `let` образец должен подходить для любого значения этого типа. Если совпадение не гарантировано, добавляют `else`. Когда `seat` равен `None`, выражение после `else` завершает только вложенный блок: переменная `label` получает значение `"?"`, а `seat_label` возвращает `"A?"`.

```flick
seat_label : Option Int -> String
let seat_label seat =
  let label : String =
    let Some n = seat else "?"
    let pad x = if x < 10 then "0" ++ show x else show x
    pad n
  "A" ++ label

let labels = (seat_label None, seat_label (Some 4))   // ("A?", "A04")
```

Промежуточные выражения в блоке и `if` без `else` должны возвращать `()` типа `Unit`. Чтобы отбросить другое значение, используйте `ignore`.

По типу результата `Option String` видно, что у маршрута может не быть первой остановки. Если список пуст, `else` возвращает `None` из самой функции. В стандартной библиотеке так работает `List.head`.

```flick
first : List String -> Option String
let first stops =
  let [name, ..._] = stops else None
  Some name

let starts = (first [], first ["Oslo", "Bergen"])   // (None, Some "Oslo")
```

[Блоки](../../reference/bindings/#блоки) · [Ветка `else`](../../reference/bindings/#сопоставление-с-let--else) · [Образцы](../../reference/types/#образцы)

## 4. Функции и обратные вызовы

Аргументы пишут после имени функции через пробел. Если передать только часть аргументов, получится функция от оставшихся. В файле `.fl` вместо одного аргумента можно написать `_`. В [REPL](../../reference/repl/#фразы-объявления-и-let) тот же `_` показывает ожидаемый тип аргумента.

```flick
tag : String -> String -> String -> String
let tag left text right = left ++ text ++ right

open_tag : String -> String -> String
let open_tag = tag "["
let code = open_tag "4A" "]"            // "[4A]"

let seat = "4A" |> tag "[" _ "]"     // "[4A]"
let gate = tag "(" _ ")" <| "12"     // "(12)"
```

В скобках операторы и выражения с пропусками становятся функциями. Нумеруйте параметры подряд, начиная с `_1`. Если параметр нужен несколько раз, повторите его номер. `(- x)` меняет знак числа `x`. Чтобы вычесть `x` из другого числа, пишите `(_ - x)`. При композиции через `>>` первой вызывается левая функция, через `<<` — правая.

```flick
let prices =
  let double = (* 2)
  let next = (+ 1)
  let after = double >> next
  let before = double << next
  (after 3, before 3)                  // (7, 8)

let totals = List.map (fun (x, y) -> x + y) [(1, 2)]  // [3]
let sections = ((-) 8 3, (8 -) 3, (/ 2) 8)   // (5, 5, 4)
let signs = ((- 3), (_ - 3) 8)            // (-3, 5)
let gaps = ((_2 - _1) 3 8, (_1 * _1) 4)      // (5, 16)
let point = (_, 0) 7                        // (7, 0)
```

После `use` остаток блока становится телом функции обратного вызова. Для двух параметров пишут `use a b <- f`, а для аргумента `()` — `use <- f`.

Рекурсивную функцию объявляют с помощью `let rec`. Взаимно рекурсивные функции объединяют в группу `rec`. При полиморфной рекурсии все переменные типа нужно связать явно через `forall`.

```flick
with_stop : (String -> a) -> a
let with_stop f = f "Oslo"

greet : Unit -> String
let greet () =
  use stop <- with_stop
  "Hello, " ++ stop           // "Hello, Oslo"

sum : List Int -> Int
let rec sum xs =
  match xs with
  | [] -> 0
  | [x, ...rest] -> x + sum rest

rec {
  even : List a -> Bool
  let even = fun
    | [] -> true
    | [_, ...xs] -> odd xs

  odd : List a -> Bool
  let odd = fun
    | [] -> false
    | [_, ...xs] -> even xs
}
```

При немедленном вызове лямбды компилятор может вывести тип параметра из аргумента, как в `(fun h -> h ()) greet`. Если у функции есть более короткая равнозначная запись, компилятор по умолчанию требует её использовать. Например, за `fun x -> x` вместо `identity` вы получите ошибку [`FLICK-T097`](../../reference/errors/flick-t097/).

[Вызовы, секции и `use`](../../reference/syntax/#выражения) · [Конвейеры и композиция](../../reference/numbers/#операторы) · [Рекурсия](../../reference/bindings/#рекурсия)

## 5. Коллекции, кортежи и записи

Диапазон задаёт ленивую последовательность `Seq Int`. Квадратные скобки собирают конечный диапазон в `List`. В кортеже можно сочетать значения разных типов.

```flick
let legs = [1..3] ++ [4, 5]               // [1, 2, 3, 4, 5]
let seats = [0..<3]                       // [0, 1, 2]
let more = Seq.take 2 (6..) |> Seq.to_list // [6, 7]
let row = ("Oslo", 3, true)
let (city, (number : Int), _) = row
```

Выражение `...trip` копирует поля записи. Следующая вставка или явно заданное поле заменяет прежнее значение. В `copy` поле `id` меняет даже тип — с `Int` на `String`. Явно задать одно и то же поле дважды нельзя. Точка в начале пути создаёт функцию доступа. Шаг `.?` читает поле внутри `Some`, а при `None` возвращает `None` для всего пути.

```flick
let trip = { id = 1; stop = Some { name = "Oslo" } }
let copy = { ...trip; id = "IC1"; seats = 20 }

let ids = (trip.id, copy.id)              // (1, "IC1")
let city = trip.stop.?name                // Some "Oslo"
let names = List.map .stop.?name [trip]   // [Some "Oslo"]
let count = (_.seats + 1) copy            // 21
```

[Диапазоны](../../reference/syntax/#таблица-операторов) · [Записи и необязательные шаги](../../reference/types/#записи) · [Коллекции](../../reference/collections/)

## 6. Варианты и образцы

`match` проверяет ветви по порядку. Альтернативы через `|` должны связывать одни и те же имена. Условие `when` может оказаться ложным, поэтому ветви без условий должны охватывать все случаи.

```flick
type Ride = Train { line : String; seats : Int } | Bus Int | Walk

describe : Ride -> String
let describe ride =
  match ride with
  | Train { seats = 0 } | Bus 0 -> "full"
  | Train { line; seats = n } when n < 5 -> line ++ "!"
  | Train { line } -> line
  | Bus _ -> "bus"
  | Walk -> "walk"

let alert = describe (Train { line = "IC"; seats = 2 })  // "IC!"
```

В ветви `fun` образцы `x, y` задают два аргумента каррированной функции, а `(x, y)` — один аргумент в виде пары. Для списка можно задать точную длину или сопоставить начало и остаток.

```flick
pick : List (Option String) -> String -> String
let pick = fun
  | [Some name], _ -> name
  | [None, Some name, ..._], _ -> name
  | _, fallback -> fallback

let chosen = pick [None, Some "Bergen"] "Oslo"   // "Bergen"
```

[Образцы](../../reference/syntax/#образцы) · [Ветви функций](../../reference/syntax/#функции-с-ветвями-по-образцам) · [Полнота разбора](../../reference/types/#образцы)

## 7. Обход и циклы

`for … yield` строит ленивую последовательность. В квадратных скобках он сразу собирает список. Если элемент не подходит под образец, цикл его пропускает.

```flick
let squares = for {
  n <- 1..5
  let square = n * n
  if square > 9
} yield square

let values = Seq.to_list squares                              // [16, 25]
let found = [for Some x <- [None, Some 2] yield x]           // [2]
let pairs = [for a <- 1..2; b <- 1..2 if a < b yield (a, b)] // [(1, 2)]
```

Циклы `for … do` и `while` выполняются сразу и возвращают `()`. Результат `loop` задаёт `break`. Во вложенном цикле `break 'rows` завершит и его, и внешний цикл с меткой `'rows`, а `continue 'rows` начнёт следующую итерацию внешнего цикла.

```flick
first_open : List (List Int) -> Option Int
let first_open rows =
  let mut found = None
  'rows: for row <- rows do
    for n <- row do
      if n <= 0 then continue
      found = Some n
      break 'rows
  found

let available = first_open [[0], [3, 5]]    // Some 3

countdown : Int -> Int
let countdown start =
  let mut n = start
  while n > 0 do n = n - 1
  n

digits : Int -> Int
let digits value =
  let mut n = value
  let mut count = 1
  loop {
    if n > -10 && n < 10 then break count
    n = n / 10
    count = count + 1
  }
```

[Списковые выражения](../../spec/04-higher-order/#do-for-и-списковые-выражения) · [Переменные](../../reference/bindings/#переменные) · [Циклы и метки](../../reference/bindings/#локальные-циклы)

## 8. Типы данных и их представление

Псевдоним `Point` даёт типу записи второе имя. Объявление `type Path` вводит новый тип с двумя конструкторами. Значение `End` обозначает конец пути, а `Step` хранит точку и оставшийся путь.

```flick
type alias Point = { x : Int; y : Int }
type Path = End | Step Point Path
  deriving Eq, Show

origin : Point
let origin = { x = 0; y = 0 }
let path = Step origin End            // Path

opaque type Secret = Secret String
opaque type alias Key = { raw : String }
type Handle

@label gauge
unboxed type Seconds = Seconds Float
untagged type Lookup = ByName String | ByNumber Float
untagged type Method = Get = "GET" | Post = "POST"
untagged type Level = Low = 1 | High = 2

let verb = Method.value Get           // "GET"
let methods = Method.all              // [Get, Post]
let parsed = Level.parse 2            // Ok High
```

Ключевое слово `opaque` скрывает представление типа от других модулей. У `Handle` нет конструкторов. В JavaScript значение `Seconds` представлено числом без дополнительной обёртки. У вариантов `untagged` должны различаться представления, а у элементов перечисления — строковые или целочисленные значения. Атрибут `@label` сохраняет во время выполнения имена вида `Module.name` для значений верхнего уровня этого типа (кроме функций).

[Объявления](../../reference/syntax/#объявления) · [Представления и перечисления](../../reference/codegen/#значения) · [Атрибуты](../../reference/syntax/#атрибуты)

## 9. Полиморфизм и строки полей

Экспортированной функции нужна сигнатура (типы приватных функций верхнего уровня компилятор выводит сам, если не задан режим `[lint] require-signatures = "all"`). Обобщить можно только чистое определение. В примере `pair` применяет одну и ту же функцию `keep` к числу и к логическому значению. У результата эффектного вызова и у содержимого изменяемой ячейки тип остаётся фиксированным.

```flick
pair : (forall a. a -> a) -> (Int, Bool)
let pair = (_1 7, _1 true)

example : Unit -> (Int, Bool)
let example () =
  let keep = identity
  pair keep                          // (7, true)

name : forall r. { name : String | r } -> String
let name person = person.name

type alias User = { name : String; id : Int }
let who = name { id = 2; name = "Ada" }  // "Ada"

by_label : Record.HasField "name" r String => r -> String
let by_label = Record.get (Record.label : Record.Label "name") _

type Patch : Type -> Type
type let Patch = Row.MapTypes Option

patch : Patch User
let patch = { name = Some "Ada"; id = None }
```

У закрытой записи набор полей задан точно. Хвост `r` допускает дополнительные поля. Ограничение `Record.HasField` требует, чтобы в записи было поле с указанным именем и типом. Здесь `Row.MapTypes Option` оборачивает тип каждого поля в `Option`, сохраняя имена полей.

Если вместо части сигнатуры написать `_`, компилятор выведет недостающий тип. Например, в `swap : (Int, Bool) -> _` он определит тип результата по телу функции. Если оставить в типе `todo`, сборка завершится ошибкой.

[Сигнатуры](../../reference/types/#сигнатуры) · [Обобщение](../../reference/bindings/#обобщение) · [Высшие ранги](../../reference/types/#функции-и-высшие-ранги) · [Записи](../../reference/types/#записи) · [Ограничения строк](../../reference/classes/#примитивы-строк) · [Функции над строками](../../reference/classes/#вычисление-типа-записи)

## 10. Кинды, вычисления на уровне типов и GADT

Кинд определяет, какие аргументы принимает выражение на уровне типов и какой результат оно даёт. Например, `List` принимает тип, а `Tag` — натуральное число. Оба возвращают тип.

```flick
type alias Wrapped (f : Type -> Type) a = { value : f a }
kind Tree k = Leaf k | Fork (Tree k) (Tree k)
type Glyph : (Char, Symbol)
type let Glyph = ('λ', "lambda")
type Next : Int -> Int
type let Next n = (n + 1) % 4        // Next (-2) = 3

type Tag (n : Nat) = Tag

type Size : forall k. List k -> Nat
type let rec Size xs =
  match xs with
  | [] -> 0
  | [_, ...rest] -> 1 + Size rest

limit : Tag (Size ["red", "blue"]) -> Tag 2
let limit = identity

kind Truth = Yes | No
type Storage : Nat -> Type
type let Storage n =
  let fits = fun x -> x <= 255
  if fits n then UInt8 else Int
```

При каждом рекурсивном вызове `Size` список становится короче. Во время проверки типов компилятор сводит `Storage 9` к `UInt8`.

В обобщённом алгебраическом типе данных (GADT) конструктор может задать конкретный индекс результата. У `Ready` один конструктор, `Yes`. В его ветви `s` равен `Full`, поэтому `Missing` невозможен и во втором `match` достаточно одной ветви. До выполнения компилятор стирает и свидетельство с пометкой `erased`, и его разбор.

```flick
kind State = Empty | Full
type Slot (s : State) a =
  | Missing : Slot Empty a
  | Filled a : Slot Full a
type Ready (s : State) =
  | Yes : Ready Full

read : erased (Ready s) -> Slot s a -> a
let read evidence slot =
  match evidence with
  | Yes ->
    match slot with
    | Filled x -> x

let answer = read Yes (Filled 42)      // 42
```

[`Refl`](../../reference/gadts/#свидетельство-равенства-типов) сообщает компилятору, что `a` и `b` — один и тот же тип. GADT также может уточнять [индексы строк](../../reference/gadts/#индексы-строк) с киндом `ServiceRow`, `ErrorRow` или `CaptureRow`.

```flick
import TypeEq exposing (TypeEq(..))

convert : TypeEq a b -> a -> b
let convert = fun
  | Refl -> identity
```

[Кинды](../../reference/types/#кинды) · [Функции уровня типов](../../reference/syntax/#типы-строки-и-кинды) · [Уточнение в GADT](../../reference/gadts/#уточнение-типа-в-ветви) · [Стираемые свидетели](../../reference/types/#стираемые-свидетели)

## 11. Классы, экземпляры и словари

Зависимость `c -> a` означает, что тип контейнера определяет тип элемента. Суперкласс даёт операцию сравнения. Экземпляр может использовать метод по умолчанию или заменить его своим.

```flick
class Eq a => Sample c a | c -> a =
  first : c -> a
  begins : c -> a -> Bool
  let begins xs x = first xs == x

type Duo a = Duo a a
instance Eq a => Sample (Duo a) a =
  let first (Duo x _) = x

let matched = begins (Duo 3 4) 3      // true

same : (forall x. Eq x => Eq (f x), Eq a) =>
  f (Option a) -> f (Option a) -> Bool
let same = (==)

type Printable =
  | Show a => Print a : Printable

render : Printable -> String
let render = fun
  | Print x -> show x
```

Функция `same` требует, чтобы для любого `x` из `Eq x` следовало `Eq (f x)`. Конструктор `Print` хранит значение скрытого типа вместе со словарём `Show` для этого типа. Поэтому в ветви `Print x` можно вызвать `show x`.

```flick
unboxed type Seconds = Seconds Int
unboxed type Minutes = Minutes Int
  deriving Eq, Show

@implicit
instance Into Minutes Seconds =
  let into (Minutes n) = Seconds (60 * n)

wait : Seconds
let wait = Minutes 2                  // Seconds 120

unboxed type Total = Total Int
instance Semigroup Total =
  let combine (Total a) (Total b) = Total (a + b)

unboxed type Visits = Visits Int
  deriving Eq, Show
  deriving Semigroup via Total

let sum = combine (Visits 1) (Visits 2)   // Visits 3
```

Если известны исходный и целевой типы, `@implicit` разрешает компилятору применить единственное подходящее преобразование `Into`. С помощью `via` можно использовать реализацию для типа с совместимым представлением. В примере `Visits` получает операцию сложения от `Total`. Экземпляр должен быть единственным, а пакет, в котором он объявлен, должен владеть классом или подходящим типом. Для работы со структурой данных `deriving Generic` создаёт функции `to_rep` и `from_rep`.

Если два квантифицированных ограничения задают разные типы элемента для одного и того же контейнера, компилятор выдаст `FLICK-C003`. Перестановка ограничений ничего не изменит.

Вторая сигнатура задаёт ограничение для реализации метода по умолчанию. Здесь `Show` нужен только тем экземплярам, которые используют эту реализацию. Через [`CallSite`](../../reference/classes/#место-вызова) функция получает сведения о том, где её вызвали.

```flick
import CallSite exposing (CallSite)

class Label a =
  label : a -> String
  label : Show a => a -> String
  let label = show

instance Label Int

trace : (CallSite, Label a) => a -> String
let trace x = CallSite.place ++ " " ++ label x
```

[Зависимости](../../reference/classes/#классы) · [Методы по умолчанию](../../reference/classes/#экземпляры-классов) · [Квантифицированные ограничения](../../reference/classes/#квантифицированные-ограничения) · [Разрешение](../../reference/classes/#разрешение) · [Преобразования](../../reference/classes/#неявные-преобразования) · [Вывод экземпляров](../../reference/classes/#автоматический-вывод-экземпляров-классов) · [Стратегии](../../reference/classes/#вывод-через-стратегию) · [Словари](../../reference/classes/#словари-в-значениях)

## 12. Контракты, доказательства и законы

Команда `flick check` отклонит вызов `spend 10 12`, поскольку условие `12 <= 10` ложно. Чтобы [проверить контракт](../../reference/proofs/#контракты-функций) для всех допустимых аргументов, выполните `flick prove`. При запуске программы условия контракта не вычисляются.

```flick
spend : Int -> Int -> Int
let spend balance cost
where
  require (0 <= cost && cost <= balance)
  ensure (fun left -> 0 <= left && left <= balance)
=
  balance - cost

type Coins (n : Nat) = Coins
proof change where same_type (Coins (1 + 2)) (Coins 3) = refl
proof certain where holds true = refl

proof lift (x : a) (y : a) (h : equal x y)
where equal (Some x) (Some y) = cong (fun z -> Some z) h
```

По предпосылке `h` правило `cong` доказывает равенство результатов функции на равных аргументах. Закон класса задаёт утверждение, которое нужно доказать для конкретного экземпляра. Укажите имена доказанных лемм в наборе `lawful`. Компилятор проверит и сотрёт доказательства. Их гарантии распространяются только на проверенные определения и не охватывают саму среду выполнения.

```flick
class Flip a =
  flip : a -> a
  law twice (x : a) where equal (flip (flip x)) x

type Side = Heads | Tails
instance Flip Side =
  let flip = fun
    | Heads -> Tails
    | Tails -> Heads

proof back (s : Side) where equal (flip (flip s)) s =
  match s with
  | Heads -> refl
  | Tails -> refl

proof sides where lawful Flip Side = { twice = back }

still : Flip.Dict Side
let still = Flip.dictionary { flip = identity }

proof fixed (x : Side) where equal (identity (identity x)) x = refl
proof still_law where lawful Flip Side from still = { twice = fixed }
```

Два набора подтверждают законы для разных реализаций. Первый использует экземпляр, второй — явный словарь `still`. Правило `symm` меняет стороны равенства местами, `trans` связывает два равенства, а `funext` доказывает равенство функций по их значениям на каждом аргументе.

[Контракты](../../reference/syntax/#объявления) · [Вычисляемые индексы](../../reference/proofs/#вычисляемые-индексы) · [Правила доказательств](../../reference/proofs/#правила) · [Законы](../../reference/proofs/#законы-и-наборы) · [Именованные словари](../../reference/proofs/#именованные-словари) · [Модули доказательств](../../reference/proofs/#модули-доказательств-и-flick-prove)

## 13. Модули и абстрактные типы

Файл `src/App/Keys.fl` задаёт модуль `App.Keys`. Заголовок перечисляет его экспорты. Вложенный модуль видит предыдущие определения родителя. Импортировать его из другого файла нельзя.

```flick
module App.Keys exposing (Source, packed, item, answer)

type module Source =
  type Key
  value : Key
  size : Key -> Int

module Local exposing (Key, value, size) =
  type alias Key = String
  value : Key
  let value = "Ada"
  size : Key -> Int
  let size = String.length

packed : Module Source
let packed = pack Local as Source

item : exists K : Source. K.Key
let item = unpack packed as K in K.value

answer : Int
let answer = unpack item as K, x in K.size x   // 3
```

Каждый `unpack` вводит новый абстрактный тип. Экзистенциальное значение `item` хранит модуль `K` вместе со значением типа `K.Key`. После распаковки к этому значению можно применить `K.size`.

```flick
module App.Facade exposing (module App.Keys, Factory, Input, Output)
import App.Keys

type module Input =
  type Key

type module Output =
  type Value
  value : Value

type module Factory =
  (S : Input) -> Output with type Value = S.Key
```

`private module` ограничивает импорт пределами пакета. Запись `import App.Keys as K` задаёт короткое имя, `exposing (Side(..))` открывает тип с экспортированными конструкторами, `exposing (..)` — все экспорты. Для реэкспорта модуля укажите его исходный путь.

Значения верхнего уровня вычисляются при загрузке модуля. Их начальные выражения должны быть чистыми. Локальное определение может затенять импортированное имя. При неоднозначности добавьте имя модуля.

Файл параметризованного модуля можно начать с `module App.Make(S : App.Keys.Source) : Output`, объявив контракт результата `Output` в том же файле. Выражение `module A = App.Make(App.Input)` применяет `App.Make` к `App.Input` при компиляции; каждое новое применение создаёт свежие абстрактные типы результата. Конструкция `with type` указывает, какие типы клиент модуля может считать равными.

Группа `(A : Input, B : Input)` принимает оба модуля сразу. Две группы `(A : Input)(B : Input)` допускают частичное применение. Анонимную функцию над модулями записывают как `module (K : Input) -> Make(K)`. Через псевдоним `module Narrow : Factory = F` доступны только члены `Factory`.

В контракте можно потребовать конкретный класс или сервис, например `class Eq = Prelude.Eq` или `service Clock = Time.Clock`. Здесь `Table` требует вложенный модуль, локальный словарь для его ключей и доказательство именно для этого словаря.

```flick
class KeyEq a =
  equal_key : a -> a -> Bool
  law reflexive (x : a) where holds (equal_key x x)

type module Keys =
  type Key
  eq : KeyEq.Dict Key
  instance KeyEq Key from eq
  proof laws where lawful KeyEq Key from eq

type module Table =
  module K : Keys
  lookup : K.Key -> Option String
```

Если из-за синтаксической ошибки модуль остался [неполным](../../reference/modules/#неполные-модули), компилятор всё ещё может определить типы уже разобранных экспортов. Для сборки ошибку придётся исправить.

[Импорты](../../reference/modules/#импорты) · [Экспорт](../../reference/modules/#экспорт) · [Вложенные модули](../../reference/modules/#вложенные-модули-в-одном-файле) · [Параметры](../../reference/modules/#контракты-модулей-и-параметризованные-модули) · [Сигнатуры высшего порядка](../../reference/modules/#сигнатуры-модулей-высшего-порядка) · [Упаковка модулей](../../reference/modules/#упакованные-модули-и-экзистенциальные-результаты) · [Инициализация](../../reference/modules/#инициализация-и-модули-входа) · [Затенение](../../reference/modules/#затенение-и-неоднозначность)

## 14. Зависимые и независимые шаги

В блоке `do` строка `seat <- requested` извлекает номер места из `Some`. Образец слева от `<-` должен подходить всегда. Если передать `None`, остальные шаги пропускаются. Условие `if` использует `Alternative`, чтобы завершить блок с пустым результатом. Здесь при `seat <= 0` функция вернёт `None`.

```flick
seat_index : Option Int -> Option Int
let seat_index requested = do {
  seat <- requested
  if seat > 0
  pure (seat - 1)
}

let aisle = seat_index (Some 4)   // Some 3
let lobby = seat_index (Some 0)   // None
```

В группе с `and` правая часть каждого связывания вычисляется независимо от результатов остальных. Здесь сразу за группой идёт `pure`, поэтому достаточно `Applicative`. Если следующий шаг зависит от полученной пары, понадобится `Monad`. Само по себе `and` не запускает вычисления параллельно.

```flick
pair : Applicative f => f a -> f b -> f (a, b)
let pair left right = do {
  x <- left and y <- right
  pure (x, y)
}

let ticket = pair (Some "A") (Some 4)    // Some ("A", 4)
let rows = pair ["A", "B"] [1, 2]
// [("A", 1), ("A", 2), ("B", 1), ("B", 2)]
```

[Связывания и условия](../../reference/syntax/#выражения) · [`do`, `for` и списковые выражения](../../spec/04-higher-order/#do-for-и-списковые-выражения)

## 15. Когда выполняется код?

Каждая стрелка описывает одну стадию вызова. Тип `a -> b` обозначает чистую функцию. Для вызова функции типа `a ->{r; e} b` нужны сервисы из строки `r`, а при выполнении может возникнуть ошибка из строки `e`. Запись `none` обозначает пустую строку. Вызов через `->{}` остаётся эффектным.

```flick
import Ref

next : Ref Int -> Unit ->{State} Int
let next cell () =
  Ref.set cell (Ref.get cell + 1)
  Ref.get cell

twice : ~(Eff r e Int)^c ->{r; e} (Int, Int)
let twice = (await _1, await _1)

readings : Unit ->{State} ((Int, Int), Int, Int)
let readings () =
  let lazy mut seed = 100
  seed = 0
  let tick = next (Ref.make (await seed))
  let pair = twice (tick ())          // (1, 2)
  let cached = lazy { tick () }
  (pair, await cached, await cached)   // ((1, 2), 3, 3)
```

Пометка `~` у параметра `twice` означает, что при вызове функции по имени компилятор обернёт `tick ()` в `task { … }`. Каждый `await` запускает эту задачу заново. Ячейка `lazy` запоминает первый результат или ошибку. Прерывание сбрасывает ячейку.

Конструкция `let lazy x = …` создаёт локальную ячейку. В изменяемую ячейку `let lazy mut` можно записать значение до первого чтения. В примере после `seed = 0` первое чтение вернёт `0`, а начальное значение `100` не вычислится.

```flick
force : Awaitable t r e a => t ->{r; e} a
let force value = await value

sequence : Eff r e a -> Eff s f b ->{r + s; e + f} (a, b)
let sequence a b = (await a, await b)
```

Стадия `a ->{Atom.Read} b` выполняется синхронно. Для операции, которая может приостановить выполнение, например `Fiber.join`, нужен `Async`. Для `Eff`, `Lazy` и пользовательских типов оператор `await` выбирает нужный экземпляр `Awaitable`. Оператор `+` объединяет строки без повторов.

[Стадии](../../reference/effects/#стадии) · [Синхронные вызовы](../../spec/01-direct-calls/#синхронные-стадии) · [Отложенные аргументы](../../reference/effects/#task-и-await) · [Awaitable](../../reference/effects/#awaitable) · [Ленивые ячейки](../../reference/effects/#lazy) · [Async](../../reference/effects/#что-может-приостановиться-async)

## 16. Отсутствие значения и типизированные ошибки

В функции с результатом типа `Option` оператор `?` извлекает значение из `Some`, а при `None` сразу возвращает `None` из функции. Оператор `orelse` вычисляет запасной вариант только при `None`.

```flick
add : Option Int -> Option Int -> Option Int
let add a b = Some (a? + b?)

let total = add (Some 3) None orelse 0    // 0
```

В `Result` и успешный результат, и ошибка представлены как данные. Оператор `?` у `Result` действует как `from_result` — при `Err` он поднимает типизированную ошибку. Блок `result` выполняется сразу и снова превращает такие ошибки в данные.

```flick
type error Empty
type error Short = Short Int

check : String ->{; Empty, Short} String
let check text =
  let input : Result Empty String = if text == "" then Err Empty else Ok text
  let name = input?
  if String.length name < 3 then Fail.fail (Short 3) else name

inspect : String ->{} Result (Errors {Empty, Short}) String
let inspect text = result { check text }

guest : String ->{; Short} String
let guest text = check text catch
  | Empty -> "guest"

label : String ->{} String
let label text =
  try guest text with
  | Short n -> "min: \{n}"
```

Если ветвь без условия охватывает все значения некоторого типа ошибки, этот тип исчезает из строки ошибок. Оператор `catch` обрабатывает только типизированные ошибки. Ни `result`, ни `catch` не перехватывают дефекты и прерывания. Тип `Exit` описывает любой исход выполнения, включая `Failure` при сбое.

[Постфиксный `?`](../../reference/syntax/#выражения) · [Ожидаемые ошибки](../../reference/effects/#ожидаемые-ошибки) · [Блоки result](../../reference/effects/#result---) · [Failure и Exit](../../spec/05-errors-and-concurrency/#ошибка-как-данные-и-ошибка-выполнения)

## 17. Сервисы, слои и обработчики

Сервису можно передать готовую реализацию или собрать её с помощью слоя. В строке сервисов `...` добавляет именованный набор, `-` удаляет элемент, а `| r` оставляет строку открытой. Выражение `{-Clock | r}` исключает `Clock` из произвольной строки `r`.

```flick
service Clock =
  now : Unit ->{} Int

type alias Env = {Clock, Async}
type alias LocalEnv = {...Env, -Async}
type WithoutClock : ServiceRow -> ServiceRow
type let WithoutClock r = {-Clock | r}

fixed : Clock.Impl
let fixed = { now = fun () -> 42 }

layer : Layer none none {Clock}
let layer = Layer.succeed Clock fixed

with_clock : Eff {Clock | r} e a ->{r; e} a
let with_clock job = provide layer { await job }

test_time : Unit ->{} Int
let test_time () = provide Clock fixed { Clock.now () }  // 42
```

`tail` возвращает значение операции. `abort` передаёт управление обработчику. Ветвь `control` получает продолжение `resume`, которое можно вызвать не более одного раза. Ветвь `return` обрабатывает нормальное завершение.

```flick
effect Log a =
  tail enabled : Unit ->{} Bool
  control emit : a ->{} Unit
  abort stop : forall b. Unit ->{} b

collect : (Unit ->{Log a} Unit) ->{} List a
let collect body =
  try body () with
  | Log.enabled () -> true
  | Log.emit item -> [item] ++ resume ()
  | Log.stop () -> []
  | return () -> []

example : Unit ->{} List Int
let example () = collect (fun () -> Log.emit 7)  // [7]
```

Для `control` нужна среда с поддержкой продолжений, например Go или JS с `rt`. Адаптер Effect для JS эту операцию не поддерживает.

Через `type let` вычисляют [строки сервисов](../../reference/effects/#строки-вычисленные-type-let) и [строки ошибок](../../reference/effects/#строки-ошибок-вычисленные-type-let). Если функция требует меньше сервисов или может вернуть меньше видов ошибок, её можно передать туда, где сигнатура допускает более широкий набор.

[Наборы сервисов](../../reference/services/#наборы-сервисов-и-ошибок) · [Слои](../../reference/services/#слои-и-provide) · [Обработчики](../../reference/effects/#эффекты-и-handlers)

## 18. Локальное состояние, регионы и захваты

Переменной, объявленной через `let mut`, можно присваивать новые значения. Чтобы передать изменяемую ячейку другой функции, откройте новый регион с помощью `mut`. Из региона можно вернуть копию значения. Сама ячейка за его пределами недоступна.

```flick
type alias Counter = { mut n : Int }
type alias Stats = { mut n : Int; atomic hits : Int }

reset : Local s Stats ->{mut s} Local s Stats
let reset old = { ...old; n = 0 }

bump : Local s Counter ->{mut s} Unit
let bump c = c.n = c.n + 1

count : List Bool -> Int
let count flags = mut s {
  let c : Local s Counter = { n = 0 }
  for flag <- flags do { if flag then bump c }
  c.n
}

count_local : List Bool -> Int
let count_local flags =
  let mut n = 0
  for flag <- flags do { if flag then n = n + 1 }
  n
```

Функция `reset` создаёт новую запись с собственными изменяемыми полями. Вставить поля другой записи можно только один раз и только в начале. Копировать разрешено только те поля, значения которых можно дублировать. Каждое [поле `atomic`](../../reference/types/#записи) читается атомарно, но по отдельности. Пока копируется второе поле, первое уже может измениться.

В блоке `mut { … }` у региона нет имени. Массив `Local.Array` хранит в нём фиксированное число элементов. При выходе за границы возникает `Local.Array.IndexError`.

```flick
import Arena

later : Arena.Value s String -> (Eff {State} none String)^{s}
let later view = task { Arena.get view }

copy : Unit ->{State} String
let copy () = scope {
  let pool = Arena.make ()
  let view = Arena.alloc pool "hello"
  await (later view)
}
```

Квалификатор `^{s}` разрешает запускать задачу, пока открыт регион `s`. Запись `^c` обозначает строку захватов, а `^(c + d)` объединяет две такие строки. Из `scope` можно вернуть текст `"hello"`. Обратиться к ячейке арены после закрытия региона уже нельзя.

Компилятор определяет вариантность по тому, как используется параметр. У `List` можно расширить тип элемента, а у `Ref` тип содержимого фиксирован.

[Локальная память](../../reference/regions/#локальная-изменяемая-память) · [Массивы](../../reference/regions/#локальные-массивы) · [Арены](../../reference/regions/#областные-арены) · [Захваты](../../reference/regions/#квалификаторы) · [Вариантность](../../reference/regions/#вариантность-данных)

## 19. Владение и очистка

Ограничение `Dup` разрешает использовать значение повторно, а `Discard` — отбросить его. Значение `affine` можно израсходовать не более одного раза. Значение `linear` нужно израсходовать ровно один раз в каждой ветви, после которой выполнение продолжается. Параметр типа может обозначать стадию протокола.

```flick
affine type Coupon = Coupon Int
type Open = Open
type Paid = Paid
type Uncertain = Uncertain
linear type Bill phase = Bill Int
type Payment = Accepted (Bill Paid) | Pending (Bill Uncertain)

swap : forall (linear a) (linear b). (a, b) -> (b, a)
let swap (x, y) = (y, x)

pay : Bill Open -> Bill Paid
let pay (Bill n) = Bill n

receipt : Bill Paid ->{} Int
let receipt bill =
  let job : Once (Eff none none Int) = task {
    let (Bill n) = bill
    n
  }
  await job
```

Если статус платежа неизвестен, `Pending` возвращает счёт, который ещё нужно сверить. В `receipt` можно передать только `Bill Paid`. Благодаря параметрам `linear` функция `swap` может поменять местами два линейных значения. Если функция может отбросить аргумент, подойдёт `forall (affine a).`.

Задачу, которая захватила `bill`, можно запустить только один раз. Функция `borrow_owned` даёт исключительный доступ к изменяемой памяти, а `borrow_read` — читать неизменяемые поля. Заимствование ограничено пределами вызова; пока оно активно, приостанавливать выполнение нельзя.

```flick
type alias Stock = { sku : Int; mut left : Int }

sell : Unit ->{State} (Int, Int)
let sell () =
  let item : Owned Stock = { sku = 7; left = 2 }
  let id = borrow_read item .sku
  let left = borrow_owned item (fun x ->
    x.left = x.left - 1
    x.left
  )
  (id, left)                             // (7, 1)
```

Когда дочерние задачи завершатся, `scope` запустит обработчики в порядке, обратном порядку регистрации. Обработчик `defer` срабатывает всегда, а `errdefer` — только при необработанной ошибке, дефекте или отмене. Если функция вернула значение `Err`, она завершилась успешно и `errdefer` не сработает.

```flick
service Tx =
  close : Unit ->{} Unit
  rollback : Unit ->{} Unit

transaction : Eff r e a ->{Tx | r; e} a
let transaction job = scope {
  defer { Tx.close () }
  errdefer { Tx.rollback () }
  await job
}
```

Владение захваченным ресурсом сразу переходит к обработчику `defer`. С `errdefer` ресурс можно сохранить при успешном завершении. Для значений с `Close` используйте `Resource.own`. Функция `Resource.make` связывает получение ресурса с его освобождением, а `ScopedRef.use` даёт временный доступ к ресурсу.

[Владение](../../reference/ownership/#linear-affine-dup-и-discard) · [Протоколы](../../reference/ownership/#протоколы-с-фазами-типов-и-восстановление-через-uncertain) · [Once](../../reference/ownership/#кратность-функций-задач-и-ленивых-вычислений-once) · [Заимствования](../../reference/ownership/#ограниченные-синхронные-заимствования-borrow_owned-borrow_read) · [Очистка](../../reference/resources/#инструкции-defer-и-errdefer) · [Владение ресурсом](../../reference/resources/#владение-значением) · [Аренда](../../reference/regions/#аренда)

## 20. Конкурентное выполнение

Функция `parallel` запускает две задачи. В `parallel_all` первый аргумент задаёт максимальное число задач, которые могут выполняться одновременно. Оно должно быть положительным. Результаты идут в порядке исходного списка. При сбое группа прерывает остальные задачи и ждёт их завершения. Функция `parallel_results` собирает типизированные результаты, а `parallel_exits` — все исходы `Exit`.

```flick
batch : Unit ->{} List Int
let batch () = parallel_all 2 [task { 1 }, task { 2 }, task { 3 }]

fastest : (Detached r, Send c, Send a, Send e) => (Eff r e a)^c -> (Eff r e a)^c ->{r; e} Option a
let fastest a b = timeout_option 500 (race_success a b)
```

`race_success` ждёт первого успешного результата, а `race_first` возвращает результат первой завершившейся задачи, даже если это ошибка. Если за 500 мс результата нет, `timeout_option` вернёт `None`. В том же случае `timeout` поднимет `TimeoutError`. После прерывания на освобождение ресурсов может понадобиться дополнительное время.

```flick
import Queue

relay : Unit ->{Alloc, Async} Option Int
let relay () = scope owner {
  let q : Queue.Queue none Int = Queue.bounded 1
  let producer = Fiber.spawn owner (fun _ -> ()) (task { Queue.offer 42 q })
  ignore (Fiber.join producer)
  Queue.take q                           // Some 42
}
```

Функции `Fiber.spawn` передают владельца и обработчик сбоев. Вызов `Fiber.join` дожидается результата задачи и передаёт ошибку вызывающему коду, а `Fiber.interrupt` отменяет задачу и ждёт её завершения. При закрытии владелец отменяет оставшиеся задачи.

Ограничение `Detached r` исключает операции `control` и `abort` при переходе в другой файбер. Для инициализатора `lazy` достаточно `NoControl r`. Через `Channel.from_queue` очередь читают как поток данных. Для передачи владения служат `Queue.offer_owned` и `Fiber.spawn_once`.

[Параллельные операции](../../spec/05-errors-and-concurrency/#конкурентные-операции-с-разными-контрактами) · [Гонки и таймауты](../../spec/05-errors-and-concurrency/#гонки-и-таймауты) · [Дочерние файберы](../../reference/regions/#дочерние-файберы) · [Передача владения](../../reference/ownership/#каналы-волокна-и-стандартная-библиотека) · [Очередь](../../api/queue/#bounded) · [Канал](../../api/channel/#from_queue)

## 21. Внешние функции

В привязке к JavaScript после `from` можно указать глобальное имя, экспорт модуля или код в строке. За чистоту вызова с `pure` отвечает автор привязки. Для обычного эффектного вызова сигнатура указывает, вернёт ли функция JavaScript промис. При `arity 0` аргумент `()` не передаётся.

```flick
@when "js && node"
module App.Departures exposing (square, now_ms, departures, refresh)

square : Float -> Float
foreign pure square from inline "(x) => x * x"

now_ms : Unit ->{IO} Float
foreign now_ms from global "Date.now"
  arity 0

departures : String ->{Async} List String
foreign departures from "./board.mjs" "departures"
  cancel signal

refresh : Unit ->{Async} Unit
foreign effect refresh from "./board.mjs" "refresh"

foreign blocked reserve "needs policy: callback lifetime"
```

[`@when`](../../reference/ffi/#условия-окружения-и-хост-пакеты) ограничивает модуль средой Node.js. У `departures` в строку сервисов входит `Async`, поэтому вызов ждёт выполнения промиса. Пометка `cancel signal` добавляет аргумент `AbortSignal`. Из `./board.mjs` нужно экспортировать функции `departures` и `refresh`.

Общие функции для нескольких привязок можно вынести в [`foreign module inline`](../../reference/ffi/#встроенный-внешний-код). Если внешняя функция создаёт значение Effect, используйте `foreign effect`. Для JavaScript понадобится [адаптер Effect](../../reference/backends/#режимы-среды-выполнения-javascript). Если при импорте создать привязку не удалось, `foreign blocked` сохраняет имя и причину отказа. Попытка вызвать такую функцию приведёт к ошибке.

Для аргумента с регионом или `^c` укажите, как долго хост может его хранить. При `retention call` хост может пользоваться аргументом только во время внешнего вызова, при `retention owner` — до закрытия владельца.

Указывая `passes r`, автор привязки гарантирует, что она использует строку `r` только для вызова переданных ей функций. Пометка `reviewed` фиксирует проверенное объявление для `flick ffi check`. Адаптер может передать получателя (`this`), развернуть последний список в отдельные аргументы (`variadic`) или пробросить сигнал отмены в Go (`cancel context`).

Аргументы нумеруются с нуля, поэтому `owned 0` передаёт владение первым аргументом. При `nullable` отсутствие результата преобразуется в `None`. Пометка `optional 0` разрешает пропустить первый аргумент, а `catch f` переводит сбой хоста в типизированную ошибку. В `FuncRef` можно передать только функцию без локальных захватов.

```flick
twice : FuncRef (Int -> Int)
let twice = (* 2)
let four = FuncRef.fun twice 2   // 4

@export "distance"
distance : Float -> Float -> Float
let distance x y = Float.sqrt (x * x + y * y)
  @native "Math.hypot" when js
  @native "math.Hypot" when go
```

`@export` задаёт имя для хоста. `@native` выбирает реализацию для конкретной платформы. Если условие не подходит, выполняется тело на Flick. У типа с `@native when js` представление на JS определяет бэкенд. Атрибуты `@ts` и `@go` описывают внешние типы. [Нативная VM](../../reference/ffi/#vm-target) поддерживает и привязки к C, например `@c "struct"`. Перед передачей данных сверьтесь с таблицей [ABI значений](../../reference/ffi/#abi-значений).

[Режимы](../../reference/ffi/#режимы) · [Метаданные](../../reference/ffi/#метаданные) · [Обратные вызовы](../../reference/ffi/#функции-обратного-вызова) · [Нативные переопределения](../../reference/ffi/#нативные-переопределения) · [Экспорт для хоста](../../reference/codegen/#экспорт-под-именами-хоста-и-библиотеки) · [Импорт .d.ts](../../reference/ffi/#импорт-dts-пакета) · [Импорт Go](../../reference/ffi/#импорт-пакета-go-goffi)

## 22. Стандартная библиотека

Модуль `Prelude` доступен в каждом модуле программы. В отдельных файлах можно сразу пользоваться и пакетом `std`. В проекте добавьте `std` и остальные нужные пакеты в `flick.toml`. По умолчанию `std` открывает модули `List`, `String`, `Option`, `Result`, `Int`, `Float` и `Seq`. Другие модули импортируйте по имени. Преобразуем названия станций в байты для отправки по сети.

```flick
import Bytes

let stops = [" Oslo", "Voss "]
let line = stops |> List.map String.trim |> String.join "/"
let wire = Bytes.encode_utf8 line
let size = Bytes.length wire   // 9
let first = Bytes.get 0 wire   // Some 79
```

В `HashMap` удобно искать станцию по коду, а в `Chunk` — объединять порции данных. У `Buffer m n a` ёмкость входит в тип. Пакет `stream` обрабатывает данные порциями. Для JavaScript проверьте [настройки адаптера Effect](../../reference/backends/#2-переключение-между-rt-и-effect). Здесь функция собирает в список только первые два названия.

```flick
import Stream

preview : List String ->{} List String
let preview names =
  Stream.from_list names
  |> Stream.map String.trim
  |> Stream.take 2
  |> Stream.run_collect
```

[Prelude и пакеты](../../reference/stdlib/#язык-и-std) · [Коллекции](../../reference/collections/) · [Буферы](../../reference/buffers/) · [Байты](../../api/bytes/) · [Потоки](../../api/stream/) · [Файлы](../../api/file/) · [Дочерние процессы](../../reference/stdlib/#дочерние-процессы) · [Все модули](../../api/)

## 23. Плагины и генерация кода

Компилятор преобразует блок плагина в код на Flick. Укажите пакет с плагином в разделе `[dependencies]` файла `flick.toml`. Для встроенного блока вроде `sql { … }` этого достаточно. Сторонний плагин нужно ещё и импортировать, как в примере с [плагином Pairs](../../reference/plugins/#как-подключить-плагин).

```flick
module App.Board exposing (point)

import Pairs exposing (Pair, plugin pairs)

point : { x : Float; label : String; blocks : Float }
let point = pairs { x = 2.0; label : String = "gate" }
```

Плагин может читать токены блока, проверять вызовы и выводить экземпляры классов. Атрибут `@derive` поручает вывод экземпляров плагину пакета. Ему можно передать параметры, например `deriving Arbitrary { depth = 3 }`. Команда `flick expand` покажет результат.

```flick
module Pairs exposing (..)

@derive
class Arbitrary a =
  arbitrary : a
```

В приложении можно вывести экземпляр для типа из текущего модуля или из другого модуля того же пакета.

```flick
module App.Examples exposing (..)
import Pairs
import App.Shapes

type Point = Point Float Float
  deriving Pairs.Arbitrary

deriving instance Pairs.Arbitrary (App.Shapes.Shape)
```

Плагин может ввести свой атрибут, например `@my.prefix`. Встроенные метки `@cell`, `@maker` и `@owner` помогают плагинам [проверять вызовы](../../reference/plugins/#проверки-вызовов). Атрибут `@stores` указывает, что тип хранит функции обратного вызова. Атрибуты `@lang` и `@sync` доступны только встроенным модулям.

[Синтаксис плагинов](../../reference/plugins/#как-подключить-плагин) · [Вывод экземпляров](../../reference/plugins/#derive) · [Атрибуты](../../reference/syntax/#атрибуты) · [Плагины на Flick](../../reference/plugins/#как-написать-плагин-на-flick) · [Зависимости проекта](../../reference/project/#зависимости-flick)

## 24. Схемы, кодеки и SQL

Зададим отдельный тип для номера поезда. Функция `Train.parse n` проверяет число во время выполнения. Если уже при компиляции видно, что константа нарушает условие, компилятор выдаст `FLICK-D006`. Функция `Train.check n` возвращает `Bool`, а `Train.value` извлекает число. В ветви `n > 0` компилятор сам доказывает условие, поэтому `Train.prove n` сразу возвращает `Train`. Схема описывает запись, а кодек задаёт имена полей в JSON.

```flick
import Codec

refined type Train = Int where fun n -> n > 0
  deriving Eq, Schema

train : Int -> Option Train
let train n = if n > 0 then Some (Train.prove n) else None

type alias Trip = { number : Train; stop : String }
  deriving Schema

trip_json : PureCodec Json Trip
let trip_json = codec Trip.schema {
  number = field "train_id" Train.json
  stop = field "station" String.json
}
```

[Уточняющие типы](../../reference/schema/#уточнённые-типы) · [Доказательство условия](../../reference/schema/#доказательство-уточнения) · [Вывод схем](../../reference/schema/#автоматический-вывод-схем) · [Поля кодека](../../reference/schema/#dsl-кодеков) · [FLN](../../reference/schema/#fln-кодеки-и-сущности-времени-выполнения)

Типизированный запрос можно сохранить как значение. В этом примере компилятор определяет по описанию таблицы PostgreSQL, что у `p.code` тип `String`. Если в столбце допустим `NULL`, результат чтения получает тип `Option`. Подключение к базе понадобится при выполнении запроса.

```flick
import Sql exposing (Pg)

sql table Stops "stops" {
  code : text primary key as String
  platform : text as String
}

lookup : Sql.Template Pg { code : String } { platform : Option String }
let lookup = sql p {
  from stop in Stops
  where stop.code == p.code
  select { platform = stop.platform }
}
```

Компилятор также может восстановить описание таблицы по миграциям. В разделе `[sql]` файла `flick.toml` выберите диалект PostgreSQL или SQLite.

```flick
sql migration 1 "stops" {
  create table stops (code text primary key, platform text);
}
```

[Таблицы](../../reference/sql/#таблицы) · [Запросы и соединения](../../reference/sql/#запросы) · [Транзакции](../../reference/sql/#транзакции) · [Миграции](../../reference/sql/#миграции) · [SQLite](../../reference/sql/#sqlite)

## 25. Компоненты и серверные функции

Пакет `ui` предназначен для JavaScript. Код подготовки выполняется один раз для каждого экземпляра компонента. Блок `ui` при каждой отрисовке читает текущее состояние. Пока выполняется обработчик, `Action.exhaust` игнорирует повторные нажатия.

```flick
import Action
import Atom
import Ui exposing (plugin component, plugin ui)

component tickets (initial : Int) =
  let count = Atom.local initial
  let add = Action.exhaust (fun _ -> task { Atom.update count (+ 1) })
  ui {
    let n = Atom.value count
    button { on_click = add; disabled = false } (text "Tickets: \{n}")
  }
```

`deriving Url` генерирует функции, которые переводят адрес в значение `Page` и обратно. `deriving Form` проверяет текстовые поля формы по схеме записи.

Для `Form` и следующего примера с `server fn` добавьте `@flick-lang/effect-ts` в `package.json` и [настройте среду JS](../../reference/backends/#2-переключение-между-rt-и-effect).

```flick
# import Form
type Page = Home | Station String
  deriving Eq, Show, Schema, Url

type alias Booking = { passenger : String; stop : String }
  deriving Schema, Form
```

[Компоненты](../../reference/ui/#компоненты) · [Действия](../../reference/ui/#действия) · [Серверная отрисовка](../../reference/ui/#серверное-представление-при-открытии) · [Маршруты](../../reference/route/) · [Формы](../../reference/form/)

В пакете `rpc` плагин по объявлению `server fn` генерирует код клиента и сервера. В браузере достаточно вызвать `stops ()`. На сервере выражение `server stops` выбирает реализацию для `Server.handler`.

```flick
module App.Board exposing (stops, load)

import Server
import Rpc

stops : Unit ->{Server.Server} List String
server fn stops () = ["Oslo", "Voss"]

load : Unit ->{Async; Rpc.ClientError} List String
let load = stops
```

Для вызовов по имени используйте `Rpc`. В `HttpApi` можно описать маршруты, HTTP-методы и коды ответа, а затем получить спецификацию OpenAPI. Логи, трассировки и метрики помогают проследить, как сервис обрабатывает запросы.

[Серверные функции](../../reference/server-fn/) · [RPC](../../reference/rpc/) · [HTTP API](../../reference/http-api/) · [Наблюдаемость](../../reference/observability/)

## 26. Команды и тесты

Пакет `cli` собирает аргументы и флаги в запись. `Cli.run` разбирает командную строку и вызывает обработчик. Для этого примера на Node.js [подключите адаптер Effect](../../reference/cli-dsl/#запуск). Команда `flick run --target js --runtime effect -- --loud Oslo` выведет `OSLO`.

```flick
module App.Main exposing (main)
import App
import Cli
import Host
import Platform

board : Cli.Command {Host.Console} none
let board = cli "board" {
  flag loud : Bool
  arg stop : String
  handle fun { loud; stop } ->
    Platform.stdout_line (if loud then String.to_upper stop else stop)
}

main : Unit ->{Host.Environment, Host.Arguments, Host.Console, Async; AppError} Unit
let main () =
  try Cli.run board (Platform.args ()) with
  | Cli.CliError message -> App.fail message
```

При запуске этого примера в виртуальной машине пока возникает ошибка `expected a CLI multiplicity`. Используйте `--target js`, как в команде выше.

Добавьте `description "…"` для справки, `///` для описания флага и `subcommand board` для вложенной команды. У флага могут быть короткое имя и значение по умолчанию, например `flag times "n" : Int = 1`. Для фиксированного набора значений объявите тип вроде `type Mode = Local | Express` с `deriving Cli.Value`.

В файле из каталога тестов проекта объедините проверки в набор `suite`. Для каждой строки данных `test.each` создаёт отдельную проверку. Выражение `await label` возвращает значение фикстуры для текущего теста. Код в `before_each` выполняется перед каждым тестом, а в `after_each` — после него.

Запустите набор командой `flick test --target js --runtime effect`.

```flick
module App.BoardTest
import Test exposing (expect, to)

suite "board" {
  fixture label = "Oslo"

  test "uppercase" {
    expect (String.to_upper (await label)) |> to.equal "OSLO"
  }

  test.each [(" A ", "A"), (" B", "B")] "trim {0}" (raw, stop) {
    expect (String.trim raw) |> to.equal stop
  }
}
```

Блоки `before_all` и `after_all` выполняются по одному разу на весь набор. Объявление `fixture shared` создаёт общую фикстуру для набора. В `suite parallel` для этого нужна пометка `fixture shared concurrent`. Чтобы пропустить тест или запустить только выбранные тесты, добавьте [`.skip` или `.only`](../../reference/testing/#полные-имена-skip-и-only) к тесту или набору. Пометка [`timeout 500`](../../reference/testing/#таймауты) после имени задаёт предел времени в миллисекундах.

[Описание команды](../../reference/cli-dsl/#конструкции-блока) · [Запуск команды](../../reference/cli-dsl/#запуск) · [Утверждения](../../reference/testing/#утверждения) · [Фикстуры](../../reference/testing/#фикстуры) · [Хуки](../../reference/testing/#хуки) · [Табличные тесты](../../reference/testing/#случай-для-каждой-строки)

## 27. Проекты, REPL и отладка

Отдельное выражение можно выполнить без проекта. В REPL конструкция `let!` один раз вычисляет правую часть и связывает результат с именем. В файле `.fl` внутри эффектной функции для этого пишут `let seat = await (task { 4 })`.

```sh
flick repl --eval 'let! seat = task { 4 }' --eval 'seat + 1'
# 5 : Int
```

Выражение `echo code` выводит значение и место вызова в `stderr` и возвращает то же значение. Можно написать и `code |> echo`. Если выполнение дойдёт до `todo`, программа остановится. В обоих случаях компилятор выдаст предупреждение, а упаковать проект не удастся. В REPL [типизированная дыра `_`](../../reference/repl/#фразы-объявления-и-let) подскажет, какие значения подходят по типу.

```flick
platform : String -> String
let platform code =
  match echo code with
  | "OSL" -> "2"
  | _ -> todo "read the departures board"
```

В новом приложении файл `flick.toml` задаёт точку входа, зависимости и целевую платформу. Программу можно запустить на виртуальной машине или собрать для бэкенда, который поддерживает её импорты. Бэкенд JavaScript также может сгенерировать TypeScript. Перед сборкой для Go или WebAssembly сверьтесь с таблицей поддержки.

```sh
flick new timetable
cd timetable
flick install
flick check
flick fmt --check
flick test
flick run
```

[Создание проекта](../getting-started/#проект) · [Команды компилятора](../../reference/cli/#команды) · [REPL](../../reference/repl/#форма-let-только-для-repl) · [Диагностика](../../reference/errors/) · [Отладочные выражения](../../reference/syntax/#отладка) · [Редакторы](../../reference/editor/) · [Бэкенды](../../reference/backends/#матрица-поддержки-и-версий) · [Виртуальная машина](../../reference/vm/)
