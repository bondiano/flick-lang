---
title: "GADT"
source_hash: 9093488444fc885b
---

В обобщённом алгебраическом типе данных каждый конструктор сам говорит, какой
тип он строит. Тогда `match` узнаёт этот тип внутри ветви: вычислитель
возвращает ровно то, что описывает его вход, а бессмысленное выражение не
компилируется. Всё на этой странице работает на JavaScript и Go. Полные правила
описаны в разделе [Кинды и типы](../types/#gadt).

GADT полезны, когда:

1. Разные конструкторы одного типа данных нужно различать на уровне типов по
   состоянию или возможностям.
2. Тип результата функции или другого её аргумента (например, колбэка) зависит
   от того, какой конструктор передан на вход.
3. Контейнер должен скрыть значения разных типов вместе со свидетельством типа
   и безопасно восстановить их при разборе без приведений типов.

Обычные алгебраические типы проще и не требуют дополнительных сигнатур, поэтому
выбирайте их, когда все конструкторы строят один и тот же тип `T a`.

## Объявление

После `:` указывается тип результата конструктора:

```flick
type Expr a =
  | NatLit Int : Expr Int
  | BoolLit Bool : Expr Bool
  | Add (Expr Int) (Expr Int) : Expr Int
  | If (Expr Bool) (Expr a) (Expr a) : Expr a
```

`NatLit` строит `Expr Int`, `BoolLit` — `Expr Bool`, а `If` — тип своих двух
ветвей. Компилятор сверяет с этими типами каждое использование, поэтому сложение
булева значения с числом даёт `FLICK-T003` ещё до запуска:

```flick fail T003
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
bad : Expr Int
let bad = Add (NatLit 1) (BoolLit true)
```

## Уточнение типа в ветви

При сопоставлении с конструктором внутри ветви уточняется тип `a`, поэтому
тип результата функции зависит от типа входного значения:

```flick
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
eval : forall a. Expr a -> a
let rec eval e =
  match e with
  | NatLit n -> n
  | BoolLit b -> b
  | Add x y -> eval x + eval y
  | If c t f -> if eval c then eval t else eval f
```

В ветви `NatLit` тип `a` равен `Int`, поэтому `n` — результат типа `a`. В ветви
`BoolLit` тип `a` равен `Bool`. Редактор показывает такое значение как
`Int (= a)`. Выражение
`eval (If (BoolLit true) (Add (NatLit 1) (NatLit 2)) (NatLit 0))` равно `3`.

## Где нужна сигнатура

Уточнение типа в ветви доступно только при полной сигнатуре функции. У функции верхнего уровня она
есть всегда, а без неё `eval` даёт `FLICK-T004`. Это требование действует и тогда, когда ветви
не используют уточнения типов:

```flick
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
is_literal : Expr a -> Bool
let is_literal e =
  match e with
  | NatLit _ -> true
  | BoolLit _ -> true
  | Add _ _ -> false
  | If _ _ _ -> false
```

Другим локальным функциям сигнатура не нужна, а той, что сопоставляет значение
GADT, нужна: без неё тип значения в `match` неизвестен, и это `FLICK-T057`.

## Тип со структурой

Ветвь может узнать и тип, составленный из частей:

```flick
type Two a =
  | One Int : Two Int
  | Both (Two x) (Two y) : Two (x, y)

eval_two : forall a. Two a -> a
let rec eval_two t =
  match t with
  | One n -> n
  | Both l r -> (eval_two l, eval_two r)
```

В ветви `Both` тип `a` — это пара `(x, y)`, поэтому ветвь и возвращает пару.
Выражение `eval_two (Both (One 1) (One 2))` равно `(1, 2)`.

## Нет ветви для невозможного

Функции, которая принимает `Expr Int`, не нужна ветвь `BoolLit`:

```flick
# type Expr a =
#   | NatLit Int : Expr Int
#   | BoolLit Bool : Expr Bool
#   | Add (Expr Int) (Expr Int) : Expr Int
#   | If (Expr Bool) (Expr a) (Expr a) : Expr a
is_nat_literal : Expr Int -> Bool
let is_nat_literal e =
  match e with
  | NatLit _ -> true
  | Add _ _ -> false
  | If _ _ _ -> false
```

Ветвь `BoolLit` здесь даёт предупреждение `FLICK-T010`: она никогда не
выполнится. Ветвь `If` обязательна, потому что `If` может построить `Expr Int`, и
без неё `match` даёт `FLICK-T009`.

## Значения с общим типом

Проверка прослеживает переменную типа через все части сопоставляемого значения:

```flick
type Tagged a =
  | IsNat : Tagged Int
  | IsBool : Tagged Bool

agree : Tagged a -> Tagged a -> Bool
let agree x y =
  match (x, y) with
  | (IsNat, IsNat) -> true
  | (IsBool, IsBool) -> true
```

Если `x` равен `IsNat`, то `a` равен `Int`, и `y` не может быть `IsBool`. Смешанную
пару никто не построит, поэтому ветвь для неё не нужна, а написанная ветвь даёт
`FLICK-T010`. При сигнатуре `Tagged a -> Tagged b` типы могут различаться, и тот же
`match` даёт `FLICK-T009`. То же верно и для экзистенциального индекса, общего для
полей одного конструктора: `match` по `| Packed (Tagged x) (Tagged x) : Packed`
требует только `Packed IsNat IsNat` и `Packed IsBool IsBool`, а отдельные значения
`Packed` сохраняют независимые индексы.

## Свидетельство равенства типов

Конструктор может требовать, чтобы два типа совпадали:

```flick
type Equ a b =
  | Refl : Equ a a

coerce : Equ a b -> a -> b
let coerce eq =
  match eq with
  | Refl -> fun x -> x
```

Сопоставление с `Refl` говорит ветви, что `a` и `b` — один тип, поэтому вход уже
является результатом, и во время выполнения ничего не происходит. Объявлять такой
тип не обязательно: он есть в модуле ядра `TypeEq` как `TypeEq a b`, `Refl` и
[`TypeEq.cast`](../types/#gadt).

## Различение конструкторов

Допустим, модуль часовых поясов описывает зимнее и летнее время, а функция
перевода на летнее время должна принимать только стандартные (зимние) пояса. С
обычным вариантом все конструкторы строят один и тот же тип `PlainTimezone`,
поэтому функции приходится обрабатывать `PlainEdt` и `PlainCdt` во время
выполнения:

```flick
type PlainTimezone =
  | PlainEst
  | PlainEdt
  | PlainCst
  | PlainCdt

convert_plain : PlainTimezone -> Result String PlainTimezone
let convert_plain tz =
  match tz with
  | PlainEst -> Ok PlainEdt
  | PlainCst -> Ok PlainCdt
  | PlainEdt -> Err "already daylight"
  | PlainCdt -> Err "already daylight"
```

Обёртка во второй вариант вида `Daylight PlainTimezone | Standard PlainTimezone`
лишь переносит проблему: при разборе нужны вложенные `match`, а некорректные
значения вроде `Daylight PlainEst` по-прежнему проходят проверку типов.

Индексация `Timezone` пустыми типами-маркерами разделяет стандартные и летние
пояса на уровне типов, оставляя все конструкторы в одном типе данных:

```flick
type Standard
type Daylight

type Timezone a =
  | Est : Timezone Standard
  | Edt : Timezone Daylight
  | Cst : Timezone Standard
  | Cdt : Timezone Daylight

convert_to_daylight : Timezone Standard -> Timezone Daylight
let convert_to_daylight tz =
  match tz with
  | Est -> Edt
  | Cst -> Cdt
```

`convert_to_daylight` принимает только `Timezone Standard`, не требует ветвей
для `Edt` и `Cdt`, а передача `Edt` или возврат стандартного пояса отсекаются на
этапе компиляции с `FLICK-T003`:

```flick fail T003
# type Standard
# type Daylight
# type Timezone a =
#   | Est : Timezone Standard
#   | Edt : Timezone Daylight
#   | Cst : Timezone Standard
#   | Cdt : Timezone Daylight
bad_convert : Timezone Standard -> Timezone Daylight
let bad_convert tz =
  match tz with
  | Est -> Edt
  | Cst -> Cst
```

Если же функция должна принимать и стандартные, и летние пояса, обобщите индекс
в сигнатуре через `forall a.` (или оставьте `a` полиморфным в
`Timezone a -> Timezone Daylight`). Каждая ветвь уточняет `a` независимо, а
результат всех ветвей проверяется как `Timezone Daylight`:

```flick
# type Standard
# type Daylight
# type Timezone a =
#   | Est : Timezone Standard
#   | Edt : Timezone Daylight
#   | Cst : Timezone Standard
#   | Cdt : Timezone Daylight
to_daylight : forall a. Timezone a -> Timezone Daylight
let to_daylight tz =
  match tz with
  | Est -> Edt
  | Edt -> Edt
  | Cst -> Cdt
  | Cdt -> Cdt
```

Локальной функции, сопоставляющей все четыре конструктора, нужна такая же
полиморфная сигнатура перед `let`; без неё уточнение неизвестного типа
аргумента даёт `FLICK-T057`.

## Зависимость типа результата от входа

Конструктор GADT может выступать свидетельством типа, определяющим тип
результата функции. Здесь `Number a` связывает числовое значение с типом `a`,
который возвращает `add_numbers`:

```flick
type Number a =
  | IntNum Int : Number Int
  | FloatNum Float : Number Float

add_numbers : forall a. Number a -> Number a -> a
let add_numbers x y =
  match (x, y) with
  | (IntNum m, IntNum n) -> m + n
  | (FloatNum m, FloatNum n) -> m + n

sum_ints : Int
let sum_ints = add_numbers (IntNum 1) (IntNum 2)

sum_floats : Float
let sum_floats = add_numbers (FloatNum 1.0) (FloatNum 2.0)
```

Оба аргумента разделяют один параметр `a`, поэтому `sum_ints` имеет тип `Int`,
`sum_floats` — тип `Float`, смешанные пары недостижимы, а попытка сложить
`IntNum` с `FloatNum` даёт `FLICK-T003`:

```flick fail T003
# type Number a =
#   | IntNum Int : Number Int
#   | FloatNum Float : Number Float
# add_numbers : forall a. Number a -> Number a -> a
# let add_numbers x y =
#   match (x, y) with
#   | (IntNum m, IntNum n) -> m + n
#   | (FloatNum m, FloatNum n) -> m + n
mixed : Int
let mixed = add_numbers (IntNum 1) (FloatNum 2.0)
```

Тот же приём позволяет вызывающему коду самому выбрать поведение при отсутствии
элемента, не заставляя каждый вызов распаковывать `Option`. Тип
`IfNotFound item out` связывает тип элемента `item` с типом результата `out`:

```flick
type IfNotFound item out =
  | ReturnNone : IfNotFound item (Option item)
  | DefaultTo item : IfNotFound item item
  | FailWith err : IfNotFound item (Result err item)

flexible_find : (item -> Bool)^c -> IfNotFound item out -> List item -> out
let flexible_find pred on_missing xs =
  let found = List.find pred xs
  match on_missing with
  | ReturnNone -> found
  | DefaultTo fallback -> found orelse fallback
  | FailWith err ->
    match found with
    | Some x -> Ok x
    | None -> Err err

as_option : Option Int
let as_option = [1, 2, 3] |> flexible_find (fun n -> n > 10) ReturnNone

with_default : Int
let with_default = [1, 2, 3] |> flexible_find (fun n -> n > 10) (DefaultTo 0)

as_result : Result String Int
let as_result = [1, 2, 3] |> flexible_find (fun n -> n > 10) (FailWith "missing")
```

С `DefaultTo 0` функция сразу возвращает `Int`, с `ReturnNone` — `Option Int`, а
с `FailWith "missing"` — `Result String Int`, сохраняя одну общую реализацию.

## Скрытие и динамическое восстановление типов

Если переменная типа встречается в полях конструктора, но отсутствует в типе
после `:`, конструктор экзистенциально скрывает этот тип. Храня скрытое значение
в паре со свидетельством типа GADT, можно сложить разнородные данные в один
список и восстановить точный тип при сопоставлении с образцом:

```flick
type NumTy a =
  | IntTy : NumTy Int
  | FloatTy : NumTy Float

type AnyNum =
  | AnyNum (NumTy a) a : AnyNum

type AnyNumList =
  | AnyNumList (NumTy a) (List a) : AnyNumList

batches : List AnyNumList
let batches = [
  AnyNumList IntTy [1, 2, 3],
  AnyNumList FloatTy [1.0, 2.5, 3.5],
]

sum_batch : AnyNumList -> AnyNum
let sum_batch batch =
  match batch with
  | AnyNumList IntTy xs ->
    AnyNum IntTy (List.fold_left (fun acc x -> acc + x) 0 xs)
  | AnyNumList FloatTy xs ->
    AnyNum FloatTy (List.fold_left (fun acc x -> acc + x) 0.0 xs)

format_num : AnyNum -> String
let format_num num =
  match num with
  | AnyNum IntTy n -> show n
  | AnyNum FloatTy n -> show n

totals : List String
let totals = batches |> List.map sum_batch |> List.map format_num
```

В ветви `AnyNumList IntTy xs` образец `IntTy` уточняет скрытый тип элементов до
`Int`, поэтому `xs` имеет тип `List Int` и сворачивается от `0`. В ветви
`AnyNumList FloatTy xs` список `xs` имеет тип `List Float` и сворачивается от
`0.0`. `sum_batch` упаковывает сумму обратно вместе со свидетельством в
`AnyNum`, а `format_num` снова восстанавливает тип и формирует `["6", "7"]` без
небезопасных приведений.

## Практический пример: типизированные привязки к событиям

Внешние API часто мультиплексируют разные события и сигнатуры колбэков через
один метод вроде `stream.on(event, handler)` (см.
[Внешние функции](../ffi/)). Отдельная функция-обёртка на каждое событие
работает, но дублирует шаблонный код:

```flick
type Readable
type Writable
type Stream mode

untagged type Chunk =
  | Str String
  | Bytes (List Byte)

on_raw : Stream mode -> String -> (a ->{} Unit) ->{} Unit
foreign on_raw from "./stream.mjs" "on"
  arity 3
  this

on_pipe : (Stream Readable ->{} Unit) -> Stream Writable ->{} Unit
let on_pipe handler stream = on_raw stream "pipe" handler

on_end : (Unit ->{} Unit) -> Stream Readable ->{} Unit
let on_end handler stream = on_raw stream "end" handler

on_data : (Chunk ->{} Unit) -> Stream Readable ->{} Unit
let on_data handler stream = on_raw stream "data" handler
```

Двухпараметрический GADT `Event mode callback` связывает каждое событие сразу и
с режимом потока (`Readable` или `Writable`), и с точной сигнатурой обработчика,
сводя публичный интерфейс к одной функции `on`:

```flick
type Readable
type Writable
type Stream mode

untagged type Chunk =
  | Str String
  | Bytes (List Byte)

type Event mode callback =
  | Pipe : Event Writable (Stream Readable ->{} Unit)
  | End : Event Readable (Unit ->{} Unit)
  | Data : Event Readable (Chunk ->{} Unit)

on_raw : Stream mode -> String -> (a ->{} Unit) ->{} Unit
foreign on_raw from "./stream.mjs" "on"
  arity 3
  this

pipe_to : Stream Writable -> Stream Readable ->{} Unit
foreign pipe_to from "./stream.mjs" "pipeTo"
  arity 2

on : forall mode callback. Event mode callback -> callback -> Stream mode ->{} Unit
let on ev handler stream =
  match ev with
  | Pipe -> on_raw stream "pipe" handler
  | End -> on_raw stream "end" handler
  | Data -> on_raw stream "data" handler

chunk_text : Chunk -> String
let chunk_text chunk =
  match chunk with
  | Str text -> text
  | Bytes bytes -> show (List.length bytes) ++ " bytes"

connect : (String ->{} Unit) -> Stream Readable -> Stream Writable ->{} Unit
let connect log reader writer =
  writer |> on Pipe (fun src -> src |> on End (fun () -> log "ended"))
  reader |> on Data (fun chunk -> log (chunk_text chunk))
  reader |> pipe_to writer
```

Конструктор `Pipe` требует `Stream Writable` и типизирует `src` внутри колбэка
как `Stream Readable`, поэтому `src |> on End …` проходит проверку без
дополнительных аннотаций. Подписка `Stream Writable` на `Data` (или передача
колбэка с неподходящим типом параметра) отвергается при компиляции с
`FLICK-T003`:

```flick fail T003
# type Readable
# type Writable
# type Stream mode
# untagged type Chunk =
#   | Str String
#   | Bytes (List Byte)
# type Event mode callback =
#   | Pipe : Event Writable (Stream Readable ->{} Unit)
#   | End : Event Readable (Unit ->{} Unit)
#   | Data : Event Readable (Chunk ->{} Unit)
# on_raw : Stream mode -> String -> (a ->{} Unit) ->{} Unit
# foreign on_raw from "./stream.mjs" "on"
#   arity 3
#   this
# on : forall mode callback. Event mode callback -> callback -> Stream mode ->{} Unit
# let on ev handler stream =
#   match ev with
#   | Pipe -> on_raw stream "pipe" handler
#   | End -> on_raw stream "end" handler
#   | Data -> on_raw stream "data" handler
wrong_stream : Stream Writable ->{} Unit
let wrong_stream writer = writer |> on Data (fun _ -> ())
```

## Равенство типов

Выражения строк сравниваются по смыслу во всём типе, в том числе внутри
инвариантных контейнеров. Перестановка сервисов, повтор одного сервиса или
другая расстановка скобок в объединении сохраняют тип.

```flick
service Log =
  line : String ->{} Unit

service Clock =
  now : Unit ->{} Int

same : Ref (Eff {Log, Clock} none Unit) -> Ref (Eff {Clock, Log} none Unit)
let same cell = cell
```

У ссылки по-прежнему один тип содержимого. Равенство не разрешает расширять
строку требований или ошибок вычисления, хранимого в ссылке:

```flick fail T003
# service Log =
#   line : String ->{} Unit
# service Clock =
#   now : Unit ->{} Int
widen : Ref (Eff {Log} none Unit) -> Ref (Eff {Log, Clock} none Unit)
let widen cell = cell
```

Это же различие действует в аргументах номинальных типов и полях записей. Равенство типов сохраняет идентичности сервисов и их
аргументы типов, чистые и эффектные стадии, регионы и foreign-контракты.
Разные номинальные объявления от этого не становятся взаимозаменяемыми.
См. [кинды и типы](../types/) и
[эффекты](../effects/).

При унификации в ветви GADT также используется равенство типов: другая
запись той же строки не делает ветвь невозможной. Паттерны также могут
[уточнять индексы строк сервисов, ошибок и захватов](#индексы-строк).
Идентичности регионов остаются жёсткими.

Это общие правила языка для JS и Go. Бэкенд получает проверенную программу;
выбор представления в выходном коде не задаёт другое равенство типов.

## Индексы строк

Результат конструктора может фиксировать или связывать индексы киндов
`ServiceRow`, `ErrorRow` и `CaptureRow`. Тело ветви `match` проверяется
под этими равенствами. Функции по-прежнему нужна полная сигнатура.

```flick
service Db =
  get : Int ->{} Int

type Cmd (r : ServiceRow) a =
  | Value a : Cmd none a
  | Read Int : Cmd {Db} Int

run : Cmd r a ->{r} a
let run command =
  match command with
  | Value value -> value
  | Read key -> Db.get key
```

Равенство в ветви `Read` разрешает `Db`. Оно сохраняет эффектную стадию:
даже вызов с опустевшей строкой требований остаётся эффектным вызовом.
Уточнение не делает ту же реализацию чистой функцией.

```flick fail E001
# service Db =
#   get : Int ->{} Int
# type Cmd (r : ServiceRow) =
#   | Read Int : Cmd {Db}
pure : Cmd r -> Int
let pure command =
  match command with
  | Read key -> Db.get key
```

У равенства может быть несколько остаточных строк. Здесь `s` может быть
пустой или содержать `Db`; ветвь доказывает, что любая допустимая `s`
включается в `{Db}`. Она не выбирает пустой остаток.

```flick
# service Db =
#   get : Int ->{} Int
type Packed (r : ServiceRow) =
  | Packed (Eff s none Int) : Packed {Db | s}

unpack : Packed {Db} ->{Db} Int
let unpack packed =
  match packed with
  | Packed work -> await work
```

Проверка полноты сохраняет эти равенства при проверке остальных частей
кортежа. Здесь первая часть доказывает, что `r` содержит `Db`, поэтому во
второй части не может встретиться `Empty`:

```flick
# service Db =
#   get : Int ->{} Int
type Includes (r : ServiceRow) (s : ServiceRow) =
  | Includes : Includes r {Db | r}

type RowCmd (r : ServiceRow) =
  | Empty : RowCmd none
  | WithDb Int : RowCmd {Db}

read_value : (Includes r r, RowCmd r) -> Int
let read_value pair =
  match pair with
  | (Includes, WithDb value) -> value
```

Скрытые остаточные строки разных вхождений конструктора остаются
независимыми. Части значения связывают только их общие внешние индексы.

То же рассуждение действует для строк ошибок. Локальные обработчики
снимают покрываемые ими требования до проверки внешней сигнатуры.
Равенства остаются внутри ветви, в том числе при проверках, отложенных
до конца объявления. Аргументы сервисов и ошибок остаются инвариантными:
наличие `Store String` в строке не разрешает `Store Int`.

Индексы захватов могут связывать допустимые захваты значений:

```flick
type Share (c : CaptureRow) (d : CaptureRow) =
  | Share : Share c c

share : Share c d -> (Unit -> Int)^c -> (Unit -> Int)^d
let share proof callback =
  match proof with
  | Share -> callback
```

Это не отождествляет разные регионы. Параметры кинда `Region` и параметры
строк записей по-прежнему передаются переменными; паттерны не выводят
новую идентичность региона. Уточнение также сохраняет действующие правила
для обработчиков, foreign-вызовов и изменяемых ссылок.

Это общие правила для JS и Go. Остальные ограничения уточняющих ветвей
— [равенство типов](#равенство-типов) и [ограничения](#ограничения) ниже.

## Ограничения

- Уточнение типа доступно только в ветви `match`. В образце `let`, образце параметра и альтернативе
  or-образца оно недоступно; в этих случаях возникает `FLICK-T058`.
- Паттерны не отождествляют разные регионы (`FLICK-T058`).
  [Индексы строк сервисов, ошибок и захватов](#индексы-строк) могут уточняться.
- В файле `.d.ts` конструктор, результат которого фиксирует параметр закрытым
  типом, как `NatLit Int : Expr Int`, — вариант только тех экземпляров, что
  допускают этот тип: `Expr<boolean>` не является `Expr<number>`, а `switch` по
  `_tag` значения `Expr<number>` исчерпывающий без `BoolLit`. Индекс с
  переменной типа, как `If … : Expr a`, индекс строки и тип без формы в
  TypeScript не проверяются, а скрытый конструктором тип — `unknown`. В месте
  вызова TypeScript выводит `number` для `eval$(NatLit(1))`. Внутри обобщённой
  функции проверка тега сужает значение и его поля, но параметр остаётся
  обобщённым, поэтому ветвь приводит свой результат. `Int` и `Float` оба
  `number`, так что `Expr<number>` допускает и вариант, фиксирующий `Float`, а
  равенство вроде `Refl : Equ a a` не выражается.
- Lean доказывает правила индексов строк на примерах
  (`formal/Formal/GadtRowExamples.lean`): принадлежность из поглощения,
  включение для любого остатка, исключение вычитанием, перенос равенства
  захватов и то, что выбор пустого остатка потерял бы решение. Общего
  доказательства корректности параметризованных индексов строк нет, и примеры
  не подтверждают алгоритм анализатора, который тесты сравнивают с эталонной
  моделью (`docs/formal/gadt-rows.md`).
