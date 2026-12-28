---
title: Зачем Flick
description: Что гарантирует Flick, где эти гарантии заканчиваются и кому язык пока не подходит.
source_hash: "c3add166f06a964d"
---

Flick — один язык для всего приложения: браузера, сервера и командной строки. Его
главная идея умещается в одной сигнатуре:

```flick
# opaque type alias UserId = String
# type alias User = { id : UserId; name : String }
# type alias UserView = { id : UserId; title : String }
# to_view : User -> UserView
# let to_view user = { id = user.id; title = String.trim user.name }
#
type error NotFound = NotFound UserId

service Users =
  get : UserId ->{; NotFound} User

service Log =
  info : String ->{} Unit

load_view : UserId ->{Users, Log; NotFound} UserView
let load_view id =
  let user = Users.get id
  let view = to_view user
  Log.info "Loaded \{view.title}"
  view
```

Прочитайте `load_view` слева направо. Функция принимает `UserId`, использует
сервисы `Users` и `Log`, может завершиться ошибкой `NotFound`, а при успехе
возвращает `UserView`. Компилятор проверяет, что реализация функции соответствует
её сигнатуре. Если функция вызовет сервис, не указанный в сигнатуре, программа
не скомпилируется.

## За чем следит компилятор

- **Чистота функций проверяется.** `a -> b` — чистая функция; эффектный вызов
  внутри неё даёт ошибку `FLICK-E001`.
- **Сервисы и типизированные ошибки названы.** Если в сигнатуре пропущен
  нужный сервис или необработанная типизированная ошибка, компилятор
  сообщает `FLICK-E002` и предлагает дополнить сигнатуру.
- **Ошибки обрабатываются.** `try … with` убирает `NotFound`, только если
  обработчики покрывают все её значения. Иначе ошибка остаётся в сигнатуре
  вызывающей функции.
- **У каждой экспортированной функции есть сигнатура.** Если не указать её у
  экспортированной функции или точки входа, компилятор выдаст `FLICK-T004` и
  предложит выведенный тип. Приватные функции верхнего уровня и локальные
  функции обходятся без сигнатуры, потому что снаружи модуля их не видно (а
  через `[lint] require-signatures = "all"` можно потребовать сигнатуры для
  всех функций).
- **Каждый `match` обрабатывает все варианты.** Необработанный вариант — `FLICK-T009`.
- **Ресурсы нельзя использовать после закрытия области.** При выходе из
  `scope { … }` открытые в нём ресурсы освобождаются, и компилятор не даст
  сохранить доступ к ним за пределами этой области.

Замыкание ниже попытается прочитать файл уже после того, как область владения
закроет его. Компилятор отвергает такой код с ошибкой `FLICK-G002`.

```flick fail G002
# import File exposing (Path, FileSystem, OpenError, ReadError)
#
read_later : Path ->{Async, FileSystem; OpenError} (Unit ->{Async, FileSystem; ReadError} String)
let read_later path =
  scope {
    let file = File.open_scoped path
    fun () -> File.read_all file
  }
```

Полные правила — в разделах [Эффекты и ошибки](../../reference/effects/),
[Сервисы, слои и хост](../../reference/services/) и [Регионы и захваты](../../reference/regions/).

## Ограничения

- **Дефекты остаются вне сигнатуры.** Чистая функция всё равно может упасть с
  дефектом или не завершиться. Эффектную функцию ещё могут прервать.
- **`foreign` принимается на веру.** Компилятор верит сигнатуре внешней привязки.
  `flick ffi check` сверяет её только с `.d.ts` пакета.
- **Пустая строка не изолирует.** Стандартная библиотека выносит консоль,
  часы, случайные числа, окружение, аргументы и дочерние процессы в сервисы
  `Host`, но привязка `foreign` и `Host.raw_*` обращаются к хосту, что бы ни
  было указано в строке (см.
  [чего не обещает пустая строка](../../reference/services/#чего-не-обещает-пустая-строка)).
- **Доказательства покрывают ядро, а не весь компилятор.** Базовое исчисление
  доказано в Lean при оговорённых гипотезах, а известные расхождения с
  реализацией проверки типов зафиксированы в
  [`formal/`](https://github.com/bondiano/flick-lang/tree/main/formal).

## Эффектный код читается как обычный

Чтобы писать на Flick, не нужно знать, что такое монада. Вызов сервиса — прямой
вызов, `let` связывает его результат, а строки выполняются сверху вниз.
В `load_view` выше нет `yield`, `flatMap` и `pipe`.

Значения и типизированные ошибки работают вместе. Здесь `?` извлекает успешное
значение `Result` или поднимает его ошибку, а `catch` превращает эту ошибку в
сообщение. Сигнатура `sum` называет возможную ошибку; `sum_text` обрабатывает её,
поэтому строка ошибок у неё пуста.

```flick
type error InvalidNumber = InvalidNumber String

parse_number : String -> Result InvalidNumber Float
let parse_number text =
  match String.to_number text with
  | Some number -> Ok number
  | None -> Err (InvalidNumber text)

sum : String -> String ->{; InvalidNumber} Float
let sum left right = (parse_number left)? + (parse_number right)?

sum_text : String -> String ->{} String
let sum_text left right =
  show (sum left right) catch
  | InvalidNumber text -> "Not a number: \{text}"
```

Используйте `result { … }`, если вызывающая функция должна получить значение
`Ok` или `Err` вместо поднятой ошибки. Для `Option` оператор `orelse`
вычисляет запасное значение только при `None`.

Параллельность задана явно. `task` создаёт задачу, не запуская её;
`parallel` выполняет обе параллельно и возвращает их результаты.
В сигнатуре функции по-прежнему видны нужные сервисы и типизированные ошибки.

```flick
# opaque type alias UserId = String
# type alias UserView = { id : UserId; title : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} UserView
# service Log =
#   info : String ->{} Unit
# load_view : UserId ->{Users, Log; NotFound} UserView
# let load_view id =
#   let view = Users.get id
#   Log.info "Loaded \{view.title}"
#   view
#
load_two : UserId -> UserId ->{Users, Log; NotFound} (UserView, UserView)
let load_two first_id second_id =
  let first = task { load_view first_id }
  let second = task { load_view second_id }
  parallel first second
```

Через сервисы зависимости можно подменять, не меняя функцию. `greeting`
обращается к часам обычным вызовом; `provide` задаёт фиксированное время для
детерминированной проверки. Зависимость от сервиса закрыта внутри блока,
поэтому у `check_greeting` пустая строка сервисов.

```flick
service Clock =
  hour : Unit ->{} Int

greeting : Unit ->{Clock} String
let greeting () =
  if Clock.hour () < 12 then "Good morning" else "Good afternoon"

check_greeting : Unit ->{} Bool
let check_greeting () =
  let clock = Layer.succeed Clock { hour = fun () -> 9 }
  provide clock { greeting () == "Good morning" }
```

Локальные изменения не требуют рантайма. Эта функция использует `let mut` и
`while`, но остаётся чистой: она меняет только собственные переменные.

```flick
digits : Int -> Int
let digits number =
  let mut left = number
  let mut count = 1
  while left >= 10 do {
    left = left / 10
    count = count + 1
  }
  count
```

Циклы поддерживают `break`, `continue` и метки для вложенных циклов.
Та же структура блоков управляет ресурсами: `scope { … }` задаёт их время
жизни, а `defer { … }` регистрирует очистку, которая выполнится при выходе из
области. См. [эффекты и ошибки](../../reference/effects/),
[сервисы](../../reference/services/) и [ресурсы](../../reference/resources/).

## Один язык на всё приложение

Одни и те же модули собираются под две целевые платформы. JavaScript даёт
ES-модули для браузера и Node: представления `ui` выводит DOM-хост, а эффекты
работают на собственном небольшом рантайме Flick. Потоки, командная строка и
часть HTTP и RPC пока работают на [Effect](https://effect.website/) через
пакет-адаптер (см. [рантайм](../../reference/runtime/)). Go даёт один
исполняемый файл, которому не нужен Node. Команда `just language` сравнивает
поведение обеих сборок в CI.

Чистый код пишется один раз и используется на обеих платформах. В
[примере Conduit](https://github.com/bondiano/flick-lang/tree/main/examples/conduit)
Go-сервер на PostgreSQL и браузерный клиент зависят от одного пакета с контрактом
API. Несуществующий маршрут — ошибка компиляции с обеих сторон, а блоки `sql`
сверяются с миграциями, а не с живой базой.

Есть ограничения. `ui` работает только на JavaScript, а часть стандартной
библиотеки пока не компилируется в Go. Компилятор сообщает об этом кодом
`FLICK-P012` при сборке, а не во время работы.

## Библиотеки платформы вместо переписывания

Flick не нужна своя копия каждой библиотеки. Объявление `foreign` привязывает
функцию JavaScript к сигнатуре Flick, а `flick ffi import <package>` генерирует
большинство таких объявлений по `.d.ts` пакета и выдаёт отчёт по каждому
экспорту. В обратную сторону `flick build --declarations` создаёт объявления
TypeScript для модулей Flick. Для Go привязки пока пишут вручную. Подробнее — в
разделе [Внешние функции](../../reference/ffi/).

## Код, который писали не вы

Код мог написать коллега или модель, либо он пришёл из библиотеки.
Зависимости и типизированные ошибки видны в сигнатуре ещё до чтения тела
функции. Нарушения контракта отлавливаются при компиляции. У каждого сообщения
есть код: `flick explain <code>` объясняет его, а `--diagnostics json` выводит
диагностические события для инструментов, по одному на строку.

По объёму исходный код сопоставим с тем же приложением на Go и React.
[`tools/tokens`](https://github.com/bondiano/flick-lang/blob/main/tools/tokens/index.mjs)
сравнивает число токенов в `examples/conduit` и эталонном приложении RealWorld:
команда `node tools/tokens/index.mjs` воспроизводит подсчёт. По токенизатору GPT
`o200k_base` они примерно равны: 29 979 токенов против 29 778 на 18.11.2026,
отношение 1,01. По токенизатору Claude отношение было 0,93 на 05.11.2026;
инструмент считает и его, если задан `ANTHROPIC_API_KEY`. Замер сделан на одном
приложении, поэтому воспринимайте эти цифры как грубую оценку.

## Кому Flick пока не подходит

- **Проектам, которым нужен стабильный язык.** Версия Flick — 0.1, и до 1.0
  минорный релиз может сломать программы.
- **Командам, которым нужна большая экосистема.** Помимо стандартной библиотеки
  пакетов на Flick мало.
- **Страницы с жёстким лимитом JavaScript.** Измеряйте размер программы вместе с рантаймом через `just bundle-size`.
- **Другим платформам.** [Нативная ВМ](../../reference/vm/#нативные-окна) умеет
  открыть окно, прочитать ввод и залить кадр цветом. Набора виджетов для
  настольных приложений и поддержки мобильных платформ пока нет. Сборка в
  WebAssembly запланирована, но в `main` её ещё нет.
- **Командам, которые уже продуктивно работают с TypeScript и Effect.** В
  JavaScript Flick по умолчанию работает на своём рантайме, а через адаптер
  (`[target.js] runtime = "effect"`) — на том же Effect. В таком режиме переход
  сводится к выбору исходного языка, а не среды выполнения. В разделе
  [Покрытие Effect](../../reference/runtime/#покрытие-effect) перечислено, какие
  возможности Effect доступны из Flick.

## Дальше

В разделе [Начало работы](../getting-started/) показаны установка компилятора и
запуск первой программы, а [справочник](../../reference/types/) описывает язык
целиком.
