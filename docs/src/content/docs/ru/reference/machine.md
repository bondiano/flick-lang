---
title: "Конечные автоматы"
source_hash: "45298615be3a0502"
---

Блок `machine` объявляет состояния, события, на которые они отвечают, и по
одному правилу на каждую допустимую пару. Из него получаются обычные типы и
чистые функции: `step` говорит, к чему ведёт событие и какую работу оно
требует, но сам ничего не выполняет.

Пакет подключается отдельно. Объявите `machine` в
[манифесте](../project/#зависимости-flick) рядом с `std`, с той же версией, и
импортируйте слово блока. В выпусках до 0.5.0 включительно его нет.

```flick
module App.Door exposing (Command(..), Event(..), Phase(..), Reason(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Door {
  data { opened : Int }
  initial Closed { opened = 0 }
  state Closed | Open
  terminal Broken String

  event Push | Hit { force : Int } | Lock
  command Ring | Log Int
  reason Stuck

  on Closed + Push when data.opened < 1000
    -> Open { opened = data.opened + 1 } emit Ring emit Log (data.opened + 1)
  on Open + Push -> Closed
  on Closed + Lock -> stay
  on Open + Lock -> reject Stuck
  on Closed + Hit { force } when force > 3 -> Broken "hit \{show force}"
  otherwise reject
}
```

## Предложения блока

Предложение начинается со своего слова, первого в строке. Порядок свободный.

| Предложение | Значение |
| - | - |
| `data { … }` | поля, общие для всех состояний; выражение читает их как `data.opened` |
| `initial Closed { … }` | начальное состояние и значение каждого поля `data` |
| `state A \| B Int` | состояния с правилами; каждое — конструктор, который может хранить значения |
| `terminal C` | состояния, из которых нет выхода |
| `event A \| B { … }` | о чём может попросить вызывающий код |
| `command A \| B Int` | работа, которую требует правило |
| `completion A = X \| Y` | результаты команды `A` |
| `reason A` | почему правило отказывает |
| `on состояние + событие …` | правило |
| `otherwise reject` | обязательно: отказ для пары без правила |
| `publish model` | другой пакет может [прочитать правила](#чтение-правил) |

Обязательны `state`, `event`, `initial` и `otherwise reject`.

## Правила

Состояние и событие решает одно правило. Второе для той же пары — ошибка, даже
с другим условием: возьмите `if` в выражениях или заведите ещё одно состояние.
По обе стороны от `+` стоят образцы, поэтому правило может назвать нужные ему
значения.

После `->` стоит одно из трёх:

| Исход | Следующее состояние |
| - | - |
| `Open { opened = 1 }` | другое состояние; пропущенное поле сохраняет значение |
| `stay` или `stay { opened = 1 }` | то же состояние |
| `reject Stuck` | никакое, по этой причине |

Каждый `emit` добавляет команду, порядок сохраняется. Условия и значения —
выражения Flick, они проверяются на своём месте. Выражение с эффектом даёт
`FLICK-E001`, как в любой чистой функции.

`Int` на границах переполняется по кругу. Сравнивайте до сложения:
`count <= 4 - data.bytes` отклоняет наибольший `Int`, а
`data.bytes + count <= 4` его принимает.

## Что даёт блок

| Имя | Что это |
| - | - |
| `Phase` | состояния вместе с конечными |
| `Event`, `Command`, `Reason` | конструкторы своих предложений; без предложения — `Never` |
| `State` | состояние с данными |
| `initial : State` | откуда автомат начинает |
| `View` | запись из `phase` и полей `data` |
| `observe : State -> View` | что видно в состоянии снаружи |
| `step : State -> Event -> Decision State Command Reason` | решение по событию |
| `model` | автомат [как значение](#автомат-как-значение) |
| `Path`, `paths` | [запросы](#пути) из одного состояния в другое; если ни одно правило не принимает событие, их нет |

Открывайте `State` без `(..)`, как выше. Тогда другой модуль не создаст
состояние, к которому не ведут правила, а прочитает его через `observe`.

`step` возвращает `Machine.Decision`:

```flick
type Decision state command reason =
  | Accepted state (List command)
  | Rejected (Refusal reason)

type Refusal reason = Unhandled | GuardFailed | Terminal | Denied reason
```

`Accepted` предлагает следующее состояние. Оно вступает в силу, когда программа
его сохранит. После `Rejected` у вызывающего кода остаётся прежнее состояние и
нет команд для выполнения.

| Отказ | Когда |
| - | - |
| `Terminal` | состояние конечное |
| `Unhandled` | для пары нет правила |
| `GuardFailed` | условие правила ложно |
| `Denied reason` | правило говорит `reject reason` |

## Автомат как значение

Код, который знает свой автомат, вызывает его `step`. Код для любого автомата
принимает `Machine.Model`, и `model` — такое значение для блока:

```flick
module App.Lamp exposing (Task(..), in_app, toggled)

import Machine exposing (Decision(..), plugin machine)

machine Lamp {
  initial Off
  state Off | On
  event Toggle
  command Light Bool

  on Off + Toggle -> On emit Light true
  on On + Toggle -> Off emit Light false
  otherwise reject
}

/// Состояние после `event` или прежнее: для любого автомата.
sent : Machine.Model state event command reason view -> event -> state -> state
let sent machine event state =
  match Machine.step machine state event with
  | Accepted next _ -> next
  | Rejected _ -> state

toggled : View
let toggled = Machine.observe model (sent model Toggle (Machine.initial model))

/// Работа программы, в которой есть лампа.
type Task = Lit Command

let in_app = model |> Machine.map_command Lit |> Machine.map_view .phase
```

`map_command` превращает команды части в варианты команд всей программы.
`map_view` показывает в состоянии меньше, но решения по-прежнему читают его
целиком. `Machine.make` собирает модель из функций, написанных вручную.
Инструменты проверки читают правила блока, поэтому о такой модели они ничего не
знают.

## Выполнение команд

`step` не требует сервисов, и это видно по типу. Код, который выполняет работу,
называет нужные ему сервисы, поэтому видно, где начинаются эффекты:

```flick
module App.Kept exposing (Journal, apply)

import Machine exposing (Decision(..))

service Journal =
  keep : view -> List command -> Unit

/// Принимает решение и сохраняет ход. Отвергнутое событие не сохраняется.
apply :
  Machine.Model state event command reason view -> state -> event ->{Journal} state
let apply machine state event =
  match Machine.step machine state event with
  | Accepted next commands ->
    Journal.keep (Machine.observe machine next) commands
    next
  | Rejected _ -> state
```

Без `{Journal}` в типе `apply` даёт `FLICK-E001`. Команды идут в том порядке, в
каком они записаны в правиле. Если журнал — это база данных, он сохраняет
состояние и команды одной транзакцией, а выполняет их после неё, и сбой между
этими шагами ничего не теряет.

## Пути

В `paths` есть запрос для каждого правила, которое принимает событие. Имя
запроса складывается из состояния и события, а тип говорит, куда он ведёт. Если
имена совпали бы, как у `Foo + BarBaz` и `FooBar + Baz`, запросы называются
`foo__bar_baz` и `foo_bar__baz`.
`Machine.then_` соединяет только стыкующиеся запросы:

```flick
module App.Upload exposing (publication, walked)

import Machine exposing (Walk(..), plugin machine)

machine Upload {
  data { bytes : Int }
  initial Writing { bytes = 0 }
  state Writing | Sealed
  terminal Published
  event Append { count : Int } | Seal | Publish

  on Writing + Append { count } when count > 0 && count <= 4 - data.bytes
    -> stay { bytes = data.bytes + count }
  on Writing + Seal when data.bytes > 0 -> Sealed
  on Sealed + Publish -> Published
  otherwise reject
}

publication : Int -> Path "Writing" "Published"
let publication count =
  paths.writing_append { count }
  |> Machine.then_ _ paths.writing_seal
  |> Machine.then_ _ paths.sealed_publish

walked : Int -> String
let walked count =
  match Machine.walk model (publication count) initial with
  | Reached state _ -> "published \{show (observe state).bytes} bytes"
  | Stopped state _ _ -> "stopped at \{show (observe state).bytes} bytes"
  | Elsewhere -> "not in Writing"
```

`Machine.then_ paths.sealed_publish paths.writing_seal` не компилируется:
`"Writing"` — не `"Published"`.

Путь — это план, состояния в нём нет. Тип говорит, куда он приведёт, если все
условия выполнятся, а проверяет это `walk`:

| `Machine.walk` возвращает | Когда |
| - | - |
| `Reached state commands` | автомат принял все события |
| `Stopped state commands refusal` | одно он отклонил: состояние в этот момент и команды, запрошенные до него |
| `Elsewhere` | путь начинается не с этого состояния |

`walk` не выполняет команд. Результатов команд в `paths` нет, поэтому путь не
пройдёт через состояние, которое такого результата ждёт.

## Результаты команд

Событие — просьба, прислать её может кто угодно. Что команда выполнена, говорит
код, который её выполнял. `completion` объявляет такие результаты отдельным
типом `Completion`, и принимает его только `complete`:

```flick
module App.Saving exposing (Command(..), Event(..), Phase(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Saving {
  initial Editing
  state Editing | Writing
  terminal Saved
  event Save
  command Write
  completion Write = Written | Failed

  on Editing + Save -> Writing emit Write
  on Writing + Written -> Saved
  on Writing + Failed -> Editing
  otherwise reject
}
```

Этот модуль не открывает ни `Completion`, ни `complete`, поэтому другим доступен
только `step`: события «записано» нет. Держите код, который выполняет команды,
в том же модуле или откройте эти два имени для него.

## Чтение правил

`flick inspect App.Upload --emit machine` печатает то, что компилятор прочитал
об автомате: состояния, события и для каждого правила условия, новые данные и
команды. Этим описанием пользуются инструменты, которые рисуют или проверяют
автомат, поэтому исходный код они сами не разбирают.

| Поле | Что в нём |
| - | - |
| `graph` | состояния, события и переход для каждого правила |
| `model` | правила целиком |
| `digest` | хеш автомата и всего кода, который он вызывает. Меняется, когда правило может решить иначе, и не меняется от комментария или переноса строк |
| `semantics` | версия смысла `model` |
| `unsupported` | первый код, который описание не может выразить, и его место |

Условие может вызвать функцию проекта: в описании будет то, что она вычисляет.
Для некоторого кода описания нет: это рекурсивная функция, функция класса
(например, `show`), внешняя функция и построенные на них функции библиотеки
(например, `List.any`). Автомат при этом работает как обычно, а инструмент
сообщает, что правило неизвестно, и не считает его верным. Если код вызывает
внешнюю функцию, `digest` отсутствует.

В [интерфейсе](../iface/) пакета есть граф и `digest`. Команда, результат или
причина отказа, которую модуль не открывает, стоит там без имени, как `_1`.
Сами правила остаются в пакете, потому что по ним виден код условий. Чтобы их
могли прочитать другие пакеты, напишите в блоке `publish model`:

```flick
module Shop.Door exposing (Event(..), Phase(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Door {
  initial Closed
  state Closed | Open
  event Push

  on Closed + Push -> Open
  on Open + Push -> Closed
  otherwise reject
  publish model
}
```

## В редакторе

Внутри блока автодополнение предлагает его предложения, а в правиле — те
состояния, события, команды и причины, которые могут стоять на этом месте.
После `data.` оно предлагает поля. Подсказка на состоянии показывает его правила
и куда они ведут, а на событии — состояния, у которых есть для него правило.

## Чего в блоке нет

Состояния плоские: нет вложенных состояний, работы при входе и выходе, таймеров
и событий, которые правило посылает само себе. В песочнице пакета нет.
