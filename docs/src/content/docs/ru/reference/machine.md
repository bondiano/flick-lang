---
title: "Конечные автоматы"
source_hash: "bf7beb5f23393e6f"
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
| `observe` | запись из `phase` и полей `data` |
| `step : State -> Event -> Decision State Command Reason` | решение по событию |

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

## Чего в блоке нет

Состояния плоские: нет вложенных состояний, работы при входе и выходе, таймеров
и событий, которые правило посылает само себе. В песочнице пакета нет.
