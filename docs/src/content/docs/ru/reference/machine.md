---
title: "Конечные автоматы"
source_hash: "3bc1615d1fc9a673"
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
| `state A \| B Int` | состояния с правилами; каждое — конструктор, который может хранить значения или [другие состояния](#вложенные-состояния) |
| `terminal C` | состояния, из которых нет выхода |
| `event A \| B { … }` | о чём может попросить вызывающий код |
| `command A \| B Int` | работа, которую требует правило |
| `completion A = X \| Y` | результаты команды `A` |
| `reason A` | почему правило отказывает |
| `on состояние + событие …` | правило |
| `internal A`, `limits { … }` | [события, которые автомат посылает себе](#события-которые-автомат-посылает-себе), и сколько их может быть |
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
| `chart` | правила по одному, для [`explain`](#почему-такое-решение); другой модуль не может их вызвать |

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

## Вложенные состояния

Если несколько состояний одинаково отвечают на какие-то события, их можно
поместить внутрь одного состояния, у которого есть правила для этих событий:

```flick
module App.Player exposing (Event(..), On(..), Phase(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Player {
  initial Off
  event Power | Press | Eject
  command Spin | Halt
  reason Busy

  state Off | On {
    initial Paused
    state Paused
    state Playing {
      entry emit Spin
      exit emit Halt
    }
    on Power -> Off
    on Paused + Press -> Playing
    on Playing + Press -> Paused
    on Playing + Eject -> reject Busy
  }
  on Off + Power -> On
  otherwise reject
}
```

Здесь `Phase` — это `Off | On On`, а тип `On` — `Paused | Playing`, поэтому
`On Playing` — состояние автомата. Имена состояний не повторяются на любой
глубине, поэтому в правиле путь не нужен.

| В блоке | Значение |
| - | - |
| `state On { … }` | состояние с вложенными. В скобках могут стоять `initial`, `state`, `on`, `entry` и `exit` |
| `initial Paused` в скобках | в какое состояние автомат попадает вместе с `On`. Обязательно, пишется без `data` |
| `on Power -> …` в скобках | правило самого `On` |
| `-> On` | вход в `On`, затем в его состояние `initial` |
| `stay` | сохраняет и вложенное состояние, даже в правиле внешнего |
| `reenter Playing` | выход из `Playing` и новый вход |
| `entry emit Spin`, `exit emit Halt` | работа при каждом входе и при выходе |

Сначала спрашиваются правила самого внутреннего состояния. Если правила для
события там нет или его условие ложно, спрашивается внешнее состояние. `reject` —
это ответ, на нём поиск кончается: в `Playing` событие `Eject` даёт
`Denied Busy`, что бы ни говорило `On`. Если не согласилось ни одно правило,
отказ — `GuardFailed`, когда какое-то условие было ложным, и `Unhandled`, когда
нет.

Команды идут в таком порядке: сначала `exit` изнутри наружу, затем команды
правила, затем `entry` снаружи внутрь. `exit` читает `data` до правила, а
`entry` — после него.

`-> On` в правиле самого `On` — ошибка: из него не видно, покидает ли автомат
`On`. Пишите `stay` или `reenter On`. То же с `-> Playing` в правиле самого
`Playing`, если у него есть работа в `entry` или `exit`. А правило состояния `On`
может вести в `Playing` и тогда, когда `Playing` уже активно: автомат никуда не
выходит, и работа не выполняется.

Если у первого состояния есть работа при входе, блок вместо `initial` даёт
`start` — запись с полями `state` и `commands`. Для любого автомата её даёт
`Machine.start model`.

[`paths`](#пути) у такого автомата нет.

### События, которые автомат посылает себе

Правило может послать через `raise` событие, объявленное в `internal`. Вызывающий
код такое событие послать не может:

```flick
module App.Editor exposing (
  Command(..),
  Event(..),
  Open(..),
  Phase(..),
  State,
  observe,
  start,
  step,
)

import Machine exposing (plugin machine)

machine Editor {
  limits { queue = 2; microsteps = 3 }
  initial Open
  terminal Closed
  event Close { force : Bool } | Refresh
  internal Save | Notify
  command Stop | Flush | Start | Saved | Notified

  state Open {
    initial Dirty
    state Dirty {
      entry emit Start
      exit emit Stop
    }
    on Dirty + Close { force } when force -> Closed
    on Dirty + Refresh -> reenter Dirty emit Flush
  }
  on Open + Close { force = _ } -> stay raise Save raise Notify
  on Open + Save -> stay emit Saved
  on Open + Notify -> stay emit Notified
  otherwise reject
}
```

Внутреннее событие встаёт в очередь. `step` разбирает её до того, как ответить:
сначала те события, что посланы раньше, потом те, что послали они. Вызывающий
код получает последнее состояние и команды всех этих правил, а промежуточных
состояний не видит:

| Событие | Состояние | Команды |
| - | - | - |
| запуск | `Open Dirty` | `[Start]` |
| `Close { force = false }` | `Open Dirty` | `[Saved, Notified]` |
| `Refresh` | `Open Dirty` | `[Stop, Flush, Start]` |
| `Close { force = true }` | `Closed` | `[Stop]` |

Вместе с `internal` обязательно `limits`. `queue` — сколько событий может ждать в
очереди, `microsteps` — сколько правил может сработать на одно событие, считая
его собственное. Оба числа от 1 до 100.

И всё же событие может не дойти до ответа:

| `Machine.Fault` | Когда |
| - | - |
| `QueueFull` | в очереди больше событий, чем `queue` |
| `EventRefused` | внутреннее событие не принимает ни одно правило |
| `StepsExceeded` | после `microsteps` правил в очереди ещё что-то есть |

Тогда нет ни нового состояния, ни команд, и у вызывающего кода остаётся прежнее
состояние. Функцию `step` блок даёт, только если так не может кончиться ни одно
событие, как бы ни сработали условия. У остальных автоматов функции называются
`try_step` и `try_complete` и возвращают
`Result Machine.Fault (Decision State Command Reason)`. В `model`, а значит и в
[`spec`](../machine-spec/#сценарии), причина записывается как
`Machine.Because Pending`, а `Fault` — как `Machine.Unsettled Machine.QueueFull`.
Если до конца может не дойти сам запуск, блок не компилируется.

`flick spec verify` [ищет такое событие](../machine-spec/#внутренние-события) и показывает
правила, которые идут по кругу.

### Отличия от SCXML

Порядок одного шага взят из
[алгоритма SCXML](https://www.w3.org/TR/scxml/#AlgorithmforSCXMLInterpretation).
Отличия такие:

| SCXML | Здесь |
| - | - |
| теряет событие, для которого нет перехода | событие вызывающего кода отвергает с причиной, а внутреннее даёт `Fault` |
| может обрабатывать внутренние события бесконечно | есть `limits` |
| из двух переходов по одному событию берёт первый | второе правило для той же пары — ошибка |
| при переходе в активное состояние выходит из него и входит снова | это решает слово `stay` или `reenter` |
| выполняет действия по одному, каждое видит данные после предыдущего | называет команды, а все новые значения читает из данных до правила |
| есть параллельные области, история, `after`, `invoke`, `onDone` и переходы без события | каждое такое слово отвергается с объяснением |

## Чтение правил

`flick inspect App.Upload --emit machine` печатает то, что компилятор прочитал
об автомате: состояния, события и для каждого правила условия, новые данные и
команды. Этим описанием пользуются инструменты, которые рисуют или проверяют
автомат, поэтому исходный код они сами не разбирают.

| Поле | Что в нём |
| - | - |
| `graph` | имя блока, состояния, входы, команды, причины, `rules` — правила, как они стоят в блоке, и `transitions` — переходы. У графа есть `version` |
| `model` | правила целиком |
| `source` | файл с его SHA-256 и места состояний, правил и условий в нём; позиции считаются как в протоколе языкового сервера |
| `digest` | хеш автомата и всего кода, который он вызывает. Меняется, когда правило может решить иначе, и не меняется от комментария или переноса строк |
| `semantics` | версия смысла `model` |
| `unsupported` | первый код, который описание не может выразить, и его место |

Вложенное состояние граф называет по пути, `Open.Dirty`. В `rules` каждое правило
стоит один раз, с тем, чего требует оно само, а работа из `entry` и `exit`
записана в `states`. В `transitions` один переход на каждое самое внутреннее
состояние и событие, с командами всех сработавших правил. `id` — это состояние и
событие, `Open.Dirty+Close`: он не меняется, если переставить строки блока, и
меняется вместе с любым из двух имён.

Условие может вызвать функцию проекта: в описании будет то, что она вычисляет.
Для некоторого кода описания нет: это рекурсивная функция, функция класса
(например, `show`), внешняя функция и построенные на них функции библиотеки
(например, `List.any`). Автомат при этом работает как обычно, а инструмент
сообщает, что правило неизвестно, и не считает его верным. Если код вызывает
внешнюю функцию, `digest` отсутствует.

В [интерфейсе](../iface/) пакета есть граф и `digest`. Вложенное состояние,
команда, результат или причина отказа, которую модуль не открывает, стоит там без
имени, под своим номером среди остальных, как `_1`: чтобы было видно
`Open.Dirty`, откройте рядом с `Phase(..)` и `Open(..)`. Сами правила остаются в пакете, потому что по ним виден код условий.
Чтобы их могли прочитать другие пакеты, напишите в блоке `publish model`:

```flick
module Shop.Door exposing (Event(..), Phase(..), State, chart, initial, observe, step)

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

## Почему такое решение

`Machine.Inspect.explain` решает событие так же, как `step`, и рассказывает, как
это вышло. Функция берёт `chart`: это значение даёт блок любого автомата.

```flick
module Shop.Why exposing (why)

import List
import Machine.Inspect exposing (explain)
import Shop.Door exposing (Event, State, chart)
import String

/// Каким состояниям предложили событие и что ответило правило каждого.
why : State -> Event -> String
let why state event =
  let looked = List.flat_map .looked (explain chart state event).steps
  String.join "\n" (List.map (fun one -> "\{one.state}: \{show one.answer}") looked)
```

В `steps` лежит само событие, а за ним каждое внутреннее, которое оно вызвало. У
каждого в `looked` перечислены активные состояния изнутри наружу:

| Ответ | Что значит |
| - | - |
| `Taken`, `Refused` | решило правило этого состояния |
| `ConditionFailed` | его условие оказалось ложным |
| `NoRule` | правила для этого события нет |
| `OtherValue` | правила есть, но для других значений события |
| `NotAsked` | решило состояние внутри |

В `decided` лежит решение или `Fault`. `explain_outcome` делает то же для
результата команды. Каждое условие вычисляется один раз, как и в `step`. В JS
модуля код `chart` помечен как чистый, поэтому сборщик уберёт его из программы,
которая им не пользуется.

## В редакторе

Внутри блока автодополнение предлагает его предложения, а в правиле — те
состояния, события, команды и причины, которые могут стоять на этом месте.
После `data.` оно предлагает поля. Подсказка на состоянии показывает его правила
и куда они ведут, а на событии — состояния, у которых есть для него правило. В
скобках состояния предлагаются те предложения, которые могут там стоять.

### Схема автомата

[Песочница](/ru/play/) рисует автомат из своего редактора на вкладке
**Автомат**, а VS Code — по команде **Flick: Show Statechart**. Обе рисуют то,
что [`flick inspect`](#чтение-правил) читает из проверенной программы. Поэтому на
схеме видны все правила, в которые превратился блок, но нет данных работающей
программы.

Прямоугольник — это состояние вместе с вложенными, стрелка — правило. Выберите
то или другое, чтобы увидеть его место в коде. Когда курсор попадает в правило
или состояние, схема выделяет его. О выбранном правиле сказано, какие команды оно
запрашивает и куда ведёт из каждого состояния.

| Действие | Как |
| - | - |
| перейти к соседнему элементу | клавиши со стрелками |
| выбрать элемент | Enter, пробел или щелчок |
| снять выбор | Escape |
| изменить масштаб, показать всё | `+`, `-`, `0`; колесо с Ctrl; два пальца |
| сдвинуть схему | перетащить её или покрутить колесо |
| скрыть содержимое состояния | знак в его углу |
| оставить только то, что связано с состоянием или правилом | **Соседи** |

В списке рядом со схемой, а в узкой панели под ней, все правила описаны
словами. После правки схема бледнеет до следующего ответа. Если в этом или
другом файле проекта есть ошибки, остаётся последняя схема без них, и строка над
ней об этом говорит. Автомат из импортированного модуля тоже рисуется, но
перейти к его коду нельзя.

## Чего в блоке нет

Нет таймеров, параллельных областей, истории и правил без события. Таймер
запросите через `emit`, а его срабатывание примите как событие.
