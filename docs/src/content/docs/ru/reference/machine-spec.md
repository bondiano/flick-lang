---
title: "Спецификации автоматов"
source_hash: "630f44fb26178a26"
---

Блок `spec` говорит, что должен делать [автомат](../machine/), отдельно от
правил, которые это задают. `flick spec test` прогоняет его сценарии по этим
правилам, а `flick spec verify` ищет состояние, которое нарушает `invariant`.
Правила берутся из проверенного кода, поэтому команда не собирает
программу и не выполняет команд автомата.

Импортируйте слово блока из `Machine.Spec` и модуль автомата. После `for` стоит
этот модуль под тем именем, которое он имеет в файле:

```flick
module App.UploadRules exposing (UploadRules)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec UploadRules for Upload {
  scenario "cannot publish before seal" {
    start
    send Append { count = 2 }
    send Publish expect rejected
    expect phase Writing
  }

  scenario "uncertain publication cannot be retried" {
    start
    send Append { count = 2 }
    send Seal
    send Publish
    expect commands [Audit, Commit 2 as first]
    complete first OutcomeUnknown
    send Publish expect rejected Unhandled
    expect phase Uncertain
    expect state.bytes == 2
  }

  invariant "byte budget" on state = state.bytes >= 0 && state.bytes <= 4

  invariant "bytes never go down" on before, event, after =
    after.bytes >= before.bytes

  invariant "all bytes are committed" on before, event, after, commands =
    match commands with
      | [Upload.Audit, Upload.Commit bytes] -> bytes == after.bytes
      | _ -> true

  explore bounded {
    max_depth 12
    event_domain Append.count = [1, 2]
  }
}
```

Модуль автомата экспортирует то, что называет спецификация: `model`,
`Event(..)`, `Phase(..)`, а также `Command(..)`, `Completion(..)` и
`Reason(..)`, если они в ней есть. Конструкторам автомата имя модуля в
спецификации не нужно. Экспорт `Completion(..)` никому не даёт права сообщить
результат: его принимает только `complete`. `model` должна быть той, что даёт сам
блок: у сделанной из неё, например через `Machine.map_view`, нет правил, которые
можно прочитать.

Пишите ожидания исходя из назначения автомата, а не из его правил.
Спецификация, списанная с правил, согласна с ними, даже если они неверны.

## Сценарии

Сценарий начинается со `start` — начального состояния автомата. Каждая
следующая строка — один шаг:

| Строка | Когда проходит |
| - | - |
| `send Append { count = 2 }` | автомат принимает событие |
| `send Publish expect rejected` | он отвергает событие по любой причине |
| `send Publish expect rejected Unhandled` | отвергает именно по этой: `Unhandled`, `GuardFailed`, `Terminal` или `(Denied reason)`. У автомата с [`try_step`](../machine/#события-которые-автомат-посылает-себе) — `(Denied (Machine.Because reason))` |
| `complete first OutcomeUnknown` | принимает этот результат команды с именем `first`; `expect rejected` можно писать и здесь |
| `expect commands [Audit, Commit 2 as first]` | последний вход потребовал ровно эти команды в этом порядке |
| `expect phase Writing` | автомат в этом состоянии. [Вложенное](../machine/#вложенные-состояния) называют по пути, `Open.Dirty` |
| `expect state.bytes == 2` | условие верно для того, что показывает `observe` |

Отвергнутый вход не меняет состояние и не требует команд. Первая строка,
которая не прошла, завершает сценарий.

Если у модуля и состояния одно имя, первым идёт имя модуля: в `spec` для автомата
из `App.Open`, импортированного как `Open`, состояние `Open.Dirty` пишется
`Open.Open.Dirty`.

`as first` даёт команде имя, а `complete first` сообщает, что с ней стало.
Результат должен быть из тех, что `completion` объявляет для этой команды. Судьба
команды решена, когда автомат принял её результат и других не ждёт. Решает её и
шаг, который просит ту же команду снова, если этот самый шаг принял результат
прежней или если состояние до него результатов не принимало. Результат такой
команды — запоздалый: сценарий отвергает его до того, как его увидит автомат, и
это можно проверить через `expect rejected`.

## Инварианты

`invariant "имя" on state = условие` верно в начальном состоянии и в каждом
следующем. `invariant "имя" on before, event, after = условие` верно для каждого
принятого входа. Четвёртое имя получает команды этого шага, как в примере выше
у "all bytes are committed". `event` — это `Machine.Spec.Event e` или
`Machine.Spec.Completion c`.

`flick spec verify` начинает с начального состояния и подаёт автомату каждый
вход в каждом состоянии, до которого доходит, сначала в ближайших. Два
состояния, которые `observe` показывает одинаково, он различает. Результат
команды пробуется в каждом состоянии, даже там, где автомат такой команды не
просил. Если инвариант нарушен, к нарушению ведёт наименьшее число входов:

```text
UploadRules in App.UploadRules
  bounded   byte budget
  FAIL      bytes never go down
        src/App/UploadRules.fl:28:3: does not hold in `Writing { bytes = 0 }`
        1. Append { count = 1 }: Writing { bytes = 0 } -> Writing { bytes = 1 }
        2. Append { count = 1 }: Writing { bytes = 1 } -> Writing { bytes = 0 }
  bounded   all bytes are committed
  20 states, 51 steps, the furthest state 5 from the start
  `Append.count` was only 1, 2
  assumed: any outcome of any command may come in any state

2 passed, 1 failed
```

| Ответ | Что означает |
| - | - |
| `verified` | верно: каждый вход испробован в каждом достижимом состоянии |
| `bounded` | верно до `max_depth` и для значений из `event_domain`; о том, что за ними, ничего не известно |
| `FAIL` | неверно, и шаги показывают, где именно |
| `unknown` | поиск неполон или дошёл до кода, который [нельзя проверить](#что-нельзя-проверить) |
| `error` | граница не имеет смысла, например `max_states 0` |

`verified` и `bounded` проходят. С `--require finite` проходит только
`verified`. Инвариант можно и
[доказать для любого прогона](#как-доказать-для-любого-прогона).

`explore bounded` задаёт, как далеко искать:

| Строка | Без неё |
| - | - |
| `max_depth 12` | поиск идёт, пока есть новые состояния |
| `max_states 5000` | 10000 состояний; если их больше или они так велики, что все не удержать в памяти, ответ — `unknown` |
| `event_domain Append.count = [1, 2]` | все значения типа, если их не больше 1000 |

Поиск сам находит все значения `Bool`, `Unit`, а также кортежей, записей и типов
из них, если тип не содержит самого себя. Числу, строке и списку нужен
`event_domain`: он называет поле события или результата команды. У данных без
имён полей такого имени нет, поэтому дайте его: `Failed { code : Int }`.

Поиск пробует и конструкторы, которые тип скрывает от других модулей, поэтому
`FAIL` может показать значение, которого не создаст никакой код. Назовите
настоящие значения в `event_domain`. Он нужен и для [GADT](../gadts/), где не
каждый конструктор подходит к каждому типу.

### Внутренние события

Автомат может [посылать события себе](../machine/#события-которые-автомат-посылает-себе).
Тогда под входом шаг показывает каждое сработавшее правило:

```text
2. Close { force = false }: Open.Dirty -> Open.Dirty, emits [Saved, Notified]
     Close { force = false }: Open.Dirty, waiting [Save, Notify]
     Save: Open.Dirty, emits [Saved], waiting [Notify]
     Notify: Open.Dirty, emits [Notified]
```

К спецификации такого автомата `verify` добавляет условие
`internal events settle`: ни один испробованный вход не кончается в
`Machine.Fault`. Здесь `Notify` посылает само себя:

```text
Rules in App.Rules
  FAIL      internal events settle
        src/App/Editor.fl:6:1: `Close { force = false }` in `Open.Dirty` runs the same rules for ever
        then `Close { force = false }`:
             Close { force = false }: Open.Dirty, waiting [Save, Notify]
             Save: Open.Dirty, emits [Saved], waiting [Notify]
             Notify: Open.Dirty, waiting [Notify]
        and 3 again and again
```

Правила идут по кругу, когда повторяются и состояние, и события в очереди. Если
входу просто не хватило `microsteps`, так и сказано: с большим числом он мог бы
закончиться. В файле `--policy` это условие называют, как любое другое. С
`adapter` оно не проверяется: `Fault` получает система и сама говорит, что тогда
делать.

## Автомат среди других

Автомат решает по одному входу за раз. Что и когда до него дойдёт, зависит от
того, что его окружает: ответ может опоздать, прийти дважды или не прийти.
`Machine.System` соединяет автомат с этими частями. Всё, что может случиться
следующим, — действия, а `step` говорит, как действие меняет каждую часть:

```flick
module App.Line exposing (Action(..), Note(..), line, sealed)

import App.Upload as Upload exposing (Completion(..), Phase(..))
import Machine exposing (Decision(..), Refusal(..))
import Machine.System as System exposing (System)

/// The client publishes, the answer to it arrives, or an old one does again.
type Action = Publish | Refused | Repeated

type Note = Sent Int | Stale Int

type alias World = { client : Upload.State; issued : Int; copy : Bool }

step : World -> Action -> Decision World Note Unit
let step world action =
  match action with
  | Publish ->
    match Upload.step world.client Upload.Publish with
    | Accepted client _ when world.issued < 2 ->
      Accepted { client; issued = world.issued + 1; copy = world.copy } [Sent (world.issued + 1)]
    | _ -> Rejected Unhandled
  | Refused ->
    match Upload.complete world.client CommitRejected with
    | Accepted client _ -> Accepted { ...world; client; copy = world.issued == 1 } []
    | Rejected _ -> Rejected Unhandled
  // the answer is of the first attempt, and the client looks at that
  | Repeated when world.copy -> Accepted { ...world; copy = false } [Stale 1]
  | Repeated -> Rejected Unhandled

sealed : Upload.State
let sealed =
  match Upload.step Upload.initial (Upload.Append { count = 2 }) with
  | Accepted full _ ->
    match Upload.step full Upload.Seal with
    | Accepted next _ -> next
    | Rejected _ -> full
  | Rejected _ -> Upload.initial

line : System World Action Note Unit { phase : Phase; issued : Int }
let line =
  System.make {
    initial = { client = sealed; issued = 0; copy = false }
    step
    observe = fun world -> {
      phase = (Upload.observe world.client).phase
      issued = world.issued
    }
    done = (_.issued == 2)
  }
```

`step` вызывает `step` и `complete` из модуля самого автомата, поэтому правила
не пишутся второй раз. Действие, которое сейчас невозможно, он отклоняет. Что
ещё сделало действие, например ответ, которого никто не ждал, попадает в его
команды. `done` верно в состоянии, где больше ничего не должно случиться.

Систему в спецификации называет `adapter`. Это первое предложение блока:

```flick
module App.LineRules exposing (LineRules)

import App.Line as Line
import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec LineRules for Upload {
  adapter Line.line

  scenario "a copy of the first answer" {
    start
    send Publish
    send Refused
    send Publish
    send Repeated
    expect commands [Stale 1]
    expect phase Publishing
  }

  invariant "two attempts" on state = state.issued <= 2
}
```

| В спецификации | Откуда имена |
| - | - |
| `send`, `expect commands`, `Denied причина`, `event_domain` | из системы: её действия, команды и причины |
| `expect phase` | из автомата. Его `phase` показывает `observe` системы |
| `state`, `before`, `after` | то, что показывает система |

`complete` здесь не пишут: результат команды — это действие системы. `flick spec
verify` даёт каждое действие в каждом состоянии, то есть пробует любой порядок, в
котором они могут случиться, и проверяет ещё одно свойство. `no deadlock`
нарушено там, где `done` неверно и ни одно действие не ведёт в другое состояние.
Принятое действие, которое ничего не меняет, не считается.

Поиск ничего не говорит о том, чего в системе нет. Действие, которого вы не
написали, например потеря сообщения, не проверяется. Канал на два сообщения —
правило системы: когда он полон, действие отклоняется. `max_states` —
ограничение поиска, и ответом тогда будет `unknown`.

В [`examples/verified-upload`](https://github.com/bondiano/flick-lang/tree/main/examples/verified-upload)
один клиент держит обещание во всех 26 состояниях, а другой принимает ответ на
прошлую попытку и нарушает его после пяти действий.

### Клиент, который вызывает сервис

Клиент программы сам просит ответ: он вызывает сервис. `try` отдаёт вызову тот
ответ, который приносит действие, поэтому проверка проходит по тому же коду, что
выполняет программа:

```flick
module App.Client exposing (Packet(..), Taken(..), Wire, admit, taken)

import App.Upload as Upload exposing (Completion(..))

/// An answer with the attempt that it is of.
type Packet = Packet Int Completion

type Taken = Old Int | Fresh Completion

service Wire =
  receive : Unit -> Packet

/// The client of the program: it waits for an answer and looks whose it is.
admit : Int ->{Wire} Taken
let admit issued =
  let (Packet attempt completion) = Wire.receive ()
  if attempt == issued then Fresh completion else Old attempt

/// What it does when this packet comes.
taken : Int -> Packet -> Taken
let taken issued packet =
  try admit issued with
  | Wire.receive () -> packet
```

`step` системы решает по `taken world.issued (Packet 1 CommitRejected)`. Сама
операция не ждёт: с `Async` в её типе функция `taken` не была бы чистой, а код с
ожиданием проверка не читает. Поэтому программа сначала дожидается пакета и потом
вызывает с ним `taken` или даёт `Wire` свой обработчик, у которого пакет уже есть.
Этот обработчик проверка не запускает.

Вызов читается, если на него отвечает `try` или `provide` вокруг: в этой функции
или в той, что её вызвала. Ветка обработчика может вызвать сервис внешнего
обработчика. Ошибка попадает в ветку, которая её принимает, как в программе.
Проверка пишет `cannot check` на вызове операции `control` и там, где ошибка
возникает только в одной ветви условия, а его значение неизвестно.

### Модель сервиса

Там ответ приносит само действие. Модель описывает, что сервис делает сам: что
получает вызов, что после него остаётся и что может случиться позже. Это значение
из `Machine.Service`, поэтому пакет может дать модель своего сервиса:

```flick
module App.Answers exposing (Answers, Choice(..), Kept, answers)

import List
import Machine.Service as Service exposing (Change, Model(..), Reply)

/// The answers on their way to the client, and those that it can read.
type alias Kept packet = { coming : List packet; here : List packet; copies : Int }

/// What may happen by itself: the next answer arrives, or a copy of it does.
type Choice = Arrive | Repeat

type alias Answers packet note =
  Model
    (Kept packet)
    {
      receive : Kept packet -> Unit -> (Change (Kept packet) note, Reply (Errors none) packet)
    }
    Choice
    note
    { unread : Int }
    {}

/// So many copies come in all.
answers : { copies : Int } -> Answers packet note
let answers { copies } =
  Model {
    initial = { coming = []; here = []; copies }
    operations = {
      receive = fun kept () ->
        match kept.here with
        | [first, ...rest] -> Service.returns { ...kept; here = rest } first
        | [] -> Service.waits kept
    }
    happen = fun kept choice ->
      match (choice, kept.coming) with
      | (Arrive, [first, ...rest]) ->
        Some { state = { ...kept; coming = rest; here = kept.here ++ [first] }; notes = [] }
      | (Repeat, [first, ..._]) when kept.copies > 0 ->
        let state = { ...kept; here = kept.here ++ [first]; copies = kept.copies - 1 }
        Some { state; notes = [] }
      | _ -> None
    observe = ({ unread = List.length _.here })
    actions = {}
  }
```

Вызов возвращает значение, завершается ошибкой операции или ждёт. Выбор, который
сейчас невозможен, даёт `None`. Задайте каждому выбору предел, который хранится в
состоянии, как `copies` здесь: без предела всегда найдётся следующее состояние, и
перебор [закончится на своём ограничении](#инварианты).

`Service.run` выполняет шаг клиента, а `Service.ask` отвечает на его вызовы
операциями модели:

```flick
module App.Reading exposing (Note(..), read)

import App.Answers exposing (Answers, Kept)
import App.Client as Client exposing (Packet, Taken, Wire)
import Machine.Service as Service exposing (Model(..), Ran, Session)

type Note = Sent Int | Stale Int

/// One step of the client: it waits for an answer and looks whose it is.
read : Answers Packet Note -> Int -> Session (Kept Packet) -> Ran (Kept Packet) Note Taken
let read (Model { operations }) issued session =
  Service.run session (fun calls ->
    provide Wire ({ receive = Service.ask calls operations.receive }) { Client.admit issued }
  )
```

Мир системы хранит сеанс, в начале это `Service.start model`:

| Действие системы | Что делает `step` |
| - | - |
| `Read` | `read model world.issued world.wire`. Поле `session` ответа — следующий сеанс. `result` равен `None`, если клиент ждёт |
| `Wire Choice` | `Service.happen model world.wire choice` или отказ, если там `None` |

Значения `Choice` перебор находит сам и пробует их в каждом состоянии.
В сценарии один из них выбирает `send Wire Answers.Repeat`.

- Клиент может ждать посреди шага, когда на часть вызовов ответ уже получен.
  Сеанс помнит состояние при каждом из них. Потом шаг начинается заново,
  получает до этого места те же ответы, и ничто не происходит дважды. Два сеанса,
  которые показывают в `observe` одно и то же, остаются двумя состояниями, если
  дальше ведут себя по-разному.
- Эти ответы принадлежат одному клиенту. Если к тому же сервису обращается второй,
  пока первый ждёт, храните для каждого свой `before` при общем `now`:
  `{ now = service.now; before = mine }`.
- Для двух сервисов в одном шаге держите состояния обоих в одной записи.
  `Service.operation_at` и `Service.choice_at` относят операцию и выбор одного
  из них к его полю. У сервисов одного вида поля свои, поэтому один не отвечает
  за другой.
- Ошибка операции приходит в клиент там, где он вызывает сервис, как и со
  [слоем](../services/#слои-и-provide), поэтому `try` в этом месте её видит.
- Один и тот же выбор даёт один и тот же результат на каждой цели, и в тесте, и
  в проверке, а сам сервис не вызывается.
- Вывод зависит от кода модели так же, как от кода системы, даже если модель из
  пакета. С настоящим сервисом её ничто не сравнивает: за то, что он ведёт себя
  так же, ручается автор модели.

Вызов, на который никто не отвечает, даёт `cannot check`, как и условия, которым
он нужен. Программа работает по-прежнему.

### Канал

`Machine.Channel` — модель, которая подходит большинству клиентов: запросы уходят,
другая сторона отвечает, когда захочет, ответы обгоняют друг друга, а копия может
прийти много позже. Каждое сообщение несёт в `Envelope`, от кого оно и о чём.
Ответ сохраняет `operation`, `attempt` и `command` своего запроса, копия — тоже.

```flick
module App.Sender exposing (Action(..), Answer(..), Note(..), volatile)

import App.Line exposing (sealed)
import App.Upload as Upload exposing (Completion(..), Phase(..))
import List
import Machine exposing (Decision(..), Refusal(..))
import Machine.Channel as Channel exposing (Channel, Choice, Envelope, Exhausted(..))
import Machine.Service as Service exposing (Model(..), Ran, Session)
import Machine.System as System exposing (System)

type Party = Client | Store

type Work = Save

type Answer = Refused | Stored

service Wire =
  send : Envelope Party Work Unit ->{; Exhausted} Unit
  receive : Unit -> Envelope Party Work Answer

type Did = Sent | NoNumber | Took Answer | Old Int

/// The program sends an attempt.
save : Int ->{Wire; Exhausted} Did
let save attempt =
  Wire.send {
    sender = Client
    recipient = Store
    operation = Save
    attempt
    command = 0
    body = ()
  }
  Sent

/// The program waits for an answer and looks whose it is.
admit : Int ->{Wire} Did
let admit issued =
  let answer = Wire.receive ()
  if answer.attempt == issued then Took answer.body else Old answer.attempt

type Action = Publish | Wire (Choice Answer)

type Note = Stale Int

type alias Way = Channel Party Work Unit Answer Note

type alias Traffic = Channel.Traffic Party Work Unit Answer

type alias World = { client : Upload.State; issued : Int; wire : Session Traffic }

type alias View = { phase : Phase; issued : Int; recipient : { pending_count : Int } }

/// A step of the program, whose calls the channel answers.
ran : Way -> Session Traffic -> (Unit ->{Wire; Exhausted} Did) -> Ran Traffic Note Did
let ran (Model { operations }) session program =
  Service.run session (fun calls ->
    let wire = {
      send = Service.ask calls operations.send
      receive = Service.ask calls operations.receive
    }
    try provide Wire wire { program () } with
    | Exhausted _ -> NoNumber
  )

/// What arrived goes to the client at once.
arrived : Way -> World -> Decision World Note Unit
let arrived way world =
  let { session; result } = ran way world.wire (fun () -> admit world.issued)
  let next = { ...world; wire = session }
  match result with
  | Some (Old attempt) -> Accepted next [Stale attempt]
  | Some (Took answer) ->
    let completion = if answer == Stored then CommitConfirmed else CommitRejected
    match Upload.complete world.client completion with
    | Accepted client _ -> Accepted { ...next; client } []
    | Rejected _ -> Accepted next []
  | _ -> Accepted world []

step : Way -> World -> Action -> Decision World Note Unit
let step way world action =
  match action with
  | Wire choice ->
    match Service.happen way world.wire choice with
    | Some (wire, _) -> arrived way { ...world; wire }
    | None -> Rejected Unhandled
  | Publish ->
    let issued = world.issued + 1
    let { session; result } = ran way world.wire (fun () -> save issued)
    match (Upload.step world.client Upload.Publish, result) with
    | (Accepted client _, Some Sent) -> Accepted { client; issued; wire = session } []
    | _ -> Rejected Unhandled

seen : Way -> World -> View
let seen (Model { observe }) world = {
  phase = (Upload.observe world.client).phase
  issued = world.issued
  recipient = { pending_count = List.length (observe world.wire.now).pending }
}

/// The system takes its models in one record, by the names of the services.
volatile : { wire : Way } -> System World Action Note Unit View
let volatile models =
  System.make {
    initial = { client = sealed; issued = 0; wire = Service.start models.wire }
    step = step models.wire
    observe = seen models.wire
    done = fun world ->
      match (Upload.observe world.client).phase with
      | Published -> true
      | Sealed -> world.issued == 3
      | _ -> false
  }
```

Система, которой нужны модели, — функция от одной записи. Её поля задают
предложения `model` после `adapter`: `wire` для `Wire`:

```flick
module App.SenderRules exposing (SenderRules)

import App.Sender as Sender exposing (Answer(..))
import App.Upload as Upload
import Machine.Channel as Channel exposing (Choice(..), Place(..))
import Machine.Spec exposing (plugin spec)

spec SenderRules for Upload {
  adapter Sender.volatile
  model Wire = Channel.bounded { capacity = 2; attempts = 3; duplicates = true }

  scenario "a copy of the first refusal" {
    start
    send Publish
    send Wire (Create First Refused)
    send Wire (Deliver First)
    send Publish
    send Wire (Repeat First)
    send Wire (Deliver First)
    expect commands [Stale 1]
    expect phase Publishing
  }

  invariant "one outstanding commit" on state = state.recipient.pending_count <= 1

  temporal "an attempt ends" =
    phase Publishing leads_to (phase Sealed or phase Published)

  fairness weak Wire.create
  fairness weak Wire.deliver
}
```

| Выбор | Что происходит |
| - | - |
| `Create place reply` | другая сторона отвечает на один из открытых запросов |
| `Deliver place` | ответ приходит, и его возвращает `receive` |
| `Repeat place` | в путь уходит копия ответа |
| `Lose place` | ответ теряется в пути |

Место, от `First` до `Fourth`, считается от самого старого. Поэтому ответ обгоняет
не больше трёх других. `Channel.bounded` ничего не теряет и доставляет в любом
порядке. `Channel.make` принимает ещё `in_order` и `losses`.

- `capacity` считает ответы, которые клиент ещё не прочитал. Пока места нет, другая
  сторона держит запрос у себя и копии не приходят.
- `send` завершается ошибкой `Exhausted`, если номер попытки больше `attempts`.
  Номера не повторяются, когда новые кончились.
- Ответ всегда приходит от того, кого спросили. Сообщений от посторонних в этой модели
  нет.
- Канал отдаёт старые ответы и копии как есть. Нужен ли ответ, решает клиент, и
  именно это проверяет спецификация.
- Что открыто у другой стороны, не зависит от мнения клиента. `observe` модели
  показывает это в `pending`.
- `fairness weak Wire.deliver` — обещание о выборах, которые модель так называет,
  здесь это все `Deliver`. Модель перечисляет их в `actions`. Действие системы с
  этими выборами носит имя сервиса: `Wire (Choice Answer)`. Доставка не означает,
  что кто-то ответил: `Wire.create` — отдельное обещание.

Пока модели нет, пишите `model Wire = todo`: проект работает, спецификация говорит
`cannot check`, а программа запускается.

Модель говорит, что может случиться, а не что делает настоящая сеть. Здесь
`Publish` сразу передаёт запрос другой стороне: опоздавший или потерянный запрос —
это ответ, который опоздал или не появился.

### Время

`Machine.Clock` — модель часов и таймеров, которые ставит клиент. Чтение времени
то же, что у `Host.Clock`. Сервиса для таймеров в библиотеке нет, поэтому клиент
объявляет свой, с нужными ему операциями:

```flick
module App.Timed exposing (Seen, Way, limit, timed, wake)

import Host
import Machine.Clock exposing (Clock, NoTimer(..), Time)
import Machine.Service as Service exposing (Model(..), Ran, Session)

service Timer =
  set : Int ->{; NoTimer} Int
  cancel : Int -> Bool
  fired : Unit -> Int

/// A timer with the time at which it was read.
type alias Seen = { number : Int; at : BigInt }

/// The program waits a tenth of a second for an answer.
limit : Unit ->{Host.Clock, Timer; NoTimer} Seen
let limit () = { number = Timer.set 100; at = Host.Clock.monotonic_time_nanos () }

/// The program looks which timer went off, and when that is.
wake : Unit ->{Host.Clock, Timer} Seen
let wake () = { number = Timer.fired (); at = Host.Clock.monotonic_time_nanos () }

type alias Way = Clock String

/// A step of the program, whose calls the clock answers.
timed : Way -> Session Time -> (Unit ->{Host.Clock, Timer; NoTimer} a) -> Ran Time String (Option a)
let timed (Model { operations }) session program =
  Service.run
    session
    (fun calls ->
      let clock = {
        current_time_millis = Service.ask calls operations.current_time_millis
        current_time_nanos = Service.ask calls operations.current_time_nanos
        monotonic_time_nanos = Service.ask calls operations.monotonic_time_nanos
      }
      let timer = {
        set = Service.ask calls operations.set
        cancel = Service.ask calls operations.cancel
        fired = Service.ask calls operations.fired
      }
      try provide Host.Clock clock, Timer timer { Some (program ()) } with
      | NoTimer -> None)
```

Система получает часы так же, как канал, и поле называется `clock`. Срабатывание
таймера и то, что клиент это заметил, — два действия, здесь `Clock (Fire First)` и
`Wake`: между ними может прийти ответ.

```flick
module App.TimedRules exposing (TimedRules)

import App.TimedSender as Sender
import App.Upload as Upload
import Machine.Channel as Channel
import Machine.Clock as Clock exposing (Choice(..), Place(..))
import Machine.Spec exposing (plugin spec)

spec TimedRules for Upload {
  adapter Sender.timed
  model Wire = Channel.bounded { capacity = 2; attempts = 2; duplicates = false }
  model Host.Clock = Clock.virtual {
    epoch = 0
    moments = []
    horizon = 1000
    timers = 2
    late = false
  }

  scenario "nobody answers" {
    start
    send Publish
    send Clock Advance
    send Clock (Fire First)
    send Wake
    expect phase Uncertain
  }

  temporal "it does not wait for ever" =
    phase Publishing leads_to (phase Uncertain or phase Sealed or phase Published)

  fairness weak Host.Clock.advance
  fairness weak Host.Clock.fire
  fairness weak Wake
}
```

| Настройка | Что она говорит |
| - | - |
| `epoch` | когда часы начинают идти, в секундах с 1970-01-01 UTC |
| `moments` | где часы могут остановиться, в миллисекундах от начала; ещё они останавливаются, когда подошёл срок таймера |
| `horizon` | дальше этого часы не идут |
| `timers` | сколько таймеров можно поставить всего; потом `set` завершается ошибкой `NoTimer` |
| `late` | могут ли часы идти дальше, когда срок таймера подошёл |

- Пока клиент работает, время стоит. Чтение его не двигает, а `Advance` переводит
  часы на следующий момент.
- `Fire place` запускает таймер, срок которого подошёл; `First` — тот, чей срок
  раньше. Из двух с одним сроком первым срабатывает любой. Так же с ответом и
  сроком в один момент: проверка пробует оба порядка.
- Номер таймера не повторяется. `cancel` даёт `false`, если таймер уже сработал, а
  `fired` всё равно вернёт его номер. Клиент, который примет его за таймер следующей
  попытки, сразу от неё откажется.
- Истёкший срок не означает, что ничего не сохранено. Ответ ещё может прийти.
- Время измеряется целыми миллисекундами, и каждое чтение точное. Другие
  преобразования чисел, например `Float.to_string`, проверка не читает.
- Обещаний три, и условия тоже три: время идёт, таймер с подошедшим сроком
  срабатывает, клиент это замечает. Без любого из них клиент может ждать вечно.
- Таймер со сроком после `horizon` не сработает никогда, а клиент, который читает
  время, видит только моменты из `moments` и сроки таймеров. Вывод `verified` верен
  только для таких прогонов.
- Всё остальное тоже происходит только в эти моменты. Ответ, который приходит между
  двумя сроками и ставит или отменяет таймер, проверяется, только если в `moments`
  есть время между ними.

При проверке ничего не спит и не читает часы компьютера. Моменты записаны в
действиях, поэтому `flick spec replay` проходит те же самые.

### Журнал

Если программа завершится между шагом и его командами, команды пропадут. Журнал
сначала сохраняет ход: вход, состояние после него и его команды. Записывается либо
всё, либо ничего. `Machine.Journal` — модель такого хранилища. Сервиса для него в
библиотеке нет, поэтому клиент объявляет свой с нужными операциями:

```flick
module App.Keeper exposing (Failure(..), Seen(..), Turn, Way, kept, look, save)

import App.Upload as Upload
import Machine.Journal as Journal exposing (
  Intent,
  Journal,
  Kept,
  Save(..),
  Unacknowledged(..),
  Unwritten(..),
)
import Machine.Service as Service exposing (Model(..), Ran, Session)

type alias Turn = Journal.Turn Upload.Event Upload.State Upload.Command

service Store =
  load : Unit -> Journal.Loaded Upload.State
  commit : Turn ->{; Unwritten, Unacknowledged} Save
  find : Int -> Option Int
  pending : Unit -> List (Intent Upload.Command)
  sent : (Int, Int) -> Unit

type Seen =
  | StoredAt Int
  /// Другой ход успел раньше. Программа снова читает состояние.
  | Reload

/// Программа сохраняет ход и до этого не выполняет ни одной его команды.
save : Turn ->{Store; Unwritten, Unacknowledged} Seen
let save turn =
  match Store.commit turn with
  | Stored -> StoredAt (turn.revision + 1)
  | Conflict -> Reload

/// Ответ не пришёл. Программа ищет ход, а не выполняет его заново.
look : Turn ->{Store} Option Int
let look turn = Store.find turn.id

type alias Way = Journal Upload.Event Upload.State Upload.Command String

type alias Disk = Kept Upload.Event Upload.State Upload.Command

type Failure = NotStored | NoAnswer

/// Шаг программы, на вызовы которого отвечает журнал.
kept :
  Way ->
  Session Disk ->
  (Unit ->{Store; Unwritten, Unacknowledged} a) ->
  Ran Disk String (Result Failure a)
let kept (Model { operations }) session program =
  Service.run session (fun calls ->
    let store = {
      load = Service.ask calls operations.load
      commit = Service.ask calls operations.commit
      find = Service.ask calls operations.find
      pending = Service.ask calls operations.pending
      sent = Service.ask calls operations.sent
    }
    try provide Store store { Ok (program ()) } with
    | Unwritten -> Err NotStored
    | Unacknowledged -> Err NoAnswer
  )
```

Имена `received`, `stored` и `unsent` берутся из вида, который отдаёт этот клиент.
Команду узнают по её ходу и по месту в нём:

```flick
module App.KeptRules exposing (KeptRules)

import App.KeptSender as Sender exposing (Note(..))
import App.Upload as Upload exposing (Command(..))
import List
import Machine.Journal as Journal exposing (Choice(..), Place(..))
import Machine.Spec exposing (plugin spec)

spec KeptRules for Upload {
  adapter Sender.durable
  model Store = Journal.atomic { turns = 2; crashes = 1; rivals = 1; failures = true }

  scenario "клиент завершился до отправки" {
    start
    send Load
    send Publish
    send Store (Decide First)
    send Store Crash
    send Load
    expect phase Publishing
    send Send
    expect commands [Ran Audit]
  }

  invariant "до записи ничего не отправлено" on state =
    List.all (fun (turn, _) -> List.any (== turn) state.stored) state.received

  invariant "ни одна команда не потеряна" on state =
    not (List.any (== 1) state.stored)
      || List.all
        (fun name -> List.any (== name) (state.unsent ++ state.received))
        [(1, 0), (1, 1)]
}
```

| Настройка | Что она задаёт |
| - | - |
| `turns` | сколько всего ходов клиента сохраняется; затем `commit` завершается ошибкой `Unwritten` |
| `crashes` | сколько раз клиент может завершиться |
| `rivals` | сколько может прийти чужих ходов; они меняют ревизию, но никогда не меняют состояние, поэтому проверка не найдёт, что клиент сделает с неожиданным для него состоянием |
| `failures` | может ли хранилище не записать ход, например если его нельзя закодировать |

| Выбор | Что происходит |
| - | - |
| `Decide place` | хранилище принимает ход целиком или сообщает, что другой успел раньше; `First` — ход, переданный первым |
| `Refuse place` | хранилище не может записать ход: `commit` завершается ошибкой `Unwritten`, а сохранённое не меняется |
| `Answer` | клиент получает ответ |
| `Lose` | ответа не будет: `commit` завершается ошибкой `Unacknowledged` |
| `Crash` | клиент завершается; система забывает всё, что было у него в памяти, и вызывает `Service.restarted` |
| `Overtake` | раньше сохранён чужой ход |

- `commit` передаёт ход и ждёт. С момента `Decide` ход переживёт что угодно, а
  `Answer` приходит позже. Клиент может завершиться до первого, между ними и после
  обоих.
- Состояние, ревизия, `id` каждого сохранённого хода и команды переживают клиента.
  Переданные ходы тоже: хранилище может принять такой ход позже, в том числе после
  `Unacknowledged` и после завершения клиента. Пропадает только ожидание ответа.
- Ход считается другим, если в нём отличается хоть что-то. Если клиент даст новому ходу
  `id` уже переданного, хранилище может принять старый, и клиент получит `Stored` за
  ход, который не сохранён.
- После `Unacknowledged` исход неизвестен. `find` вернёт ревизию, если ход уже
  сохранён, а `None` не означает, что он не сохранится никогда. Ход с тем же `id`
  второй раз не записывается: хранилище отвечает `Stored`.
- При `Conflict` и `Unwritten` состояние, ревизия и команды остаются прежними.
  Клиент продолжает с состояния до своего шага. Сохранённый ход отклонён не будет, а
  переданный дважды — может: на второй раз придёт `Unwritten`, а первый сохранится
  позже.
- `pending` возвращает неподтверждённые команды, `sent` отмечает команду, а
  `confirmed` убирает её. Однократная запись хода не означает, что его команды дойдут
  один раз: клиент, который завершился между `Send` и `sent`, отправит команду снова,
  и получатель узнает её по имени.
- Одна модель — журнал одного автомата. Кодирования и диска в проверке нет.

Что даёт один и тот же вход в памяти и с журналом:

| Действие | В памяти | С журналом |
| - | - | - |
| `Publish` | `Publishing`; выполняются `Audit` и `Commit` | `Sealed`; ход передан хранилищу |
| `Store (Decide First)` | | сохранены ход и обе команды |
| `Store Answer` | | `Publishing` |
| `Send`, дважды | | выполняется `Audit`, затем `Commit` |

Оба клиента совпадают там, где сохранённых и ещё не отправленных команд нет: либо
ничего не сохранено и ничего не выполнено, либо обе команды выполнены по порядку. В
промежутке журнал показывает то, что скрывает единый шаг в памяти: клиент уже в
`Publishing`, а его команды не выполнены. Сбой в этот момент возможен на самом деле,
поэтому `verified` для клиента в памяти не относится к клиенту с журналом. Ему нужен
свой `spec`.

## Что должно случиться в конце концов

Инвариант говорит, что ничего плохого не происходит. То, что хорошее всё-таки
случится, — условие `temporal`. Оно относится к целому прогону, а прогон не
кончается: если программа больше ничего не делает, последнее состояние длится
вечно.

```flick
module App.LineEnds exposing (LineEnds)

import App.Line as Line
import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec LineEnds for Upload {
  adapter Line.line

  temporal "an attempt ends" = phase Publishing leads_to phase Sealed
  temporal "all attempts are made" = eventually state.issued == 2

  fairness weak Publish
  fairness weak Refused
}
```

| Условие | Когда верно |
| - | - |
| `always P` | каждое состояние такое, как в `P`; то же, что `invariant` |
| `eventually P` | каждый прогон приходит в состояние `P` |
| `P leads_to Q` | после каждого состояния `P` прогон приходит в состояние `Q`, сразу или позже |

`P` — это `phase Sealed`, условие на `state` или несколько таких условий через
`or`. Вкладывать эти три формы друг в друга нельзя.

### Что считать справедливым

Программа может остановиться где угодно: никто не нажимает кнопку, сервер
молчит. Поэтому прогон может остановиться в любом состоянии, и обещать можно
немногое. Предложение `fairness` обещает, что действие не откладывается вечно:

| Предложение | Действие случится, если оно возможно |
| - | - |
| `fairness weak Refused` | всё время, начиная с какого-то состояния |
| `fairness strong Refused` | снова и снова, пусть и с перерывами |

Без второго предложения из примера ответ может не прийти никогда:

```text
LineEnds in App.LineEnds
  FAIL      an attempt ends
        src/App/LineEnds.fl:10:3: a run never comes there
        1. Publish: Sealed { issued = 0 } -> Publishing { issued = 1 }, emits [Sent 1]
        and nothing more happens
        `Publish` cannot happen after 1
```

Каждое предложение — отдельное обещание. Если ответы доставляются, это ещё не
значит, что кто-то их пишет. Когда это два действия, нужны два предложения.

У действия со значениями их указывают в предложении. `fairness weak Send _`
обещает, что случится какой-нибудь `Send`, пусть и каждый раз один и тот же.
`fairness weak Send 1` обещает именно этот. Конструктор среди значений — имя из
ваших модулей: `Send Wire.First`.

Действие случилось, если оно изменило состояние или дало команды. Принятое
действие без того и другого не отличить от покоя, а отклонённое — вообще не шаг
прогона. У автомата без `adapter` в `fairness` можно назвать только события:
результаты команд относятся к системе.

### Что нашла проверка

Шаги до слова `and` случаются один раз, а дальше сказано, что длится вечно:
`nothing more happens` (больше ничего) или `3 to 5 again and again` (шаги с 3 по 5
снова и снова). Следующие строки объясняют для каждого предложения `fairness`,
почему прогон его не нарушает.

| Слово | Значит |
| - | - |
| `verified` | поиск видел все прогоны |
| `bounded` | то же, но со значениями из `event_domain` |
| `vacuous` | ни одно состояние не похоже на `P` из `P leads_to Q`, и условие ничего не говорит. Проверка не пройдена |
| `unknown` | поиск остановился на `max_depth` или `max_states`, либо ответ зависит от значения, которое не пробовали |

## Числа

Автомат считает так же, как программа: его `Int` переполняется по кругу. Условие
спецификации вычисляется над всеми целыми числами. Поэтому
`state.count + 1 > state.count` верно всегда, а `state.count >= 0` не проходит,
если автомат прибавил единицу к наибольшему `Int`.

## Команды

| Команда | Что делает |
| - | - |
| `flick spec test [имена]` | прогоняет сценарии названных спецификаций или всех в проекте |
| `flick spec verify [имена]` | ищет состояние или шаг, нарушающие инвариант, и прогон, нарушающий условие `temporal` |
| `flick spec trace <файл>` | сверяет [запись программы](#как-сверить-записанный-прогон) с её автоматом |
| `flick spec replay <файл>` | проверяет, что записанное командой `verify --json` или `trace --json` всё ещё верно и этого достаточно |
| `flick spec export [имена] --out <каталог>` | записывает каждую спецификацию [модулем TLA+](#как-проверить-спецификацию-в-tlc), а с `--symbolic` — модулем из [правил](#правила-вместо-состояний) |
| `flick spec check [имена]` | перечисляет код автоматов, который нельзя проверить, и ничего не прогоняет |

Для непройденного сценария видны его строка и все входы до неё:

```text
UploadRules in App.UploadRules
  ok    cannot publish before seal
  FAIL  uncertain publication cannot be retried
        src/App/UploadRules.fl:21:5: expected the phase `Uncertain`, but it is `Publishing`
        1. Append { count = 2 }: Writing { bytes = 0 } -> Writing { bytes = 2 }
        2. Seal: Writing { bytes = 2 } -> Sealed { bytes = 2 }
        3. Publish: Sealed { bytes = 2 } -> Publishing { bytes = 2 }, emits [Audit, Commit 2]

1 passed, 1 failed
```

| Код выхода | Значит |
| - | - |
| 0 | прошло всё, что требовалось |
| 1 | что-то не прошло, осталось неизвестным, [не проверено](#что-требовать-в-ci) или стало другим |
| 2 | проект не компилируется, такой спецификации в нём нет или файл нельзя прочитать |

## Как сохранить найденное

`flick spec verify --json > found.json` пишет запись о каждом условии, а
`flick spec trace --json` — о записанном прогоне. Код выхода тот же, что и без
`--json`. В записи две части:

- `claim` говорит, о чём она: отпечатки автомата и условия, версия их смысла и
  допущения. Перенос и переименование кода отпечатков не меняют, а правка
  охраны, вспомогательной функции или условия — меняет. Для условия `temporal`
  там есть и каждое предложение `fairness`.
- `evidence` говорит, что было сделано. Это определяет поле `kind`:

| `kind` | Что внутри |
| - | - |
| `finite-graph` | размер и отпечаток состояний и шагов; других состояний нет |
| `bounded-search` | то же, `max-depth`, если поиск остановила эта граница, и значения, которые получили поля из `sampled` |
| `inductive` | условия, которые [доказаны вместе](#как-доказать-для-любого-прогона) с этим |
| `counterexample` | каждый шаг: номер, вход, переход, команды, состояние до и после. Если шагов нет, условие нарушено уже в первом состоянии, и оно записано в `start` |
| `lasso` | шаги прогона, который нарушает условие `temporal`, номер первого из повторяющихся шагов в `again` и то, почему не нарушено каждое предложение `fairness` |
| `unsettled` | шаги до состояния, вход, который там не доходит до ответа, каждое сработавшее правило и `Machine.Fault` или номер повторяющегося правила |
| `vacuous` | размер поиска, который не нашёл состояния, где условие начинается |
| `inconclusive`, `unproved`, `unsupported`, `error` | почему ничего не известно |
| `trace`, `partial-trace`, `divergence` | что показывает [записанный прогон](#как-сверить-записанный-прогон) и кто его записал |

Поля «проверка прошла» нет: в файле может быть написано что угодно.
`flick spec replay found.json` сверяет `claim` с нынешним проектом и повторяет
проверку: проходит шаги контрпримера или повторяет поиск. О записи команда пишет
`same` или называет, что не совпало. Нарушение, которое осталось на месте, — тоже
`same`, но проверка с ним не пройдена. Не проходит и спецификация, которую не
удалось прочитать: файл называет её в `unread`. Файл другой версии, с неизвестным
полем или с противоречивыми частями она отвергает с кодом выхода 2. Шаги такого
файла можно
[пройти на схеме](../machine/#разбор-результата-или-записанного-прогона). Все поля
описывает [JSON Schema](https://flick-lang.dev/schemas/evidence-v1.json).

В файле могут быть и теоремы, в поле `theorems`. Каждая говорит об одной функции,
и проверила её внешняя система доказательств, например Lean. Запись называет
систему и её версию, функцию с отпечатками тела и кода, который она вызывает,
каждый артефакт, о котором идёт речь в доказательстве, допущения и команды для
повторной проверки. Сама `replay` доказательств не запускает: она показывает
команды и пишет `none`, а с таким ответом проверка не пройдена.

Поиск исходит из того, что любой результат любой команды может прийти в любом
состоянии: об этом говорит `any-completion-any-time`. Поэтому контрпримеру может
быть нужен результат, который там никогда не приходит. В
[системе](#автомат-среди-других) случаются только её действия, и допущение другое:
`actions-tell-all`.

## Что требовать в CI

Условие проходит с ответом `verified`, `bounded` или `proved`. С
`--require finite` годятся `verified` и `proved`. `--policy` берёт файл, где это сказано для каждого условия
спецификации:

```toml
[UploadSafety]
resolution = "finite"
"no deadlock" = "bounded"
"one outstanding commit" = { require = "finite", states = 26 }
```

| Требование | С чем условие проходит |
| - | - |
| `"bounded"` | поиск ничего не нашёл в своих границах или был полным |
| `"finite"` | каждый вход был подан в каждом состоянии, или есть доказательство |
| `{ require = "finite", states = 26 }` | то же, и состояний не меньше 26. Если уменьшить `max_depth`, убрать значения из `event_domain` или действие системы, их станет меньше |

Условию, которого в файле нет, нужно то, что сказано в `--require`. Условие из
файла должно быть проверено. Если его больше нет или его спецификация не названа
в команде, оно получает ответ `missing`, и команда завершается с ошибкой.
`vacuous`, `unknown`, `unproved` и `error` не проходят никогда. С `--policy` или `--require`
не проходит и проект без спецификаций.

Таблица относится к каждой спецификации с этим именем, и каждой нужны все её
условия. `["Shop.Rules.UploadSafety"]` относится только к спецификации этого
модуля и важнее таблицы с коротким именем.

В GitHub Actions:

```yaml
- uses: actions/checkout@v7
- uses: bondiano/flick-lang@main # pin the tag of a release that has the action
- run: flick spec test
- run: flick spec verify UploadSafety --policy spec-policy.toml --json > evidence.json
- uses: actions/upload-artifact@v7
  if: always()
  with:
    name: evidence
    path: evidence.json
```

Тот, кто смотрит изменение, может взять файл и проверить его у себя:

```sh
flick spec replay evidence.json --policy spec-policy.toml
```

Ни `replay`, ни `trace`, ни остальные команды ничего из программы не запускают.

## Как доказать для любого прогона

Поиск пробует значения из `event_domain` и не идёт дальше `max_depth`.
`--backend proof` вместо этого ищет доказательство: оно верно для прогонов любой
длины и для всех значений типов. Здесь квота принимает любые размеры, и
перечислять их не нужно:

```flick
module App.Quota exposing (Event(..), Phase(..), model)

import Machine exposing (plugin machine)

machine Quota {
  data { used : Int; free : Int }
  initial Open { used = 0; free = 1000 }

  event Take { size : Int } | Close

  state Open | Closed

  on Open + Take { size } when size > 0 && size <= data.free
    -> stay { used = data.used + size; free = data.free - size }
  on Open + Close -> Closed
  otherwise reject
}
```

```flick
module App.QuotaRules exposing (QuotaRules)

import App.Quota as Quota
import Machine.Spec exposing (plugin spec)

spec QuotaRules for Quota {
  invariant "within the quota" on state = state.used <= 1000

  invariant "all is counted" on state = state.used + state.free == 1000

  invariant "nothing below zero" on state = state.free >= 0

  invariant "nothing comes back" on before, event, after =
    after.used >= before.used
}
```

```text
$ flick spec verify QuotaRules --backend proof
QuotaRules in App.QuotaRules
  proved    within the quota
  proved    all is counted
  proved    nothing below zero
  proved    nothing comes back
  proved together, for runs of any length and all values of the types

4 passed, 0 failed
```

Это доказательство по индукции. Инварианты должны быть верны в начальном
состоянии. Если они верны перед шагом, они должны быть верны и после него. Все
инварианты на `state` берутся вместе, поэтому один помогает другому. Инвариант
может быть верным и не иметь доказательства — например, первый без двух
следующих:

```text
  unproved  within the quota
        src/App/Quota.fl:13:3: no proof: from `Open { free = 2147482648; used = 1000 }` the input `Take { size = 2147482648 }` makes a number that is no `Int`. It is not known whether a run comes to that state
```

Ни один прогон не приходит в это состояние: 1000 и 2147482648 вместе больше
квоты. Доказательству это неизвестно, пока об этом не скажут `all is counted` и
`nothing below zero`. Состояние в ответе подсказывает, чего не хватает. Добавьте
это отдельным инвариантом: он доказывается так же, как остальные.

| Ответ | Что означает |
| - | - |
| `proved` | верно в любом прогоне |
| `FAIL` | неверно в начальном состоянии, или поиск нашёл прогон, который нарушает условие |
| `unproved` | доказательства нет, но и прогон против условия не найден. Такое условие не проходит |

Если доказательства нет, Flick ищет так же, как без `--backend`, и пробует ещё
те входы, которые помешали доказательству. Поэтому для неверного правила обычно
находится прогон, который это показывает. Если поиск обошёл все состояния, его
ответ `verified` остаётся: он говорит не меньше, чем доказательство.

- Доказательство относится только к самому автомату. С
  [`adapter`](#автомат-среди-других) инварианту нужен поиск, который обошёл все
  состояния.
- Условия `temporal`, `no deadlock` и `internal events settle` всегда проверяет
  поиск.
- Правила не должны выходить за границы `Int`, а инварианты считают в
  [целых числах](#числа).
- Числа можно складывать, вычитать и сравнивать, но не умножать и не делить.
  Условие на содержимое строки или списка получит `unproved`.

Доказательство находит та же программа, что и в [`flick prove`](../proofs/), а
перед ответом его заново проходит небольшая проверяющая часть. `proved`
подходит под [`finite`](#что-требовать-в-ci) с любым числом `states`.
`flick spec replay` ищет доказательство заново, поэтому файл не может обещать
больше, чем есть в коде.

## Как проверить спецификацию в TLC

Команде `flick spec verify` не нужно ничего, кроме Flick. Чтобы её ответы
проверила программа, написанная отдельно от Flick, выгрузите спецификацию в
[TLA+](https://lamport.azurewebsites.net/tla/tla.html) и запустите TLC,
средство проверки моделей для этого языка:

```sh
flick spec export UploadSafety --out tla
cd tla
java -cp tla2tools.jar tlc2.TLC UploadSafety
```

TLC нужны Java и файл из
[его выпуска](https://github.com/tlaplus/tlaplus/releases). Flick их не
устанавливает. Для каждой спецификации команда записывает четыре
файла:

| Файл | Что в нём |
| - | - |
| `UploadSafety.tla` | состояния, шаги между ними и требования спецификации |
| `UploadSafety.cfg` | какие определения проверяет TLC |
| `UploadSafety.map.json` | какой вход стоит за каждым действием модуля и какое условие за каждым `Asked_1` |
| `UploadSafety.system.json` | то, на чём проверяется спецификация: начальное состояние, входы, сервисы, к которым обращается код, условия и их места в исходнике |

Flick обходит состояния и записывает готовый граф. Поэтому TLC найдёт ошибку в
проверке условий и `fairness`, но не в построении состояний: их он получает уже
готовыми.

- Действие называется по событию или по выбору модели, например `Do_Publish` или
  `Do_Wire_Deliver`, и TLC печатает это имя на каждом шаге. Параметр действия —
  номер входа в карте.
- Конструктор записан списком, который начинается с его имени: `<<"Failed", 3>>`.
  В имени ошибки есть её модуль, как в `<<"Shop.Client.Busy", 1>>`: в одном типе
  могут быть ошибки нескольких модулей.
- В `state` есть всё, от чего зависят следующие шаги, в `shown` — то, что видит
  условие, в `at` — номер состояния. Два входа, ведущие в одно состояние, дают
  два шага. Шаг, который не меняет состояние, но отдаёт команды, тоже считается
  шагом для `fairness`.
- Условие становится формулой, и её вычисляет TLC. Если для какой-то его части в
  TLA+ нет слова, например для остатка от деления или дробного числа, модуль
  перечисляет состояния, в которых условие выполнено по расчёту Flick. Причина
  записана в карте в поле `listed`. Так же записываются сравнение строк по порядку и
  сумма, которая не помещается в 32 бита: на них TLC останавливается.
- Требования, которые модуль выразить не может, перечислены в карте в поле
  `left`, и команда их печатает. Это условия, которые Flick не может решить, условия
  с итогом `vacuous`, те, которым нужны прогоны после `max_depth`, а также
  `no deadlock` и условия с `fairness`, если какой-то вход не пробовали. Туда же
  попадает `internal events settle`: в модуле есть шаги автомата, но нет правил
  внутри шага.
- Если поиск остановился на `max_depth`, пробовал лишь часть значений поля или не
  нашёл ни одного значения для события, в модуль попадает только часть прогонов.
  Какая именно, видно в карте по полям `max_depth`, `sampled` и `untried`, в начале
  модуля и в выводе команды. Об остальных прогонах TLC ничего не знает, и его ответ
  «ошибок нет» к ним не относится.
- Модуля не будет, если поиск остановился на `max_states`, если код автомата
  нельзя проверить, если в значении есть дробное число, символ вне ASCII или число,
  которое не помещается в 32 бита, если имя поля начинается с `_` и если шагов
  больше 100 000. Команда сообщает об этом, удаляет файлы прошлой выгрузки и
  завершается с кодом 1.
- Модуль называется так же, как спецификация. Если это слово языка TLA+ или модуль
  его библиотеки, перед именем ставится `Spec_`.

`flick inspect App.Rules --emit system` печатает список: описание каждой спецификации
модуля либо её имя и то, что не поддерживается (`unsupported`). Хеш описания меняется
вместе с автоматом, клиентом, моделями и условиями и остаётся прежним, если изменилась только вёрстка исходника. Форматы
[карты](https://flick-lang.dev/schemas/tla-v1.json) и
[описания](https://flick-lang.dev/schemas/system-v1.json) заданы схемами JSON.

### Правила вместо состояний

С опцией `--symbolic` в модуль попадают правила программы, а не её состояния, и
TLC находит состояния сам. Flick при этом ничего не обходит:

```sh
flick spec export UploadSafety --symbolic --out tla
```

| | Состояния, по умолчанию | Правила, `--symbolic` |
| - | - | - |
| Кто находит состояния | Flick | TLC |
| Какую ошибку найдёт TLC | в проверке условий и `fairness` | ещё и в том, как Flick переходит от шага к шагу |
| От чего зависит размер | от числа состояний и шагов | от кода автомата, моделей и числа входов |
| Где предел | `max_states` и 100 000 шагов | память и время, которые отведены TLC |
| Код, для которого нет формулы | его вычисляет Flick | TLC на нём останавливается, причина записана в карте в поле `stops` |
| Условие, для которого нет формулы | перечислены его состояния | попадает в `left` |

Код автомата Flick в обоих случаях читает одинаково, поэтому ошибку в самом чтении
не покажет ни один из модулей. Состояния подходят для небольшого графа и для
случая, когда нужное вам оказалось в `stops` или `left`. Правила нужны, если граф
не помещается в модуль или если проверить надо и сам обход. Если дать
`UploadSafety` 5000 попыток вместо трёх, получится 49 996 состояний. Список
занимает 17 МБ, и TLC не хватает на него 2 ГБ памяти. Правила занимают 6,5 КБ, и
TLC проверяет их за 3 секунды.

- `Decide_3(s)` — это решение автомата для входа 3 в состоянии `s`: `Accepted` со
  следующим состоянием и командами либо `Rejected` с причиной.
- `Int` за пределами 32 бит переходит через край, как и в программе. На
  произведении, которое не помещается в 32 бита, TLC останавливается с ошибкой.
- Формулы нет для деления и остатка, для типов с заданным размером, например
  `UInt8`, для `Float`, для склейки строк и их порядка, для символов вне ASCII и
  для списков длиннее 8 элементов, а если код разбирает список многими способами,
  то длиннее 4 или 3. Каждое такое место команда печатает. Дойдя до него, TLC
  завершается с ошибкой, а не с ответом «ошибок нет».
- Модели `Machine.Journal` и `Machine.Clock` — слишком большой код для одной
  формулы, поэтому для спецификации с ними выгружайте состояния. Если по правилам
  нельзя показать даже первое состояние, модуль не записывается, а код завершения
  равен 1.
- При `max_depth` запускайте TLC с `-workers 1`. Несколько потоков могут приписать
  состоянию большую глубину, чем на самом деле, и пропустить часть прогонов.
- О том, что условие `vacuous`, TLC не сообщает: обхода не было. Это покажет
  `flick spec verify`.

### Как спросить TLC одной командой

`flick spec verify --backend tlc` делает всё это для каждого условия. Вид отчёта,
коды завершения и [требования](#что-требовать-в-ci) те же, что при поиске самого
Flick:

```sh
flick spec verify UploadSafety --backend tlc --tlc ~/tla2tools.jar --out tla
```

| Параметр | Значение |
| - | - |
| `--tlc <file>` | файл `tla2tools.jar` из TLC 1.8.0, по умолчанию тот, что указан в `FLICK_TLC`. Java берётся из `PATH` или из `JAVA_HOME` |
| `--timeout <seconds>` | сколько секунд есть у TLC на одно условие, по умолчанию 300 |
| `--out <dir>` | куда сохранить модули, вывод TLC (`UploadSafety.Asked_1.log`) найденные прогоны (`UploadSafety.Asked_1.trace.json`) и отчёт `evidence.json`; без этого параметра они удаляются. Файлы прошлого запуска для этой спецификации заменяются, а ваши нет: Flick остановится, если найдёт `UploadSafety.tla`, который записал не он |

- Прогон, найденный TLC, не показывается в том виде, в каком его записал TLC.
  Автомат выполняет его заново по входам, и каждое состояние должно совпасть с
  записанным. Команды берутся у автомата: TLC их не записывает. Затем Flick сам
  проверяет условие. Если что-то не совпало, ответом будет `error` с первым
  расхождением. Оба значения видны, только если программа их показывает.
- Прогон может вечно повторять состояние: TLC указывает состояние, где больше
  ничего не происходит, или шаг, который ведёт назад. Flick проверяет, что
  `fairness` это допускает.
- Если TLC не ответил вовремя или модуль не может выразить условие, результат —
  `unknown` (в JSON — `inconclusive`). Если у Flick есть прогон, который
  опровергает ответ TLC, результат — `error`. Ни один из них не засчитывается.
- Об `internal events settle` TLC не спрашивают, и остаётся ответ самого Flick.
- В `--json` программа названа в поле `checker`: версия, SHA-256 её файла, версия
  Java и параметры. То, на что TLC ответил, можно повторить без Java:
  `flick spec replay found.json`.

Файл выпуска 1.8.0 время от времени собирают заново под тем же именем, поэтому
записывайте SHA-256 того, которым пользуетесь. В CI:

```yaml
- uses: actions/setup-java@v5
  with: { distribution: temurin, java-version: 21 }
- run: |
    curl -fsSLo tla2tools.jar https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar
    flick spec verify --backend tlc --tlc tla2tools.jar --out tla --json > evidence.json
- if: always()
  uses: actions/upload-artifact@v7
  with: { name: tlc, path: "tla\nevidence.json" }
```

### Как открыть найденное на схеме

Чтобы разобрать прогон, который нарушает условие, достаточно `evidence.json`.
Читать состояния TLC не нужно, сам TLC и Java тоже не понадобятся. Возьмём
клиент, который забывает, какая попытка текущая:

```sh
flick spec verify FaultyClient --backend tlc --out tla
```

1. Откройте `tla/evidence.json` в VS Code или скачайте этот файл из CI в каталог
   проекта и выполните **Flick: Open Result in Statechart**.
2. Откроется файл автомата, а рядом — его схема. Панель показывает первое
   нарушенное условие, его место в `spec` и шаг, на котором оно нарушено. Другое
   условие можно выбрать в списке **Результат**.
3. Выберите шаг в хронологии, чтобы увидеть его вход, ответ, состояние и команды,
   а также его правило на схеме и в коде. Здесь пятый шаг снова публикует файл,
   хотя служба ещё выполняет предыдущую команду.
4. Список **Выполняет система** передаёт те же входы клиенту, который сравнивает
   попытки, а **К первому расхождению** ведёт к причине: на четвёртом шаге он
   отклоняет ответ, который клиент с ошибкой пропускает.

Для прогона без конца сказано, какие шаги повторяются или что больше ничего не
происходит, и почему `fairness` это допускает. Ожидание шагом не считается. Каждое
состояние автомат вычисляет заново, поэтому панель сообщит и о том, что программа
с тех пор изменилась.
[Остальное на панели](../machine/#разбор-результата-или-записанного-прогона)
такое же, как для файла `flick spec verify --json`.

## Как сверить записанный прогон

Программа может следовать правилам автомата, не вызывая его `step`: например,
код старше автомата или сервис на другом языке. Такая программа может записывать
свои действия, а `flick spec trace run.trace` сверяет запись с автоматом.
Записанные команды при этом не выполняются.

Строки записи составляет `Machine.Trace`:

```flick
module App.Recorder exposing (append, first, publish)

import Machine.Trace as Trace exposing (Decided(..), Input(..), Line(..), Said(..))

/// The digest is what `flick inspect --emit machine` gives.
first : String -> String
let first digest =
  Trace.start { name = "Shop.Upload"; digest } { name = "my-uploader"; version = "1" }

/// The uploader took these bytes and has `total` now.
append : Int -> Int -> Int -> String
let append turn count total =
  Trace.line
    (Turn {
      turn
      input = Event (Shown "Append { count = \{show count} }")
      decided = Took { view = Shown "{ phase = Writing; bytes = \{show total} }"; commands = [] }
    })

/// It is about to run the second command of this turn.
publish : Int -> String -> String
let publish turn attempt = Trace.line (Sent { turn; command = 2; attempt })
```

Каждая строка — один объект JSON, и записать его можно на любом языке:

```json
{"format":"flick-machine-trace","version":1,"machine":{"name":"Shop.Upload","digest":"ba939b1a…"},"adapter":{"name":"my-uploader","version":"1"}}
{"_tag":"Turn","_0":{"turn":1,"input":{"_tag":"Event","_0":{"_tag":"Shown","_0":"Append { count = 2 }"}},"decided":{"_tag":"Took","_0":{"view":{"_tag":"Shown","_0":"{ phase = Writing; bytes = 2 }"},"commands":[]}}}}
{"_tag":"End","_0":{"turns":1,"lines":1}}
```

| Строка | Когда её пишут |
| - | - |
| `Turn` | программа приняла решение о событии или результате. В строке видимая часть нового состояния и команды по порядку либо причина отказа |
| `Undone` | программа приняла решение, но не сохранила новое состояние. В строке последний ход, о котором она знала, само решение и причина, по которой оно не сохранилось |
| `Sent` | команда сейчас будет выполнена. `attempt` — имя, которого нет у других попыток |
| `Late` | пришёл результат попытки, от которой автомат его больше не ждёт. Автомат его не получает |
| `Gap` | здесь чего-то не хватает, с причиной |
| `End` | запись полна. В строке число ходов и число строк между первой и этой |

Значения пишутся так, как их выводит `show`. Причина отказа — так, как её даёт
`step` или `try_step`: `Denied Busy` или `GuardFailed`, а `Fault` — своим именем,
`Refused (Shown "StepsExceeded")`. `Redacted "причина"` вместо `Shown`
скрывает значение. Берите значения из того, что программа знает в момент
решения. Если она вызывает `step`, чтобы заполнить запись, расхождений не будет
никогда.

Истёкшее ожидание — тоже результат: загрузчик записывает `Unknown` для этой
попытки. То, что он выяснит позже, — ещё один результат той же попытки.

| Ответ | Что он значит |
| - | - |
| `conforms` | автомат решает каждый ход так же, как программа, и каждая попытка относится к команде, которую он запросил |
| `FAIL` | первая строка с расхождением, правило для неё и входы до этого места |
| `partial` | до названной строки расхождений нет, но запись неполна: есть пропуск, скрытое значение, нет ни одного хода, строк меньше, чем было записано, или нет конца. Либо у попытки появился второй результат, пока та же команда, запрошенная ещё раз, ждёт первого |
| `stale` | отпечаток от другого автомата, поэтому сверки не было |

```text
Shop.Upload as traced-upload 1 recorded it
  FAIL      run.trace
        line 5, turn 4: command 2
        rule:     src/Shop/Upload.fl:30:3: Sealed+Publish
        recorded: Commit 1
        machine:  Commit 2
        1. Append { count = 2 }: Writing { bytes = 0 } -> Writing { bytes = 2 }
        2. Append { count = 3 }: refused as GuardFailed in Writing { bytes = 2 }
        3. Seal: Writing { bytes = 2 } -> Sealed { bytes = 2 }
        4. Publish: Sealed { bytes = 2 } -> Publishing { bytes = 2 }, emits [Audit, Commit 2]
  4 turns, 1 rejected; 0 commands, 0 sent; 0 late
```

Код выхода 0 бывает только у `conforms`. У файла, который не является записью
или противоречит сам себе, код выхода 2. Шаги расхождения — это то, что посылает
[сценарий](#сценарии), поэтому из них можно его составить. `replay` снова читает
запись из её файла, поэтому не перемещайте его.

Ответ относится к этому прогону в том виде, в каком о нём рассказала программа.
Он не говорит ни о других прогонах, ни о том, что программа сделала и не
записала. `Sent` не показывает, что команда подействовала. Попытки, судьбу
которых не решил ни один записанный результат, команда перечисляет. Порядок строк
`Sent` она не сверяет с порядком команд. Запись начинается с первого состояния
автомата. Сохранено ли решение, известно только со слов программы: `Undone`
говорит, что нет, и сверяется в том состоянии, в котором решение принято.

[`examples/traced-upload`](https://github.com/bondiano/flick-lang/tree/main/examples/traced-upload)
записывает настоящую загрузку: переименование, которого не дождались, проверку
диска, вторую попытку и запоздалый ответ на первую. Строки можно отдавать и
[во время работы](../machine/#наблюдение-за-работающей-программой).

### Все прогоны программы, которая следует автомату

Запись — это один прогон. Чтобы спросить обо всех, запишите шаги программы как
[систему](#автомат-среди-других), без эффектов, и пусть каждый шаг несёт то, что
видно другим: о чём попросили и что решено, команды по порядку, чей ответ
принят. Рядом держите состояние автомата. Видимому шагу должен соответствовать
шаг автомата, который показывает то же самое, а остальные шаги ничего там не
меняют. Тогда спецификация коротка:

```text
invariant "every step has a match" on state = state.why == Matched
invariant "what is hidden comes to an end" on state = state.quiet < 6
```

`why` — причина у первого шага, которому ничего не соответствует, а контрпример
показывает путь к нему. Второе условие считает скрытые шаги подряд. У программы,
которая молча пробует снова и снова, соответствие есть у каждого шага, и ни одна
конечная запись её ошибку не покажет. Поэтому обещание условия `temporal` об
автомате становится обещанием программы только там, где скрытые шаги
заканчиваются, и при `fairness` самой программы.

Так устроены `Shop.Model`, `Shop.Related` и `Shop.Rules` того же примера: рядом с
верным вариантом там восемь неверных программ и дисков. Модель написана по
программе вручную, так что её проверка — не проверка программы. Что доказано,
что только испытано и что предполагается о диске, перечисляет
[документ о симуляции](https://github.com/bondiano/flick-lang/blob/main/docs/formal/adapter-simulation.md).

## В редакторе

Автодополнение предлагает слова, которые могут стоять на этом месте, а после
`complete` — команды, которым сценарий дал имена. Подсказка объясняет эти слова,
а на событии, состоянии или команде показывает тип. Переход к определению
открывает автомат. Имён автомата автодополнение не предлагает.

## Что нельзя проверить

У части кода нет [описания](../machine/#чтение-правил): у функции класса, у
внешней функции и того, что библиотека строит на ней, как `String.length`, у
цикла и у функции, которая вызывает себя, а среди её аргументов нет известного,
который меняется от вызова к вызову. Сценарий или инвариант, которому нужен такой код, не проходит. Он
пишет `cannot check` и показывает вызов. Ни одна из команд не выполняет этот
код, чтобы узнать ответ. Если такой код есть в правиле, каждый инвариант
получает ответ `unknown`, кроме тех, для которых поиск нашёл нарушение.

Функция с `@native` читается по её телу на Flick. То, что `@native` делает то
же самое, — [обещание](../ffi/) автора функции.

Значение, которое занимает больше 100 МБ памяти, дальше не вычисляется.

Автомату из пакета нужна строка `publish model` в блоке. Без неё правила
остаются в пакете, и команда об этом говорит.
