---
title: "Спецификации автоматов"
source_hash: "88b9fd389b5508a5"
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
| `send Publish expect rejected Unhandled` | отвергает именно по этой: `Unhandled`, `GuardFailed`, `Terminal` или `(Denied reason)` |
| `complete first OutcomeUnknown` | принимает этот результат команды с именем `first`; `expect rejected` можно писать и здесь |
| `expect commands [Audit, Commit 2 as first]` | последний вход потребовал ровно эти команды в этом порядке |
| `expect phase Writing` | автомат в этом состоянии |
| `expect state.bytes == 2` | условие верно для того, что показывает `observe` |

Отвергнутый вход не меняет состояние и не требует команд. Первая строка,
которая не прошла, завершает сценарий.

`as first` даёт команде имя, а `complete first` сообщает, что с ней стало.
Результат должен быть из тех, что `completion` объявляет для этой команды. Когда
автомат принял результат и других не ждёт или просит ту же команду снова, судьба
команды решена. Второй результат — запоздалый: сценарий отвергает его до того,
как его увидит автомат, и это можно проверить через `expect rejected`.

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
`verified`.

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

## Числа

Автомат считает так же, как программа: его `Int` переполняется по кругу. Условие
спецификации вычисляется над всеми целыми числами. Поэтому
`state.count + 1 > state.count` верно всегда, а `state.count >= 0` не проходит,
если автомат прибавил единицу к наибольшему `Int`.

## Команды

| Команда | Что делает |
| - | - |
| `flick spec test [имена]` | прогоняет сценарии названных спецификаций или всех в проекте |
| `flick spec verify [имена]` | ищет состояние или шаг, нарушающие инвариант |
| `flick spec trace <файл>` | сверяет [запись программы](#как-сверить-записанный-прогон) с её автоматом |
| `flick spec replay <файл>` | проверяет, что записанное командой `verify --json` или `trace --json` всё ещё верно |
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

Код выхода — 0, если прошло всё, 1, если что-то не прошло, и 2, если проект не
компилируется или такой спецификации в нём нет.

## Как сохранить найденное

`flick spec verify --json > found.json` пишет запись о каждом инварианте, а
`flick spec trace --json` — о записанном прогоне. Код выхода тот же, что и без
`--json`. В записи две части:

- `claim` говорит, о чём она: отпечатки автомата и условия, версия их смысла и
  допущения. Перенос и переименование кода отпечатков не меняют, а правка
  охраны, вспомогательной функции или условия — меняет.
- `evidence` говорит, что было сделано. Это определяет поле `kind`:

| `kind` | Что внутри |
| - | - |
| `finite-graph` | размер и отпечаток состояний и шагов; других состояний нет |
| `bounded-search` | то же, `max-depth`, если поиск остановила эта граница, и значения, которые получили поля из `sampled` |
| `counterexample` | каждый шаг: номер, вход, переход, команды, состояние до и после |
| `inconclusive`, `unsupported`, `error` | почему ничего не известно |
| `trace`, `partial-trace`, `divergence` | что показывает [записанный прогон](#как-сверить-записанный-прогон) и кто его записал |

Поля «проверка прошла» нет: в файле может быть написано что угодно.
`flick spec replay found.json` сверяет `claim` с нынешним проектом и повторяет
проверку: проходит шаги контрпримера или повторяет поиск. О записи команда пишет
`same` или называет, что не совпало. Спецификация, которую не удалось прочитать,
попадает в файле в `unread`, и такой файл `replay` не пропускает. Файл другой
версии, с неизвестным полем или с противоречивыми частями команда отвергает с
кодом выхода 2.

Поиск исходит из того, что любой результат любой команды может прийти в любом
состоянии: об этом говорит `any-completion-any-time`. Поэтому контрпримеру может
быть нужен результат, который там никогда не приходит.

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
| `Sent` | команда сейчас будет выполнена. `attempt` — имя, которого нет у других попыток |
| `Late` | пришёл результат попытки, у которой он уже есть. Автомат его не получает |
| `Gap` | здесь чего-то не хватает, с причиной |
| `End` | запись полна. В строке число ходов и число строк между первой и этой |

Значения пишутся так, как их выводит `show`. `Redacted "причина"` вместо `Shown`
скрывает значение. Берите значения из того, что программа знает в момент
решения. Если она вызывает `step`, чтобы заполнить запись, расхождений не будет
никогда.

Истёкшее ожидание — тоже результат: загрузчик записывает `Unknown` для этой
попытки. То, что он выяснит позже, — ещё один результат той же попытки.

| Ответ | Что он значит |
| - | - |
| `conforms` | автомат решает каждый ход так же, как программа, и каждая попытка относится к команде, которую он запросил |
| `FAIL` | первая строка с расхождением, правило для неё и входы до этого места |
| `partial` | до названной строки расхождений нет, но запись неполна: есть пропуск, скрытое значение, строк меньше, чем было записано, или нет конца. Либо у попытки появился второй результат, пока другая попытка той же команды ждёт первого |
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
автомата и не говорит, сохранила ли программа состояние после решения.

[`examples/traced-upload`](https://github.com/bondiano/flick-lang/tree/main/examples/traced-upload)
записывает настоящую загрузку: переименование, которого не дождались, проверку
диска, вторую попытку и запоздалый ответ на первую.

## В редакторе

Автодополнение предлагает слова, которые могут стоять на этом месте, а после
`complete` — команды, которым сценарий дал имена. Подсказка объясняет эти слова,
а на событии, состоянии или команде показывает тип. Переход к определению
открывает автомат. Имён автомата автодополнение не предлагает.

## Что нельзя проверить

У части кода нет [описания](../machine/#чтение-правил): у рекурсивной функции,
функции класса, внешней функции и того, что библиотека строит на них, как
`List.any`. Сценарий или инвариант, которому нужен такой код, не проходит. Он
пишет `cannot check` и показывает вызов. Ни одна из команд не выполняет этот
код, чтобы узнать ответ. Если такой код есть в правиле, каждый инвариант
получает ответ `unknown`, кроме тех, для которых поиск нашёл нарушение.

Функция с `@native` читается по её телу на Flick. То, что `@native` делает то
же самое, — [обещание](../ffi/) автора функции.

Автомату из пакета нужна строка `publish model` в блоке. Без неё правила
остаются в пакете, и команда об этом говорит.
