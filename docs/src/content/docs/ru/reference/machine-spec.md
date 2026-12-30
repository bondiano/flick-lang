---
title: "Спецификации автоматов"
source_hash: "e1a1aa7134e01614"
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
результат: его принимает только `complete`.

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
автомат принял результат и других не ждёт, судьба команды решена. Второй
результат — запоздалый: сценарий отвергает его до того, как его увидит автомат,
и это можно проверить через `expect rejected`.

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
| `max_states 5000` | 10000 состояний; если их больше, ответ — `unknown` |
| `event_domain Append.count = [1, 2]` | все значения типа, если их не больше 1000 |

Поиск сам находит все значения `Bool`, `Unit`, а также кортежей, записей и типов
из них, если тип не содержит самого себя. Числу, строке и списку нужен
`event_domain`: он называет поле события или результата команды. У данных без
имён полей такого имени нет, поэтому дайте его: `Failed { code : Int }`.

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
| `flick spec replay <файл>` | проверяет, что записанное командой `verify --json` всё ещё верно |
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

`flick spec verify --json > found.json` пишет запись о каждом инварианте. Код
выхода тот же, что у `verify`. В записи две части:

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

Поля «проверка прошла» нет: в файле может быть написано что угодно.
`flick spec replay found.json` сверяет `claim` с нынешним проектом и повторяет
проверку: проходит шаги контрпримера или повторяет поиск. О записи команда пишет
`same` или называет, что не совпало. Файл другой версии, с неизвестным полем или
с противоречивыми частями она отвергает с кодом выхода 2.

Поиск исходит из того, что любой результат любой команды может прийти в любом
состоянии: об этом говорит `any-completion-any-time`. Поэтому контрпримеру может
быть нужен результат, который там никогда не приходит.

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
