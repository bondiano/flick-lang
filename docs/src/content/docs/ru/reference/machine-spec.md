---
title: "Спецификации автоматов"
source_hash: "0ce4e50fcbdd0816"
---

Блок `spec` говорит, что должен делать [автомат](../machine/), отдельно от
правил, которые это задают. `flick spec test` прогоняет его сценарии по этим
правилам. Правила берутся из проверенного кода, поэтому команда не собирает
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

## Числа

Автомат считает так же, как программа: его `Int` переполняется по кругу. Условие
спецификации вычисляется над всеми целыми числами. Поэтому
`state.count + 1 > state.count` верно всегда, а `state.count >= 0` не проходит,
если автомат прибавил единицу к наибольшему `Int`.

## Команды

| Команда | Что делает |
| - | - |
| `flick spec test [имена]` | прогоняет сценарии названных спецификаций или всех в проекте |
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

## В редакторе

Автодополнение предлагает слова, которые могут стоять на этом месте, а после
`complete` — команды, которым сценарий дал имена. Подсказка объясняет эти слова,
а на событии, состоянии или команде показывает тип. Переход к определению
открывает машину. Имён машины автодополнение не предлагает.

## Что нельзя проверить

У части кода нет [описания](../machine/#чтение-правил): у рекурсивной функции,
функции класса, внешней функции и того, что библиотека строит на них, как
`List.any`. Сценарий, которому нужен такой код, не проходит. Он пишет
`cannot check` и показывает вызов. Ни одна из команд не выполняет этот код,
чтобы узнать ответ.

Функция с `@native` читается по её телу на Flick. То, что `@native` делает то
же самое, — [обещание](../ffi/) автора функции.

Автомату из пакета нужна строка `publish model` в блоке. Без неё правила
остаются в пакете, и команда об этом говорит.
