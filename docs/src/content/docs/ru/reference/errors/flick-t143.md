---
title: "FLICK-T143"
source_hash: "3233cf586e65bb8c"
---

Значение, которое открыл `Redacted.reveal`, попадает в сообщение `Log.info`,
`Log.warn`, `Log.error`, `Log.debug` или `Log.write`. `Redacted` не пускает
секрет в журнал, потому что `show` печатает его как `<redacted>`, а
открытое значение — самое обычное. Сообщение указывает вызов, который
открыл секрет, и каждый `let` на его пути, но не само значение.

Секрет прослеживается внутри одной функции: он передан вызову прямо или
через конвейер, связан через `let`, присоединён через `++` или записан в
строке как `\{…}`. Больше ничего не прослеживается, поэтому не сообщается:

- об открытом значении, которое передано другой функции, возвращено из неё
  или лежит в записи, списке или ячейке;
- о значении, которое выбрано через `if` или `match` либо связано образцом
  или `<-`;
- о журнале, до которого добрались иначе: через `Host.Console`,
  `Logger.write_effect`, привязку `foreign` или функцию, которая передаёт
  свой параметр в `Log`.

Запишите в журнал `show` от значения `Redacted` или не пишите его вовсе.
Автоматического исправления нет: что должно быть в сообщении, знаете
только вы.

```flick
module App.Example exposing (report)

import Log exposing (Log)
import Redacted

report : Redacted String ->{Log} Unit
let report secret =
  let token = Redacted.reveal secret
  Log.info "Authorization: Bearer \{token}"
```

Напишите:

```flick
module App.Example exposing (report)

import Log exposing (Log)

report : Redacted String ->{Log} Unit
let report secret = Log.info "Authorization: Bearer \{show secret}"
```
