---
title: "FLICK-S019"
source_hash: "fb757f72e40290a8"
---

`let!` — это форма связывания только для REPL (`let! <pattern> = <expr>`),
которая исполняет эффекты выражения, дожидается результата задачи и связывает
чистое значение в интерактивной сессии. Её нельзя использовать в исходном файле
`.fl`.

Внутри функции или `main` эффекты вызываются напрямую с обычным `let`:

```flick fail S019
module App.Example exposing (x)

let! x = 1 + 2
```

Используйте обычный `let` внутри функции или `main`:

```flick
module App.Example exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let message = "hello"
  Platform.stdout_line message
```
