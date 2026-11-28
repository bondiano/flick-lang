---
title: "FLICK-S019"
source_hash: "4adfb5e062ef9185"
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

main : Unit ->{Host.Console} Unit
let main () =
  let message = "hello"
  Platform.stdout_line message
```
