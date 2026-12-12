---
title: "FLICK-S019"
---

`let!` is a REPL-only binding form (`let! <pattern> = <expr>`) that runs the
effects of an expression, awaits a task result, and binds the pure result in
the interactive session. It cannot be used in a `.fl` source file.

Inside a function or `main`, effects are called directly with plain `let`:

```flick fail S019
module App.Example exposing (x)

let! x = 1 + 2
```

Bind with plain `let` inside a function or `main` instead:

```flick
module App.Example exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let message = "hello"
  Platform.stdout_line message
```
