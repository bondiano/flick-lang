---
title: "User interfaces"
---

A Flick component has an initial Model, a message type, a pure update function and a view. Add the `ui` package to your dependencies. Put an element with id `app` on the page to run this counter.

```flick
module Main exposing (main)

import Ui.Browser as Browser
import Ui.Core as Core
import Ui.Node as N

type Msg = Increment

update : Int -> Msg -> Core.Next Int Never
let update count Increment = Core.stay (count + 1)

view : Int -> N.Node Msg
let view count = N.button [N.on_click Increment] [N.text (show count)]

main : Unit ->{IO, Async} Unit
let main () =
  Browser.mount "app" { name = "Counter"; init = 0; update; view }
```

Each click sends `Increment`. The update returns a new count. The browser patches the text of the same button. `Never` means this program has no commands.

## Commands and lifetime

Use `Core.with_cmd model command` when the host needs to perform work. Keep IO in the command interpreter. `Ui.Browser.mount_with` takes the element id, a function from command to asynchronous message and the program. Cancelling the owning fiber closes the root. Late inputs cannot reach a closed root.

Choose `Exhaust`, `Latest`, `Queue n` or `Concurrent n` when declaring a managed command. `Latest` cancels the previous invocation, while `Exhaust` ignores a new start until the current invocation finishes. Use positive capacities. `Ui.Store` scopes shared state and services to a root or child lifetime.

## Views and rendering

Use `N.keyed` with a stable item id to preserve focus when a list changes order. `Ui.Html.render` returns escaped markup or a validation error. `Ui.Web.application` pairs a program with its Model schema, and `Ui.Web.Root.render` writes an independent snapshot and markup for each root. Keep secrets out of the Model you serialize.

The `ui` block opens the markup vocabulary locally. Multiple expressions after its local bindings become siblings.

```flick
module App.Title exposing (title)

import Ui exposing (Ui, plugin ui)

title : String -> Ui
let title name = ui {
  heading (text name)
  paragraph (text "Welcome")
}
```

See [forms](../form/), [routes](../route/) and the [portable UI contract](../../contributing/portable-ui-contract/).
