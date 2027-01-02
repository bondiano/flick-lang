---
title: "Routes"
---

Derive a single URL parser and printer for server requests, links and browser history.

```flick
module App.Pages exposing (..)

import Ui.Router as Router
import Ui.Node as N

type Page =
  | Home
  | User Int
  | Search { q : String; page : Option Int }
  deriving Eq, Show, Schema, Url

initial : Router.Model Page
let initial = Router.request Page.url "/user/42"

profile : N.Node (Router.Msg Page)
let profile = Router.link Page.url (User 7) [N.text "Profile"]
```

`Router.request` returns the canonical address and `Some (User 42)`. Unmatched URLs give `None`. The fields of `Search` represent query values.

`Router.update Page.url` maps `Navigate`, `Replace`, `Back` and `Forward` to history commands. The host confirms the change with `Location`. Connect the browser through `@flick-lang/runtime/browser/history`. A regular same-origin click changes the route. Modified clicks still open a separate tab.

Give every visit its own store and close it on the visit signal's abort event. `Ui.Router.Load.start` requests data once. Serialize its finished state for hydration. `visit` starts the next generation when the address changes. `finish` ignores replies from earlier generations.
