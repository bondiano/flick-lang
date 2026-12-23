---
title: "FLICK-T143"
---

A value that `Redacted.reveal` let out reaches the message of `Log.info`,
`Log.warn`, `Log.error`, `Log.debug` or `Log.write`. `Redacted` keeps a
secret out of logs because `show` prints it as `<redacted>`, and a revealed
one is an ordinary value. The report names the call that reveals the secret
and each `let` it passes through, never the value.

The secret is followed inside one function: given to the call directly or
through a pipe, bound with `let`, joined with `++`, or written in a hole of
a string. Nothing else is followed, so these are not reported:

- a revealed value passed to another function, returned from one, or held in
  a record, a list or a cell;
- a value chosen by `if` or `match`, or bound by a pattern or `<-`;
- a log reached otherwise: `Host.Console`, `Logger.write_effect`, a `foreign`
  binding, or a function that calls `Log` with its parameter.

Log `show` of the `Redacted` value, or leave it out. There is no automatic fix:
only you know what the message has to say.

```flick
module App.Example exposing (report)

import Log exposing (Log)
import Redacted

report : Redacted String ->{Log} Unit
let report secret =
  let token = Redacted.reveal secret
  Log.info "Authorization: Bearer \{token}"
```

Write:

```flick
module App.Example exposing (report)

import Log exposing (Log)

report : Redacted String ->{Log} Unit
let report secret = Log.info "Authorization: Bearer \{show secret}"
```
