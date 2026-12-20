---
title: "FLICK-T039"
---

A function takes more parameters than `[lint] max-params` in `flick.toml`.
The default is 4, so the fifth parameter triggers a warning. A callback
counts as one parameter. For a `foreign` binding, the compiler counts the
arguments passed to the host, respecting an explicit `arity`.

```flick fail T039
configure : String -> String -> String -> Int -> Bool ->{IO} Unit
foreign effect configure from "./server.js" "configure"
```

Group related parameters into a record so callers can name each field.
For a foreign function, update the host adapter to accept the record too.

```flick
type alias Server = {
  host : String
  user : String
  database : String
  port : Int
  tls : Bool
}

configure : Server ->{IO} Unit
foreign effect configure from "./server.js" "configure"
```

Set `max-params = 3` for a stricter limit or `max-params = 6` for a higher
one under `[lint]`. The limit must be a positive integer. To disable the
warning, use `allow = ["FLICK-T039"]`.
