---
title: "FLICK-T113"
---

`@inline` asks about a call of a Flick function, so it belongs before a
top-level function with a body: a `let` with parameters, of a function type,
a `let rec`, or one in a `rec { … }` group. A hint before a value that is no
function, a type, a class, an instance, a service, a module type, a record field,
a constructor or a `foreign` declaration, which has no Flick body, is
reported. A function whose `@native` override replaces its body for some
targets keeps its Flick body for the others and may carry a hint.

```flick fail T113
module App.Example exposing (limit)

@inline
limit : Int
let limit = 10
```

Drop the hint, or put it before a function:

```flick
module App.Example exposing (limit)

@inline
limit : Unit -> Int
let limit () = 10
```
