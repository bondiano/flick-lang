---
title: "FLICK-T001"
---

A name in a type or expression must be in scope. Check its spelling and
imports. If several names are equally close, the compiler offers up to three
separate corrections. With `import NonEmpty as NE`, a call to `head xs`
can be written as `NE.head xs`. The compiler suggests the imported name
before offering to define a new function.

For a type such as `NonEmpty Int`, the editor can add
`import NonEmpty exposing (NonEmpty)` or extend an existing import.
If no visible module exports the type, the editor can create a declaration
with the right number of parameters. For `Page User` it suggests `type Page a`.

Qualified names can also refer to built-in modules such as `Ref` and
`String`, or to a service in scope such as `Users.get`. A type variable
used in a `type` declaration must be one of its parameters.

```flick
type alias Pair a b = (a, b)  // `b` is a parameter, so it may be used

total : List Float -> Float
let total = List.sum
```
