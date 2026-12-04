---
title: "FLICK-T102"
---

A type constructor such as `Option` can be applied and also matched: the
checker takes `Option a` apart into `Option` and `a`. A type-level function
can only be applied, since its result does not show what it was applied to.
So a function goes wherever a function is expected, and a constructor too,
but where a declared type matches its parameter, as `Box` does with
`f Int`, only a constructor goes.

```flick fail T102
type Box f = Box (f Int)

type Wrap : (Type -> Type) -> Type
type let Wrap f = Box f
```

Pass a type constructor, or an alias of one:

```flick
type Box f = Box (f Int)

type alias Opt = Option

held : Box Opt -> Unit
let held _ = ()
```
