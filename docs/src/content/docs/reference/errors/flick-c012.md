---
title: "FLICK-C012"
---

The compiler solves `Record.HasField`, `Lacks`, `Remove`, `Project`,
`UnionDisjoint`, `Overlay`, `Map`, `Labels`, and `AllFields`.
For `AllFields p r`, provide an instance of `p` for each field type. The
compiler builds the visitor dictionary from those instances.
Records and tuples also share their `Eq`, `Ord`, `Hash`, and `Show` instances
with every alias of the same form. Declare a nominal type to give it its own instance.
The classes `Numeric` and `Iterable` are closed: their instances are the
built-in ones, since the compiler emits their operations and `for` loops
directly.

```flick
type User = User { name : String }

instance Show User =
  show : User -> String
  let show user =
    match user with
    | User fields -> fields.name
```
