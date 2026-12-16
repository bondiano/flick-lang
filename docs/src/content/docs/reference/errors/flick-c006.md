---
title: "FLICK-C006"
---

An instance belongs in the package that defines the class or the outer
nominal type of its first argument. For the standard classes `Into`, `From`
and `TryInto`, either the source or the target package can declare it.

A package defining `UserId` can declare `Into String UserId`. For
`Into String (List UserId)`, the outer target is `List`. A nested type, a
transparent alias of a foreign type or the error argument of `TryInto`
grants no ownership. Move the declaration to an eligible package or wrap
the type in a new nominal type of your own.

```flick
# type ExternalId = ExternalId Float
# hash_external : ExternalId -> Int
# let hash_external id = 0
# instance Eq LocalExternalId =
#   eq : LocalExternalId -> LocalExternalId -> Bool
#   let eq a b = a == b
type LocalExternalId = LocalExternalId ExternalId

instance Hash LocalExternalId =
  hash : LocalExternalId -> Int
  let hash = fun
    | LocalExternalId raw -> hash_external raw
```
