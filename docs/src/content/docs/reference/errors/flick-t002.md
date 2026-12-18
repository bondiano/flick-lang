---
title: "FLICK-T002"
---

A type is used where a type of another kind is expected. `Eff` takes a service
row, an error row and a type: `Eff Unit Unit a` is rejected because `Unit` is a
`Type`, not a row. Service rows, error rows and capture rows are different kinds
and do not mix; an error row holds only types declared with `error`; a type
constructor takes as many arguments as its kind allows.

```flick ignore
# service Users =
#   get : UserId ->{; NotFound} User
#   touch : UserId ->{} Unit
# type UserId = UserId String
# type User = User { name : String }
# type error NotFound = NotFound String
load : UserId -> Eff {Users} {NotFound} User   // not `Eff Unit Unit User`
```

A quantified constraint is a constraint too, so its head must be a class
applied to types, never another quantified constraint. Quantify all the
variables in one `forall` and gather the premises in front of the head:

```flick fail T002
module App.Nested exposing (..)

nested : (forall a. Eq a => forall b. Show b => Eq (f a b)) => f Int Int -> Bool
let nested _ = true
```

The error has a safe fix that writes the flat form, `forall a b. (Eq a, Show b) => Eq (f a b)`.
It is offered only when no inner variable shares the name of an outer
variable or of a type an outer premise names, so the flat form means the
same:

```flick
module App.Flat exposing (..)

flat : (forall a b. (Eq a, Show b) => Eq (f a b)) => f Int Int -> Bool
let flat _ = true
```
