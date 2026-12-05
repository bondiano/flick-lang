---
title: "FLICK-T095"
---

A type-level expression computes types and indices while the program is
checked, so it can use only type-level names: types, the members of a
`kind`, other `type let` bindings and the parameters and locals it binds.
A term function, a value or a constructor of a term type runs only when the
program does, and is an error there.

```flick fail T095
kind Truth = Yes | No

flip : Int -> Int
let flip = identity

type Not : Truth -> Truth
type let Not x = flip x
```

A type-level function is declared with `type let` and capitalized:

```flick
kind Truth = Yes | No

type Not : Truth -> Truth
type let Not x =
  match x with
  | Yes -> No
  | No -> Yes
```
