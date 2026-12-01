---
title: "FLICK-T094"
---

An exported or recursive `type let` needs its kind written in a kind
signature `type F : K`. An exported binding's kind is part of the module's
interface, and a recursive binding's kind cannot come from its own body. A
private binding that is not recursive may leave its kind to be inferred.

```flick fail T094
module Truths exposing (Truth(..), Not)

kind Truth = Yes | No

type let Not x =
  match x with
  | Yes -> No
  | No -> Yes
```

Write the kind signature:

```flick
module Truths exposing (Truth(..), Not)

kind Truth = Yes | No

type Not : Truth -> Truth
type let Not x =
  match x with
  | Yes -> No
  | No -> Yes
```
