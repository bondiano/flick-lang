---
title: "FLICK-T117"
---

An `Owned` record is exclusive: the binding that holds it is the only way to
reach its storage, and handing it off moves all of it. Its fields therefore
cannot reach mutable storage that other bindings can alias: an ordinary
mutable record, a `Local` handle or a `Ref` cell, directly or inside a list,
tuple, record or constructor. A storage literal or a mutable record spread
whose type is `Owned` with such a field is rejected, whatever value fills
it. A spread that copies such a field would also leave one inner record
shared by two owners. A signature or annotation that names such an `Owned`
type is rejected too, and so is a use of a generic function that fixes a
type variable so that its `Owned` type would hold such a field. Opaque
standard library handles over mutable state, such as `SynchronizedRef`, do
not show that state in their types and are not covered yet.

```flick fail T117
module App.SharedInner exposing (..)

type alias Cell = { mut x : Int }

pack : Cell ->{Alloc} Owned { mut inner : Cell }
let pack c = { inner = c }
```

Keep immutable data in the owner, or make the inner record an owner of its
own: a nested `Owned` field is moved in and cannot be read out as an alias.

```flick
module App.OwnedInner exposing (..)

type alias Cell = { mut x : Int }

pack : Owned Cell ->{Alloc} Owned { mut inner : Owned Cell; mut n : Int }
let pack c = { inner = c; n = 0 }
```
