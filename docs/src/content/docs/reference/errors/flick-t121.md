---
title: "FLICK-T121"
---

Several execution owners may hold one value at once only when none of them
can change what another reads, except through an atomic operation.
`Share a` holds when a value of `a` can be duplicated and its only mutable
state is `atomic` fields whose payload is `Share`. A record with an
ordinary `mut` field is not `Share`, even when another of its fields is
atomic. An `Owned` record is exclusive and moves instead, and a `Ref` cell
or a `Local` handle is never shared. A function or a computation is not
`Share`, because its type does not show what it captures. The compiler
derives `Share`; a program cannot declare an instance of it
(`FLICK-C012`). The error names the path from the value to the part that
cannot be shared.

```flick fail T121
module App.ShareMixed exposing (..)

need_share : Share a => a -> Unit
let need_share _ = ()

type alias Stats = { atomic hits : Int; mut last : String }

publish : Stats -> Unit
let publish stats = need_share stats
```

Keep the state that several owners update in atomic fields:

```flick
module App.ShareAtomic exposing (..)

need_share : Share a => a -> Unit
let need_share _ = ()

type alias Stats = { atomic hits : Int; name : String }

publish : Stats -> Unit
let publish stats = need_share stats
```
