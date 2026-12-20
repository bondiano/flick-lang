---
title: "FLICK-T122"
---

`DeepImmutable a` holds when no value of `a` reaches mutable storage: no
`mut` or `atomic` field, `Ref` cell, `Local` handle or `Owned` record,
directly or inside a list, tuple, record or constructor. A function or a
computation is not `DeepImmutable`, because its type does not show what it
captures. A type without a body has the capabilities its module
publishes, and an opaque type has those of its representation. The
compiler derives `DeepImmutable`; a program cannot declare an instance of
it (`FLICK-C012`). The error names the path from the value to the mutable
part.

```flick fail T122
module App.FrozenTree exposing (..)

need_frozen : DeepImmutable a => a -> Unit
let need_frozen _ = ()

type Tree = Leaf | Node Tree (Ref Int) Tree

freeze : Tree -> Unit
let freeze tree = need_frozen tree
```

Keep the snapshot immutable, and read the cell before building it:

```flick
module App.FrozenSnapshot exposing (..)

need_frozen : DeepImmutable a => a -> Unit
let need_frozen _ = ()

type Tree = Leaf | Node Tree Int Tree

freeze : Tree -> Unit
let freeze tree = need_frozen tree
```
