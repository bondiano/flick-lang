---
title: "FLICK-T096"
---

A type here is a type-level computation that does not reduce to a type the
checker can compare. Either it applies a primitive outside its domain, such
as a division by zero or a number past the 64-bit range, or it applies a
`type let` of another module: this compiler reduces a type-level function
only in the module that declares it, until interfaces carry the bodies.

```flick fail T096
type Tag (n : Nat) = Tag

halves : Tag (1 / 0) -> Unit
let halves _ = ()
```

Write an index the computation can reach, or the type it stands for:

```flick
type Tag (n : Nat) = Tag

halves : Tag (4 / 2) -> Unit
let halves _ = ()
```
