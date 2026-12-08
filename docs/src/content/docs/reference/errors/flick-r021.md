---
title: "FLICK-R021"
---

The module belongs to an official package that the project does not
declare. `Monoids`, for one, left the compiler for `std`: a project reaches
it only when `flick.toml` names `std` in `[dependencies]`. The safe fix adds
the release of `std` that matches this compiler:

```toml
[dependencies]
std = "0.3.0"
```

Then import the module as any module of a package,
`import Monoids exposing (Sum(..))`, and `fold_map Sum [1, 2, 3]` checks.
