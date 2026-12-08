---
title: "FLICK-R021"
---

The module belongs to an official package that the manifest does not
declare. A module reaches `Duration` of `std`, `Http.Server` of `http` or
`Cli` of `cli` only when the `flick.toml` of its project, or of its package,
names that package in `[dependencies]`; so does `Monoids`, which left the
compiler for `std`. The safe fix adds the release of the package that
matches this compiler:

```toml
[dependencies]
std = "0.3.0"
```

Then import `Monoids` as any module of a package,
`import Monoids exposing (Sum(..))`, and `fold_map Sum [1, 2, 3]` checks.
