---
title: "FLICK-R021"
---

The module belongs to an official package that the manifest does not
declare. A module reaches `Duration` of `std`, `Http.Server` of `void-http` or
`Cli` of `cli` only when the `flick.toml` of its project, or of its package,
names that package in `[dependencies]`; so does `Monoids`, which left the
compiler for `std`. The safe fix adds the release of the package that
matches this compiler:

```toml
[dependencies]
std = "0.5.0"
```

Then import `Monoids` as any module of a package,
`import Monoids exposing (Sum(..))`, and `fold_map Sum [1, 2, 3]` checks.

What an official package's plugin gives belongs to the package too: a block
such as `ui { … }` of `ui`, `cli` of `cli` or `server fn` of `void-rpc`, a derive
such as `deriving Cli.Value`, and a runner such as `Runner.Cloudflare` of
`void-http`. The same fix declares the package. `result { … }` belongs to the
language and needs no package.
