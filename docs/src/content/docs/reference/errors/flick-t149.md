---
title: "FLICK-T149"
---

Flick infers self-recursion and mutual recursion between top-level
functions. Run `flick check --fix --only T149` to remove redundant
`rec` markers and unwrap redundant `rec { … }` groups.

```flick keep
factorial : Int -> Int
let rec factorial n = if n <= 1 then 1 else n * factorial (n - 1)
```

The same function after the fix:

```flick
factorial : Int -> Int
let factorial n = if n <= 1 then 1 else n * factorial (n - 1)
```

Keep `let rec` when a local function needs to call itself and an outer
binding has the same name. The fix leaves that binding and `type let rec`
alone.
