---
title: "FLICK-T004"
---

Exported functions, entry points (`main`, `tests`), `foreign` declarations, and
functions with `@native` overrides must carry a full signature right above
their `let`, including functions obtained by partial application. Under the
default `[lint] require-signatures = "exported"`, private top-level functions
and local recursive functions may omit their signature and have their type
inferred (except when GADT refinement requires `FLICK-T057` or polymorphic
recursion requires an explicit `forall` under `FLICK-T015`). Setting
`[lint] require-signatures = "all"` in `flick.toml` requires signatures on
every top-level function and recursive local function as well. Instance methods take
their signature from the class. The signature states every argument type, the
result and the effect of each arrow; the body is checked against it.

```flick
greet : String -> String -> String
let greet prefix name =
  "\{prefix}, \{name}"

hello : String -> String
let hello = greet "Hello"
```
