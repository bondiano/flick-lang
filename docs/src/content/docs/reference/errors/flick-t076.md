---
title: "FLICK-T076"
---

`~` marks the parameter of a function that takes its argument as a
computation, `~(Eff r e a)`: at a call, a direct runtime call written as that
argument is passed unstarted, as `task { … }` would pass it, so the function
decides when it runs. The marker belongs only left of a `->`, and only on a
parameter of type `Eff`.

```flick
import Effect

or_die_int : ~(Eff r e Int)^c ->{r} Int
let or_die_int = Effect.or_die _
```
