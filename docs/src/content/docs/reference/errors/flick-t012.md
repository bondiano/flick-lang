---
title: "FLICK-T012"
---

Only functions can be recursive. A dependency cycle involving a value
would require evaluating the value while it is being defined.

```flick
# countdown : Float -> List Float
let countdown n =
  if n <= 0 then [] else [n] ++ countdown (n - 1)
```
