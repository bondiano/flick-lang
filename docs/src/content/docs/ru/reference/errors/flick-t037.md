---
title: "FLICK-T037"
source_hash: "d6d7e9f4d878af6a"
---

`if`, `match`, `fun`, `do`, `task`, `for` или `try` вложены глубже, чем `[lint] max-nesting` в `flick.toml` (по умолчанию 4). `else if` не поддерживает вложенность. Переместите внутреннюю часть в отдельную функцию или выполните сопоставление сразу по нескольким значениям.

```flick
# type alias User = { name : String }
# named : User -> String
# let named u = u.name
label : Option User -> String
let label = fun
  | Some u -> named u
  | None -> "anonymous"
```

Увеличьте лимит с помощью `max-nesting = 6` в разделе `[lint]` или отключите предупреждение с помощью `allow = ["FLICK-T037"]`.
