---
title: "FLICK-T028"
source_hash: "f28a12c4211273a1"
---

Предупреждение: ветка `else` является просто `()`, которой `if` без `else` уже является, поэтому её можно удалить без изменений. Быстрое исправление удаляет её; `flick check --fix` удаляет все. Отключите предупреждение с помощью `allow = ["FLICK-T028"]` под `[lint]` в `flick.toml`.

```flick
# verbose : Bool
# let verbose = false
# import Console
# import Host
# warn : String ->{Host.Console} Unit
let warn msg =
  if verbose then
    Console.log msg
```
