---
title: "FLICK-T021"
source_hash: "7db0cf454e4dd419"
---

Предупреждение: аннотация `let` точно совпадает с типом, который уже имеет её значение, поэтому её можно удалить без каких-либо изменений. Быстрое исправление удаляет её; `flick check --fix` удаляет все такие аннотации. Отключите предупреждение с помощью `allow = ["FLICK-T021"]` под `[lint]` в `flick.toml`.

```flick
import Tracer

let kinds = [Tracer.internal, Tracer.server]
```
