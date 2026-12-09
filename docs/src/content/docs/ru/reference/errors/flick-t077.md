---
title: "FLICK-T077"
source_hash: "f6f7c62c71452113"
---

`T.prove v` создаёт значение типа с инвариантом, например refined type, без проверки во время выполнения. Компилятор должен доказать, что проверка типа выполняется для `v`, из того, что устанавливает путь к этому месту: условие охватывающего `if`, `T.check v`, вернувший `true`, или инвариант `S.value s`. Здесь этого ничего не устанавливает, поэтому программа отвергается. Значение вполне может пройти проверку; компилятор просто не может этого знать. Сначала проверьте его или используйте `T.parse v`, который проверяет значение во время выполнения и возвращает `Result`.

```flick fail T077
import Checks

refined type Email = String where Checks.email

as_email : String -> Email
let as_email = Email.prove _
```

это

```flick
import Checks

refined type Email = String where Checks.email

as_email : String -> Option Email
let as_email text =
  if Email.check text then Some (Email.prove text) else None
```
