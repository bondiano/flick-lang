---
title: "FLICK-T078"
source_hash: "eecfc24af9b63cd3"
---

`T.prove v` создаёт значение типа с инвариантом, например refined type, и компилятор должен доказать, что проверка типа выполняется для `v`. Здесь то, что устанавливает путь к этому месту, доказывает обратное: проверка не проходит для любого значения, которое сюда попадает, и созданное значение нарушило бы инвариант своего типа. Создавать значение на пути, который проверка исключает, нечего; `T.parse v` вернёт ошибку вместо него.

```flick fail T078
import Checks

refined type Email = String where Checks.email

as_email : String -> Option Email
let as_email text =
  if Email.check text then None else Some (Email.prove text)
```

это

```flick
import Checks

refined type Email = String where Checks.email

as_email : String -> Option Email
let as_email text =
  if Email.check text then Some (Email.prove text) else None
```
