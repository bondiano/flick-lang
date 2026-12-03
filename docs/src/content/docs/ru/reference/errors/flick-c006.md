---
title: "FLICK-C006"
source_hash: "1329f872394733cb"
---

Только пакет класса или пакет номинального типа в начале первого типа экземпляра может объявлять экземпляр. Другой пакет оборачивает тип в собственный номинальный тип; прозрачный алиас таковым не является.

```flick
# type ExternalId = ExternalId Float
# hash_external : ExternalId -> Int
# let hash_external id = 0
# instance Eq LocalExternalId =
#   eq : LocalExternalId -> LocalExternalId -> Bool
#   let eq a b = a == b
type LocalExternalId = LocalExternalId ExternalId

instance Hash LocalExternalId =
  hash : LocalExternalId -> Int
  let hash = fun
    | LocalExternalId raw -> hash_external raw
```
