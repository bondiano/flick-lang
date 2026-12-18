---
title: "FLICK-C006"
source_hash: "b9f8b03648e32cfb"
---

Объявите экземпляр в пакете, который определяет класс или внешний
номинальный тип первого аргумента. Для стандартных классов `Into`, `From`
и `TryInto` экземпляр может объявить пакет исходного или целевого типа.

Пакет, в котором определён `UserId`, может объявить `Into String UserId`.
В `Into String (List UserId)` внешний целевой тип — `List`. Вложенный тип,
прозрачный псевдоним чужого типа и тип ошибки в `TryInto` не дают права
объявлять экземпляр. Перенесите объявление в подходящий пакет или оберните
тип в собственный номинальный тип.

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
