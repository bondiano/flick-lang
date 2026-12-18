---
title: "FLICK-T116"
source_hash: "a40b08528611e816"
---

Посылка квантифицированного ограничения сама может быть квантифицированной,
но только один раз: в `forall a. (forall b. Eq b => Eq (f b)) => Eq (g a)`
посылка `forall b. Eq b => Eq (f b)` — посылка ранга 2. Её собственные
посылки и заголовок должны быть обычными ограничениями. Посылка,
квантифицированная над другим квантифицированным ограничением или с
вложенным `forall` в заголовке, выходит за ранг 2 и отклоняется.

```flick fail T116
module App.RankThree exposing (..)

too_deep :
  (forall f a. (forall b. (forall c. Eq c => Eq (f c)) => Eq (f b)) => Eq (t f a)) =>
  t List Int -> Bool
let too_deep _ = true
```

Квантифицируйте посылку только над обычными ограничениями, чтобы она
осталась рангом 2:

```flick
module App.RankTwo exposing (..)

same_list :
  (forall f a. (forall b. Eq b => Eq (f b), Eq a) => Eq (t f a)) =>
  t List Int -> t List Int -> Bool
let same_list = (==)
```
