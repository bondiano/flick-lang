---
title: "FLICK-T094"
source_hash: "2a87a4e600a34dfc"
---

Экспортируемому или рекурсивному `type let` нужен кинд, записанный в сигнатуре кинда `type F : K`. Кинд экспортируемой привязки входит в интерфейс модуля, а кинд рекурсивной нельзя вывести из её собственного тела. Закрытая нерекурсивная привязка может оставить кинд выводу.

```flick fail T094
module Truths exposing (Truth(..), Not)

kind Truth = Yes | No

type let Not x =
  match x with
  | Yes -> No
  | No -> Yes
```

Запишите сигнатуру кинда:

```flick
module Truths exposing (Truth(..), Not)

kind Truth = Yes | No

type Not : Truth -> Truth
type let Not x =
  match x with
  | Yes -> No
  | No -> Yes
```
