---
title: "FLICK-T095"
source_hash: "eaffe61c3c3f8030"
---

Выражение уровня типов вычисляет типы и индексы во время проверки программы, поэтому в нём доступны только имена уровня типов: типы, члены `kind`, другие привязки `type let`, а также параметры и локальные имена, которые оно связывает. Функция, значение или конструктор термового типа работают только при выполнении программы, и здесь они — ошибка.

```flick fail T095
kind Truth = Yes | No

flip : Int -> Int
let flip = identity

type Not : Truth -> Truth
type let Not x = flip x
```

Функцию уровня типов объявляют через `type let` и пишут с заглавной буквы:

```flick
kind Truth = Yes | No

type Not : Truth -> Truth
type let Not x =
  match x with
  | Yes -> No
  | No -> Yes
```
