---
title: "FLICK-T002"
source_hash: "3bf6e301f8b33c3f"
---

Тип используется там, где ожидается тип другого вида. `Eff` принимает сервисный ряд, ряд ошибок и тип: `Eff Unit Unit a` отклоняется, потому что `Unit` является `Type`, а не рядом. Сервисные ряды, ряды ошибок и ряды захвата — это разные виды и не смешиваются; ряд ошибок содержит только типы, объявленные с помощью `error`; конструктор типа принимает столько аргументов, сколько позволяет его вид.

```flick ignore
# service Users =
#   get : UserId ->{; NotFound} User
#   touch : UserId ->{} Unit
# type UserId = UserId String
# type User = User { name : String }
# type error NotFound = NotFound String
load : UserId -> Eff {Users} {NotFound} User   // not `Eff Unit Unit User`
```

Квантифицированное ограничение тоже является ограничением, поэтому его
заголовком должен быть класс, применённый к типам, а не другое
квантифицированное ограничение. Квантифицируйте все переменные в одном
`forall` и соберите посылки перед заголовком:

```flick fail T002
module App.Nested exposing (..)

nested : (forall a. Eq a => forall b. Show b => Eq (f a b)) => f Int Int -> Bool
let nested _ = true
```

У ошибки есть безопасное исправление, которое записывает плоскую форму, `forall a b. (Eq a, Show b) => Eq (f a b)`.
Оно предлагается, только если ни одна внутренняя переменная не совпадает
по имени с внешней переменной или с типом, который называет внешняя
посылка, — тогда плоская форма означает то же самое:

```flick
module App.Flat exposing (..)

flat : (forall a b. (Eq a, Show b) => Eq (f a b)) => f Int Int -> Bool
let flat _ = true
```
