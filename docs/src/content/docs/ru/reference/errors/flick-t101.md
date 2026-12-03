---
title: "FLICK-T101"
source_hash: "9c3721026408f12a"
---

Вызов уровня типов равен типу, только когда он вычислился. Если вызов ждёт тип, который ещё не известен, как `ElemOrSelf t` ждёт `t`, проверяющий сохраняет равенство и решает его, когда `t` станет известен. Вызов никогда не разбирается на части: из `F a ~ F b` ничего не следует об `a` и `b`, ведь функция может давать один ответ для многих аргументов. Если равенство всё ещё ждёт в конце определения, это и есть ошибка.

```flick fail T101
type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

first : ElemOrSelf t -> Int
let first x = x
```

Дайте вызову то, что нужно для вычисления, здесь — известный `t`:

```flick
type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

first : ElemOrSelf (List Int) -> Int
let first x = x
```
