---
title: "FLICK-T101"
source_hash: "26a8b2f715112c32"
---

Вызов уровня типов равен типу, только когда он вычислился. Если вызов ждёт тип, который ещё не известен, как `ElemOrSelf t` ждёт `t`, проверяющий сохраняет равенство и решает его, когда `t` станет известен. Вызов никогда не разбирается на части: из `F a ~ F b` ничего не следует об `a` и `b`, ведь функция может давать один ответ для многих аргументов. Два вызова, которые ждут, равны, когда они вызывают одну функцию и их аргументы вычисляются до одинаковых типов: `Pick b (1 + 1)` — это `Pick b 2`, а `n + 1` и `1 + n` с неизвестным `n` не одинаковы. Если равенство всё ещё ждёт в конце определения, это и есть ошибка.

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
