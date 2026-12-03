---
title: "FLICK-T096"
source_hash: "4e05e6f016b42341"
---

Компилятор не смог вычислить выражение на уровне типов. Сообщение указывает операцию и её аргумент. Например, `Row.RenameKeys` требует, чтобы каждая полученная метка была допустимым именем поля.

```flick fail T096
type Bad : Type -> Type
type let Bad = Row.RenameKeys (fun key -> "not a key")

f : Bad { id : Int } -> Unit
let f _ = ()
```

Задайте переименование, которое даёт каждому полю своё допустимое имя.

```flick
type Prefixed : Type -> Type
type let Prefixed = Row.RenameKeys (Symbol.Append "api_")

f : Prefixed { id : Int } -> Int
let f r = r.api_id
```
