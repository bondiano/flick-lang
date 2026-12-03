---
title: "FLICK-C012"
source_hash: "6c312f07f9994b2f"
---

Компилятор разрешает ограничения `Record.HasField`, `Lacks`, `Remove`,
`Project`, `UnionDisjoint`, `Overlay`, `Map`, `Labels` и `AllFields`.
Для `AllFields p r` задайте экземпляр класса `p` для типа каждого поля.
Из этих экземпляров компилятор соберёт словарь для обхода записи.
Записи, кортежи и их псевдонимы одинаковой формы используют общие экземпляры
`Eq`, `Ord`, `Hash` и `Show`. Чтобы задать собственный экземпляр, объявите номинальный тип.
Классы `Numeric` и `Iterable` закрыты: их экземпляры —
встроенные, так как компилятор генерирует их операции, а `for` циклы
напрямую.

```flick
type User = User { name : String }

instance Show User =
  show : User -> String
  let show user =
    match user with
    | User fields -> fields.name
```
