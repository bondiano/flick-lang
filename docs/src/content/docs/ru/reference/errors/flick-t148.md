---
title: "FLICK-T148"
source_hash: "163dd0025d4b8d54"
---

При подстановке аргументов прямого вызова условие `require` ложно.
Flick отклоняет вызов при обычной проверке типов, даже если у вызывающей
функции нет контракта.

```flick fail T148
withdraw : Int -> Int -> Int
let withdraw balance amount
where
  require (0 <= amount && amount <= balance)
=
  balance - amount

let remaining = withdraw 1000 (500 + 600)
```

Сумма списания `1100` превышает остаток на счёте `1000`. Укажите сумму
в пределах остатка.

```flick
withdraw : Int -> Int -> Int
let withdraw balance amount
where
  require (0 <= amount && amount <= balance)
=
  balance - amount

let remaining = withdraw 1000 350
```

Если аргументы вводит пользователь, проверьте их перед вызовом.
При запуске программы `require` не выполняется. При доказательстве контракта
вызывающей функции `flick prove` также проверяет, что в месте вызова
выполнено предусловие (`FLICK-T088`).
