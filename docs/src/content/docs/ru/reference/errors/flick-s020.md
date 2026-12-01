---
title: "FLICK-S020"
source_hash: "bab9dd9d94fc1431"
---

Имя из `_` и цифр ASCII — это нумерованный плейсхолдер секции выражения:
`_1`, `_2`, … до `_255`. Индекс начинается с единицы и не имеет ведущего
нуля, поэтому `_0`, `_01` и `_002` не являются ни плейсхолдерами, ни
именами. `_1_value` и `value_1` остаются обычными именами.

```flick fail S020
module App.Example exposing (count)

count : Int
let count =
  let _01 = 1
  _01 + 1
```

Дайте связыванию обычное имя:

```flick
module App.Example exposing (count)

count : Int
let count =
  let first = 1
  first + 1
```
