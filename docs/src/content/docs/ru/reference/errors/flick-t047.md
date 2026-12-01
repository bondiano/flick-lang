---
title: "FLICK-T047"
source_hash: "eb09676c96305103"
---

`List.head (List.filter p xs)` проверяет каждый элемент и строит список только для того,
чтобы взять его первый элемент. `List.find p xs` останавливается при первом совпадении.
Быстрое исправление переписывает это, написанное в любом виде или через `|>`.

```flick
first_adult : List Float -> Option Float
let first_adult ages = List.find (>= 18) ages
```
