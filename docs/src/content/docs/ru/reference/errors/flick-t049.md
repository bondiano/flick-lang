---
title: "FLICK-T049"
source_hash: "459222e5bb99ed9b"
---

`List.length xs == 0` подсчитывает весь список, чтобы узнать, есть ли в нем элемент. `List.is_empty xs` утверждает это, а `not (List.is_empty xs)` — наоборот. Быстрое исправление переписывает `== 0`, `!= 0`, `> 0`, `>= 1` и `< 1`.

```flick
nothing : List Float -> Bool
let nothing = List.is_empty
```
