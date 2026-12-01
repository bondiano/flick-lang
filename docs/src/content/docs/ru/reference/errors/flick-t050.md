---
title: "FLICK-T050"
source_hash: "9c1614af6ddcb5aa"
---

`List.concat (List.map f xs)` строит список списков, а затем объединяет его.  
`List.flat_map f xs` выполняет обе операции за один проход. Быстрое исправление переписывает это.

```flick
doubled : List Float -> List Float
let doubled xs = List.flat_map ([_1, _1]) xs
```
