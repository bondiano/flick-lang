---
title: "FLICK-T050"
source_hash: "7fd20baae8337342"
---

`List.concat (List.map f xs)` строит список списков, а затем объединяет его.  
`List.flat_map f xs` выполняет обе операции за один проход. Быстрое исправление переписывает это.

```flick
doubled : List Float -> List Float
let doubled = List.flat_map ([_1, _1]) _
```
