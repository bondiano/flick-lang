---
title: "FLICK-T005"
source_hash: "bf296910f0d1828c"
---

Flick записывает типы в сигнатуре над функцией, а не в её `let` заголовке:  
в заголовке сохраняются только имена аргументов. Переместите типы в сигнатуру.

```flick
// not: let area (w : Float) (h : Float) : Float = w * h
area : Float -> Float -> Float
let area = (*)
```
