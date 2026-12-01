---
title: "FLICK-S031"
source_hash: "d0b81aa3825097a9"
---

В блоке `do` и в предложениях `for` запись `p <- e` уже связывает: она
извлекает значение из `e` через `Monad.flat_map`. Там `use p <- e` значил бы
не то же, что в обычном блоке, поэтому он запрещён. Свяжите значение через
`p <- e` или передайте `e` функцию с помощью `fun`.

```flick fail S031
module App.Example exposing (next)

next : Option Int -> Option Int
let next a =
  do {
    use x <- a
    pure 1
  }
```

Свяжите значение через `<-`:

```flick
module App.Example exposing (next)

next : Option Int -> Option Int
let next a =
  do {
    x <- a
    pure (x + 1)
  }
```
