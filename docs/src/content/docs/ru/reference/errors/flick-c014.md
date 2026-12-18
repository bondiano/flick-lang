---
title: "FLICK-C014"
source_hash: "edae82a51e410172"
---

`@implicit` требует класса с двумя параметрами и единственным чистым
методом `a -> b`. Укажите два разных конкретных типа без контекста
экземпляра или задайте правило для контейнера вида `C a b => C (F a) (F b)`.
Здесь `F` — один и тот же номинальный конструктор типа с обеих сторон.
На каждом шаге снимается один слой контейнера.

Компилятор вставляет один вызов, только если исходный и целевой типы
известны, обычная проверка не прошла и подходит ровно одно преобразование.
Атрибут `@implicit` нужен только внешнему экземпляру. Чтобы преобразование
оставалось явным, снимите атрибут и вызовите метод напрямую.

```flick
class Convert a b =
  convert : a -> b

type Minutes = Minutes Int
type Seconds = Seconds Int

instance Convert Minutes Seconds =
  let convert (Minutes n) = Seconds (60 * n)

type Box a = Box a

@implicit
instance Convert a b => Convert (Box a) (Box b) =
  let convert (Box x) = Box (convert x)

duration : Box Seconds
let duration = Box (Minutes 2)
```
