---
title: "FLICK-T135"
source_hash: "85d7c82f41125bc3"
---

Пока аренда одалживает свой слот обратному вызову, слот остаётся
единственным путём к его элементам. Привязка аренды заморожена до возврата
обратного вызова. Использовать её внутри обратного вызова, будь то вернуть
аренду, передать её дальше или снова одолжить, нельзя: слот мог бы
вернуться в пул и перейти к другому держателю, пока обратный вызов ещё
пишет в него. Это правило действует на любой глубине, в том числе внутри
обратных вызовов других заёмов. Диагностика указывает на конфликтующее
использование и на вызов, где начинается заём.

```flick fail T135
module App.LentTwice exposing (..)

import Buffer
import BufferPool exposing (Lease)

clear : Lease t Buffer.Managed 4 UInt8 ->{State} Unit
let clear lease =
  BufferPool.borrow lease (fun slot ->
    BufferPool.fill 0 slot
    BufferPool.borrow lease (BufferPool.fill 1 _)
  )
  BufferPool.release lease
```

Используйте слот внутри обратного вызова, а аренду — после его возврата:

```flick
module App.ReleasedAfter exposing (..)

import Buffer
import BufferPool exposing (Lease)

clear : Lease t Buffer.Managed 4 UInt8 ->{State} Unit
let clear lease =
  BufferPool.borrow lease (BufferPool.fill 0 _)
  BufferPool.release lease
```
