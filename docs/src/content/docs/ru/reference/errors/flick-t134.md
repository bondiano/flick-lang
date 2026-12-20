---
title: "FLICK-T134"
source_hash: "f15bcc05dfed72b8"
---

`BufferPool.borrow` одалживает слот аренды синхронному обратному вызову как
значение типа `Slot u n a`. Регион `u` существует, только пока выполняется
обратный вызов, а после его возврата аренда снова доступна. Поэтому ничто,
что достигает слота, не может пережить обратный вызов: ни сам слот, ни
запись, кортеж или конструктор с ним, ни замыкание или задача, которые его
читают или пишут. Любое из них сохранило бы путь к элементам слота после
того, как аренду вернут, а слот одолжат следующему держателю. Диагностика
указывает на значение, которое уходит, и на вызов, где начинается заём.

```flick fail T134
module App.LeakedSlot exposing (..)

import Buffer
import BufferPool exposing (Lease)

peek_later : Lease t Buffer.Managed 4 UInt8 ->{State} Lease t Buffer.Managed 4 UInt8
let peek_later lease =
  let kept = BufferPool.borrow lease (fun slot -> (slot, BufferPool.capacity slot))
  ignore kept
  lease
```

Выполните работу внутри обратного вызова и верните обычное значение:

```flick
module App.CopyNow exposing (..)

import Buffer
import BufferPool exposing (Lease)

copy : Lease t Buffer.Managed 4 UInt8 ->{State} (List UInt8, Lease t Buffer.Managed 4 UInt8)
let copy lease =
  let elements = BufferPool.borrow lease (BufferPool.copy_out _)
  (elements, lease)
```
