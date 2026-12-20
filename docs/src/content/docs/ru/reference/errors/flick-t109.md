---
title: "FLICK-T109"
source_hash: "b104bfa3aed44bff"
---

Чтение поля из изменяемого или разделяемого хранилища оставляет значение внутри
слота, поэтому такое чтение дублирует его. Поле, чей тип не реализует `Dup`,
нельзя скопировать наружу обычным чтением поля.

```flick fail T109
module App.StorageRead exposing (..)

affine type Lease = Lease Int

bad : Unit ->{State} Lease
let bad () =
  let box : Owned { mut lease : Lease } = { lease = Lease 1 }
  box.lease
```

Храните значения с `Dup` в полях, которые читаются копированием, или читайте
дублируемую проекцию:

```flick
module App.StorageRead exposing (..)

good : Unit ->{State} Int
let good () =
  let box : Owned { mut count : Int } = { count = 1 }
  box.count
```
