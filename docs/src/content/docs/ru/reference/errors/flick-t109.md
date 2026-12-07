---
title: "FLICK-T109"
source_hash: "194475d8ddf9f765"
---

Чтение поля из изменяемого или разделяемого хранилища оставляет значение внутри
слота, поэтому такое чтение дублирует его. Поле, чей тип не реализует `Dup`,
нельзя скопировать наружу обычным чтением поля.

```flick fail T109
module App.StorageRead exposing (..)

affine type Lease = Lease Int

bad : Unit ->{} Lease
let bad () =
  let box : Owned { mut lease : Lease } = { lease = Lease 1 }
  box.lease
```

Храните значения с `Dup` в полях, которые читаются копированием, или читайте
дублируемую проекцию:

```flick
module App.StorageRead exposing (..)

good : Unit ->{} Int
let good () =
  let box : Owned { mut count : Int } = { count = 1 }
  box.count
```
