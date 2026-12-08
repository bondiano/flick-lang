---
title: "FLICK-T108"
source_hash: "a58c4aad39f9ce8a"
---

Замыкание или частичное применение, захватывающее недублируемое значение
(`!Dup`), перемещает этого владельца в своё окружение в момент создания, поэтому
может выполниться не более одного раза и имеет тип `Once (...)`. Его нельзя
передать туда, где ожидается многоразовая функция, и нельзя привести `Once`
обратно к многоразовой функции.

```flick fail T108
module App.OneShot exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

run_reusable : (Unit -> Int) -> Int
let run_reusable f = f ()

bad : Ticket -> Int
let bad t = run_reusable (fun () -> use_ticket t)
```

Принимайте `Once`, когда замыкание вызывается не более одного раза:

```flick
module App.OneShot exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

run_once : Once (Unit -> Int) -> Int
let run_once f = f ()

good : Ticket -> Int
let good t = run_once (fun () -> use_ticket t)
```
