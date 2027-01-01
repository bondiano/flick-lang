---
title: "FLICK-T133"
source_hash: "68970edb01a4e58f"
---

Распределитель арены называет место, где лежит её блок, свидетелем места:
`Arena.managed_memory`, `Arena.linear_memory`, `Arena.internal_ram` или
`Arena.external_ram`. Программе, которая упоминает свидетеля другого места,
чем управляемая память, нужна цель, умеющая выделять там память. Этот код
выдаёт драйвер сборки, а не проверка типов: `flick build`, `flick run` и
`flick test` отклоняют программу у свидетеля до запуска бэкенда, если у
бэкенда цели нет возможности этого места (`memory.linear`,
`memory.internal-ram` или `memory.external-ram`). `flick check` её
принимает, потому что наличие места зависит от цели.

JavaScript и Go выделяют память только в управляемой памяти, поэтому
сборка для любого из них отклоняет эту программу:

```flick
module App.Device exposing (..)

import Arena
import Memory.Placement exposing (InternalRam)

source : () ->{} Result Arena.Failure (Arena.Allocator InternalRam)
let source () = Arena.allocator Arena.internal_ram
```

VM её собирает: там `Arena.allocator` возвращает `Unsupported` с причиной
во время выполнения, потому что встраивающая программа решает, для каких
мест есть распределитель. Нативный бэкенд выделяет в линейной памяти, когда
собирает модуль `native/wasm32`. В прямом Wasm арен нет совсем, и он
отклоняет их с `FLICK-P012`. Для арены, которую поддерживает каждая цель с аренами,
используйте управляемую память:

```flick
module App.Portable exposing (..)

import Arena
import Buffer exposing (Managed)

source : () ->{} Result Arena.Failure (Arena.Allocator Managed)
let source () = Arena.allocator Arena.managed_memory
```
