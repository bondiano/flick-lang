---
title: "FLICK-T103"
source_hash: "11056af7617afbf9"
---

`type let rec` сохраняется для вычисления, только если каждый её вызов самой себя передаёт в одном и том же параметре часть, которую взял из него `match`: `rest` из `[x, ...rest]`, `m` из `Succ m`, поле члена вида или остаток символа, который дал `Symbol.Uncons`. Такая часть меньше, поэтому вычисление заканчивается; остальные параметры могут расти. Отвергнутое тело оставляет свои вызовы ждать.

```flick fail T103
type Loop : Nat -> Nat
type let rec Loop n = Loop n
```

Вызовите функцию на части параметра:

```flick
type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m
```
