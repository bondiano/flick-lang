---
title: "FLICK-T100"
source_hash: "85ca63ac6c921b6e"
---

Вычисление уровня типов сводится за ограниченное число шагов, а вызовы вне хвостовой позиции вкладываются на ограниченную глубину. Если вычислению нужно больше, проверяющий сообщает об этом там, где записан тип, а не замедляет проверку и редактор без конца. Вызов, который не выбрала ни одна ветвь, ничего не стоит: аргумент вычисляется, только когда тело его использует.

```flick fail T100
type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m

type Tag (n : Nat) = Tag

slow : Tag (Count 1000000) -> Unit
let slow _ = ()
```

Вычисляйте меньше или оставьте дорогой вызов в ветви, которая не выбирается:

```flick
kind Truth = Yes | No

type If : forall k. Truth -> k -> k -> k
type let If b yes no = if b then yes else no

type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m

type Tag (n : Nat) = Tag

fast : Tag (If Yes 3 (Count 1000000)) -> Unit
let fast _ = ()
```
