---
title: "FLICK-T104"
source_hash: "090755f36f38b107"
---

`type let rec` может только вызывать саму себя со всеми параметрами: она не может передавать себя другой функции, хранить себя в значении, применять себя частично или доходить до себя через другие объявления своего модуля. После проверки вызывающие могут передавать её дальше, как в `Map (Map Not)`.

```flick fail T104
type Apply : forall k l. (k -> l) -> k -> l
type let Apply f x = f x

type Hidden : Nat -> Nat
type let rec Hidden n = Apply Hidden n
```

Вызывайте её прямо на части параметра:

```flick
type Hidden : Nat -> Nat
type let rec Hidden n =
  match n with
  | 0 -> 0
  | Succ m -> Hidden m
```
