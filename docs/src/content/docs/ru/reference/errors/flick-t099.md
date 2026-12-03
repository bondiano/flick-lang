---
title: "FLICK-T099"
source_hash: "3215c1a3e1846982"
---

Ветви `match` уровня типов покрывают каждый индекс кинда проверяемого значения. Каждому члену `kind` нужна ветвь, `0` и `Succ n` покрывают `Nat`, `[]` и `[x, ...rest]` — список, а для чисел, символов, строк и типов нужна ветвь с переменной или `_`.

```flick fail T099
kind Tree k = Leaf k | Fork (Tree k) (Tree k)

type Leftmost : forall k. Tree k -> k
type let rec Leftmost t =
  match t with
  | Leaf x -> x
```

Добавьте недостающую ветвь:

```flick
kind Tree k = Leaf k | Fork (Tree k) (Tree k)

type Leftmost : forall k. Tree k -> k
type let rec Leftmost t =
  match t with
  | Leaf x -> x
  | Fork l _ -> Leftmost l
```
