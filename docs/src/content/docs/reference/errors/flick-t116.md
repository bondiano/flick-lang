---
title: "FLICK-T116"
---

A premise of a quantified constraint may itself be quantified, once: in
`forall a. (forall b. Eq b => Eq (f b)) => Eq (g a)` the premise
`forall b. Eq b => Eq (f b)` is a rank-2 premise. Its own premises and its
head must be plain constraints. A premise quantified over another quantified
constraint, or with a nested `forall` as its head, is beyond rank 2 and is
rejected.

```flick fail T116
module App.RankThree exposing (..)

too_deep :
  (forall f a. (forall b. (forall c. Eq c => Eq (f c)) => Eq (f b)) => Eq (t f a)) =>
  t List Int -> Bool
let too_deep _ = true
```

Quantify the premise over plain constraints only, so that it stays at
rank 2:

```flick
module App.RankTwo exposing (..)

same_list :
  (forall f a. (forall b. Eq b => Eq (f b), Eq a) => Eq (t f a)) =>
  t List Int -> t List Int -> Bool
let same_list = (==)
```
