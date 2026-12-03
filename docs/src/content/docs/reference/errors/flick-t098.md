---
title: "FLICK-T098"
---

A kind that uses itself, directly or through other kinds of its module, does
so only in strictly positive positions: a field may hold a value of it, or a
list or another kind of such values, but never take one. An occurrence left of
an arrow, or as the argument of a kind whose parameter is not strictly
positive, would let a type-level program loop without recursion.

```flick fail T098
kind Truth = Yes | No

kind Bad = Roll (Bad -> Truth)
```

A parameter is strictly positive when no field of its kind puts it left of an
arrow, so `Contra` cannot wrap the kind it describes either:

```flick fail T098
kind Truth = Yes | No

kind Contra k = Contra (k -> Truth)

kind Bad = Roll (Contra Bad)
```

Hold the values themselves, or a list of them:

```flick
kind Tree k = Leaf k | Fork (Tree k) (Tree k)

kind Rose k = Node k (List (Rose k))
```
