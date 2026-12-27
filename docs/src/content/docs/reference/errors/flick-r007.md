---
title: "FLICK-R007"
---

A transparent alias expands to its definition, so an alias that refers to
itself, directly or through other aliases, never ends. Recursion needs a
nominal type: an ADT or an `opaque type`.

```flick
type Tree a = Node a (List (Tree a))
```

A `refined type` or an `unboxed type` holds only the value of its base, so
one whose base is the type itself, directly or through others like it, has no
values: making the first `Knot` would take a `Knot`. A constructor between the
type and itself, such as `List` or `Option`, gives it values:

```flick
refined type Nested = List Nested where fun xs -> List.length xs < 3
```
