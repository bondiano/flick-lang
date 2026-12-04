---
title: "FLICK-T096"
---

The checker could not reduce a type-level expression. The diagnostic
identifies the operation and its input: a primitive applied outside its
domain, such as a division by zero or a number past the 64-bit range, or an
operation that rejects its input. For example, `Row.RenameKeys` requires
every resulting symbol to be a valid field name.

```flick fail T096
type Bad : Type -> Type
type let Bad = Row.RenameKeys (fun key -> "not a key")

f : Bad { id : Int } -> Unit
let f _ = ()
```

Use a renaming function that produces distinct field names.

```flick
type Prefixed : Type -> Type
type let Prefixed = Row.RenameKeys (Symbol.Append "api_")

f : Prefixed { id : Int } -> Int
let f r = r.api_id
```
