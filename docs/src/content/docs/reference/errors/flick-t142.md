---
title: "FLICK-T142"
---

`List.get i xs` returns the element itself, not an `Option`, so the
code around it must prove that the index is within the list: `i >= 0` and
`i < List.length xs`. Tight indexing `xs[i]` on concrete `List`, `Bytes`,
`Chunk`, `Buffer` and `HashMap` values uses the same proofs: it returns the
element directly when proved and falls back to `Option` when unproved or when
the surrounding context expects an `Option` (`orelse`, `match`, `?`, `.?`).
Using an unproved `xs[i]` directly as the element type (such as `xs[i] + 1` or
`users[i].name`) also reports `FLICK-T142`. Facts come from the conditions the call runs under — a
branch of `if`, the left side of `&&` and `||`, fallthrough past an exiting
`break` or `continue`, and inductive invariants of structured `loop` and
`while` loops over primitive signed 32-bit `Int` locals. `Bytes.get`,
`Chunk.get` and `Buffer.get` follow the same rule with
`Bytes.length`, `Chunk.size` and `Buffer.length`. The error names the
inequality that is missing.

```flick fail T142
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int
let pick i xs = if i < List.length xs then List.get i xs else 0
```

Check both bounds, or use `List.at`, which returns `None` for an index
outside the list:

```flick
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int
let pick i xs =
  let n = List.length xs
  if i >= 0 && i < n then List.get i xs else 0
```

`HashMap.get key m` needs `HashMap.has key m` for the same key and the
same map. `HashMap.remove key m` is another map, so it needs its own test. The
map must have the witness `EqHash.Canonical`, which `HashMap.empty` gives; for
a map made with `EqHash.with`, use `HashMap.lookup`.

A fact is about one exact immutable value or one current snapshot of a
`let mut` `Int` local. The length of another or shadowed list, a direct
`let mut` argument (bind an immutable `let` snapshot first, such as
`let idx = i` or `let middle = low + (high - low) / 2`), and the capacity of a
buffer prove nothing here. Primitive `Int` `+`, `-` and `/` by a positive
integer constant are tracked only when every step is proved not to wrap in
32-bit `Int`: `(low + high) / 2` can overflow and is rejected, whereas
`low + (high - low) / 2` is proved under `0 <= low < high <= List.length xs`.
Overloaded `Numeric`/`Ord` operators, `for … do` loops, a `continue` or loop
update that breaks the invariant, or an exhausted analysis budget leave the
read unproved. The body of a function or a task starts without the facts
around it, since it runs later.

The operation is not a function value: it cannot be passed, piped into or
applied to the first argument alone. The runtime bounds check is still there;
a proof changes the type of the result, not the runtime check itself.
