---
title: "Bounded buffers"
---

In `Buffer m n a`, `m` identifies the storage and `n : Nat` gives its capacity
in elements. A static capacity makes no promise of stack allocation.
`Buffer.from_list` accepts an initialized prefix up to that capacity.
`Buffer.exact` requires exactly that many elements. Both return managed storage.

```flick
import Buffer exposing (Buffer, Fin, Managed, Size)
import Buffer.Local as LocalBuffer

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

read_at : Buffer m n a -> Fin n -> Option a
let read_at = (Buffer.read _2 _1)

sample : Size n -> Option Int
let sample bound =
  match (Buffer.from_list bound [10, 20, 30], Buffer.fin bound 1) with
  | (Some b, Some i) ->
    match Buffer.slice 1 2 b with
    | Some view -> read_at view i
    | None -> None
  | _ -> None

fixed : Option Int
let fixed = sample four

dynamic : Int -> Option (Option Int)
let dynamic = (Buffer.with_size _ sample)

built : Option (Buffer Managed 4 Int)
let built = LocalBuffer.build four 0 0 (fun b -> ignore (LocalBuffer.fill b 0 2 7))
```

Here `fixed` is `Some 30`. The view shares storage and retains capacity 4
and initialized length 3. Its offset is 1 and its visible length is 2.
Indices are relative to the view. Slicing checks the count against the
remaining length before adding offsets, even for nested views.

`Buffer.fin` checks `0 <= i < n`, so it never produces a `Fin 0`.
Even across module boundaries, `Buffer.read` can skip the sign check in
`Buffer.get` in debug and release. It still checks the visible length.
Index 3 fits the capacity but reads nothing from either the original prefix
or the view. The backing list also keeps its own bounds checks.

`Buffer.with_size` rejects a negative input and gives its callback a fresh
size. For example, `dynamic 4` returns `Some (Some 30)` and `dynamic 2` returns
`Some None`. If `next` or `double` overflows an `Int`, `Buffer.size` and
construction return `None`.

Inside `mut`, `LocalBuffer.make four 0 0` reserves four slots with no readable
elements. Use `write` with a `Fin` or `set` with an integer to overwrite or
append without gaps. `fill` and `copy` validate the whole destination before
writing. A copy takes only the visible elements of its source.
`freeze` returns an independent, shallow list of the initialized prefix.
`build` confines the writer to its region and returns a fresh managed buffer.
Here `built` contains two sevens and has room for four elements.
