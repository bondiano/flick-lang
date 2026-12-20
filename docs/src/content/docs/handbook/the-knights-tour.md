---
title: "The Knight's Tour"
description: "Solve the Knight's Tour in Flick three ways: with the List monad and Warnsdorff's rule, with an algebraic abort effect over local mutable state, and with lazy Seq backtracking."
---

[The Knight's Tour](https://en.wikipedia.org/wiki/Knight%27s_tour) asks for a
sequence of legal chess knight moves on an `N × N` board that visits every
square exactly once.

This guide adapts the HaskellWiki collection
[The Knight's Tour](https://wiki.haskell.org/The_Knights_Tour) to Flick,
comparing three distinct styles for the same backtracking problem:

1. Pure backtracking in the `List` monad with Warnsdorff's heuristic and a
   persistent `OrderedMap`.
2. Imperative-style backtracking with a local mutable board and an algebraic
   `abort` effect — Flick's clean alternative to `ContT r (ST s)` and `callCC`.
3. Demand-driven lazy backtracking in the `Seq` monad — Flick's built-in
   counterpart to `LogicT` and Oleg Kiselyov's `FBackTrack`.

Every solution below uses **Warnsdorff's rule**: from the current square, sort
candidate next squares by how many unvisited onward neighbors they have,
exploring the most constrained squares first. On standard boards (including
`8 × 8` and even much larger boards), Warnsdorff's rule usually finds a tour
with almost no backtracking.

## First solution: `List` monad and `OrderedMap`

This adapts the classic `#haskell` solution: represent visited squares as a
persistent `OrderedMap (Int, Int) Int` mapping `(x, y)` to the move number
`1 .. size * size`, generate the eight knight offsets in the `List` monad, and
use `do` with an `if` guard (`Alternative`) to prune invalid moves:

```flick
import OrderedMap

type alias Square = (Int, Int)
type alias Board = OrderedMap.OrderedMap Square Int

in_bounds : Int -> Int -> Bool
let in_bounds size coord = coord >= 0 && coord < size

is_valid : Int -> Board -> Square -> Bool
let is_valid size board (x, y) =
  in_bounds size x && in_bounds size y && Option.is_none (OrderedMap.get (x, y) board)

knight_offsets : List (Int, Int)
let knight_offsets = do {
  sx <- [1, -1]
  sy <- [1, -1]
  (dx, dy) <- [(1, 2), (2, 1)]
  pure (sx * dx, sy * dy)
}

candidate_moves : Square -> List Square
let candidate_moves (x, y) = List.map (fun (dx, dy) -> (x + dx, y + dy)) knight_offsets

onward_degree : Int -> Board -> Square -> Int
let onward_degree size board sq =
  candidate_moves sq
  |> List.filter (is_valid size board)
  |> List.length

// Schwartzian transform: compute each onward degree once before sorting
sort_by_degree : Int -> Board -> List Square -> List Square
let sort_by_degree size board squares =
  squares
  |> List.map (fun sq -> (onward_degree size board sq, sq))
  |> List.sort_with (fun (deg, _) -> deg)
  |> List.map (fun (_, sq) -> sq)

solve_list : Int -> Board -> Int -> Square -> List Board
let rec solve_list size board step sq = do {
  if is_valid size board sq
  let next_board = OrderedMap.insert sq step board
  if step == size * size then
    pure next_board
  else
    do {
      next_sq <- sort_by_degree size next_board (candidate_moves sq)
      solve_list size next_board (step + 1) next_sq
    }
}
```

And a matching board formatter that draws an ASCII grid with aligned cell
numbers:

```flick
# import OrderedMap
# type alias Square = (Int, Int)
# type alias Board = OrderedMap.OrderedMap Square Int
pad_left : Int -> String -> String
let pad_left width text =
  let deficit = width - String.length text
  if deficit <= 0 then text else String.join "" (List.repeat deficit " ") ++ text

wrap_intersperse : String -> List String -> List String
let wrap_intersperse sep items = [sep] ++ List.intersperse sep items ++ [sep]

format_board : Int -> Board -> String
let format_board size board =
  let width = String.length (show (size * size))
  let dash_cell = String.join "" (List.repeat width "-")
  let separator = String.join dash_cell (List.repeat (size + 1) "+")
  let coords = List.range 0 size
  let format_cell sq =
    match OrderedMap.get sq board with
    | Some n -> pad_left width (show n)
    | None -> pad_left width "."
  let format_row y =
    coords
    |> List.map (fun x -> format_cell (x, y))
    |> wrap_intersperse "|"
    |> String.join ""
  coords
  |> List.map format_row
  |> wrap_intersperse separator
  |> String.join "\n"
```

Because `List` in Flick is strict (a dense array rather than a lazy linked
list), `solve_list` computes **every** reachable solution before returning.
For small boards (like `5 × 5`) that works fine, whereas on `8 × 8` there are
millions of tours — so you want to stop as soon as the **first** tour is found.
The next two solutions show the two idiomatic ways to stop at the first tour
in Flick.

## Second solution: early exit with an algebraic `abort` effect

On HaskellWiki, the fast imperative-style version combines `ST` (a mutable
in-place board array) with `ContT` and `callCC` so the search can roll back
marks on failure and jump straight out the moment `step > size * size`.

In Flick, you do not need `ContT` or `callCC` for early exit: an algebraic
`effect` with an `abort` operation unwinds immediately to its enclosing
`try ... with` handler, and a local `Ref` (backed by flat list updates or a
mutable array cell) holds the board during the search:

```flick
import Ref

type alias Square = (Int, Int)

effect Found =
  abort found : forall b. List Int ->{} b

index_of : Int -> Square -> Int
let index_of size (x, y) = y * size + x

is_open : Int -> List Int -> Square -> Bool
let is_open size cells (x, y) =
  if x < 0 || x >= size || y < 0 || y >= size then
    false
  else
    match List.get (index_of size (x, y)) cells with
    | Some 0 -> true
    | _ -> false

neighbors_of : Int -> List Int -> Square -> List Square
let neighbors_of size cells (x, y) =
  let offsets = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
  offsets
  |> List.map (fun (dx, dy) -> (x + dx, y + dy))
  |> List.filter (is_open size cells)

warnsdorff_moves : Int -> List Int -> Square -> List Square
let warnsdorff_moves size cells sq =
  neighbors_of size cells sq
  |> List.map (fun next -> (List.length (neighbors_of size cells next), next))
  |> List.sort_with (fun (deg, _) -> deg)
  |> List.map (fun (_, next) -> next)

mark : Int -> Ref (List Int) -> Square -> Int ->{State} Unit
let mark size board sq value =
  Ref.update board (List.set (index_of size sq) value)

search_abort : Int -> Ref (List Int) -> Int -> Square ->{State, Found} Unit
let rec search_abort size board step sq =
  if step > size * size then
    Found.found (Ref.get board)
  else
    let snapshot = Ref.get board
    let next_moves = warnsdorff_moves size snapshot sq
    for next <- next_moves do
      mark size board next step
      search_abort size board (step + 1) next
      // Backtrack: clear the square before trying the next candidate
      mark size board next 0

find_tour_abort : Int ->{State} Option (List Int)
let find_tour_abort size =
  let board = Ref.make (List.repeat (size * size) 0)
  mark size board (0, 0) 1
  try
    search_abort size board 2 (0, 0)
    None
  with
  | Found.found completed -> Some completed
```

Look at how direct `search_abort` is:

- `Found.found (Ref.get board)` has an `abort` operation, so calling it
  discards the remaining search frames and jumps straight to the `try ... with`
  arm in `find_tour_abort`.
- Every `try` handler removes `Found` from the effect row, leaving only
  `{State}` in `find_tour_abort`'s signature.
- If a branch hits a dead end, the `for ... do` loop simply clears the square
  back to `0` and moves on to the next candidate.

## Third solution: lazy backtracking with the `Seq` monad

On HaskellWiki, both the `LogicT` solution and Oleg Kiselyov's `FBackTrack`
solution achieve short, purely functional code that stops at the first tour by
using a **lazy backtracking monad**.

Flick's built-in `Seq` is already a lazy, restartable `Monad` and `Alternative`
(`nothing` is the empty sequence; `or_else` appends lazily; `flat_map` pulls
elements from each branch only on demand). Replacing `List` with `Seq` turns
exhaustive search into lazy backtracking — and `Seq.first` asks for only the
very first complete board:

```flick
import OrderedMap

type alias Square = (Int, Int)
type alias Board = OrderedMap.OrderedMap Square Int

in_range : Int -> Square -> Bool
let in_range size (x, y) = x >= 0 && x < size && y >= 0 && y < size

open_neighbors : Int -> Board -> Square -> List Square
let open_neighbors size board (x, y) =
  let offsets = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
  [
    for {
      (dx, dy) <- offsets
      let next = (x + dx, y + dy)
      if in_range size next && Option.is_none (OrderedMap.get next board)
    } yield next
  ]

successors : Int -> Board -> Square -> List Square
let successors size board sq =
  open_neighbors size board sq
  |> List.map (fun next -> (List.length (open_neighbors size board next), next))
  |> List.sort_with (fun (deg, _) -> deg)
  |> List.map (fun (_, next) -> next)

tour_seq : Int -> Int -> Square -> Board -> Seq Board
let rec tour_seq size step sq board =
  if step > size * size then
    pure board
  else
    do {
      next <- Seq.of_list (successors size board sq)
      tour_seq size (step + 1) next (OrderedMap.insert next step board)
    }

first_tour : Int -> Option Board
let first_tour size =
  let initial = OrderedMap.insert (0, 0) 1 OrderedMap.empty
  Seq.first (tour_seq size 2 (0, 0) initial)
```

Notice the entire `tour_seq` solver is **seven lines** and completely pure
(`Int -> Option Board`, no `{State}` or mutable board):

- `next <- Seq.of_list (successors size board sq)` enumerates candidate moves
  lazily in Warnsdorff order.
- When a recursive call produces `Seq.empty`, `Seq.flat_map` backtracks
  automatically to the next candidate without allocating lists of dead ends.
- `Seq.first` pulls just one solution and stops immediately.

### Nested integer maps (Oleg Kiselyov's representation)

In his `FBackTrack` solution on HaskellWiki, Oleg Kiselyov replaces a single
2D map keyed by `(Int, Int)` with a nested 1D map (`Int -> Map Int Int`) so
lookups compare integers instead of pairs. The exact same representation works
with `OrderedMap.OrderedMap Int (OrderedMap.OrderedMap Int Int)` in Flick:

```flick
import OrderedMap

type alias NestedBoard = OrderedMap.OrderedMap Int (OrderedMap.OrderedMap Int Int)

init_nested : Int -> NestedBoard
let init_nested size =
  let row0 = OrderedMap.insert 0 1 OrderedMap.empty
  List.fold_left
    (fun acc y -> OrderedMap.insert y OrderedMap.empty acc)
    (OrderedMap.insert 0 row0 OrderedMap.empty)
    (List.range 1 size)

is_unvisited : (Int, Int) -> NestedBoard -> Bool
let is_unvisited (x, y) board =
  match OrderedMap.get y board with
  | None -> true
  | Some row -> Option.is_none (OrderedMap.get x row)

insert_nested : (Int, Int) -> Int -> NestedBoard -> NestedBoard
let insert_nested (x, y) step board =
  let row = Option.with_default OrderedMap.empty (OrderedMap.get y board)
  OrderedMap.insert y (OrderedMap.insert x step row) board
```

## Choosing between the three styles

| Style | Purity | Stops at first solution? | Best fit |
| - | - | - | - |
| `List` monad (`solve_list`) | Pure | No (strict list collects all tours) | Small boards where you want every solution |
| `Ref` + `effect Found` (`abort`) | `{State}` | Yes (unwinds immediately) | Fast in-place backtracking with early exit |
| `Seq` monad (`tour_seq`) | Pure | Yes (`Seq.first` pulls one tour) | Short, pure, demand-driven backtracking |

For more complex variable-depth constraint search with custom backtracking
strategies, see the [`monad-choice`](https://github.com/bondiano/flick-lang/tree/main/examples/monad-choice)
example in the repository.

## See also

- [Effects and errors](../../reference/effects/#effects-and-handlers) — `effect`,
  `abort`, `control` and `try ... with` handlers.
- [All about monads](../all-about-monads/) — `List`, `Seq`, `Cont` and monad
  transformers.
- [Idioms that blow your mind](../blow-your-mind/) — `Seq`, `do` notation and
  Schwartzian transform idioms.
- [The Knight's Tour](https://wiki.haskell.org/The_Knights_Tour) — the
  HaskellWiki collection this guide adapts.
