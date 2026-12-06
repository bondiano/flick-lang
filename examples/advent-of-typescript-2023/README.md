# Advent of TypeScript 2023, at the type level

The puzzles of [Advent of TypeScript 2023](https://github.com/bondiano/advent-of-typescript-2023/tree/be5294c832b9927e64edb11aa954a975a7cdca6b/src),
solved while the program is checked. Each day is a module of `type let`s,
and the expected results of the puzzle are signatures in the same module.
A signature holds only for the value the compiler computes, so
`flick check` fails with the exact row, cell, phase or verdict that differs.

It holds all 23 days: the 101 expected results of the puzzles, each a
signature or a proof.

| Day | Module | Puzzle | What is checked |
| - | - | - | - |
| 1 | [`Advent.Day01`](src/Advent/Day01.fl) | [day-1.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-1.ts) | the union of two cookies, as a list |
| 2 | [`Advent.Day02`](src/Advent/Day02.fl) | [day-2.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-2.ts) | the labels of both records, and of the inventory as written |
| 3 | [`Advent.Day03`](src/Advent/Day03.fl) | [day-3.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-3.ts) | the three gift records |
| 4 | [`Advent.Day04`](src/Advent/Day04.fl) | [day-4.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-4.ts) | an address for each child of both lists |
| 5 | [`Advent.Day05`](src/Advent/Day05.fl) | [day-5.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-5.ts) | the five concatenations; a list of the tagged sum `Item` for the mixed tuple |
| 6 | [`Advent.Day06`](src/Advent/Day06.fl) | [day-6.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-6.ts) | the three filters, each item once |
| 7 | [`Advent.Day07`](src/Advent/Day07.fl) | [day-7.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-7.ts) | both renamed lists |
| 8 | [`Advent.Day08`](src/Advent/Day08.fl) | [day-8.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-8.ts) | both lists without their `naughty_` keys |
| 9 | [`Advent.Day09`](src/Advent/Day09.fl) | [day-9.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-9.ts) | the nine names backwards, `"rehsaD"` → `"Dasher"` first |
| 10 | [`Advent.Day10`](src/Advent/Day10.fl) | [day-10.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-10.ts) | the four streets, and a suffix with nothing or no space before it |
| 11 | [`Advent.Day11`](src/Advent/Day11.fl) | [day-11.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-11.ts) | both protected lists, the types themselves |
| 12 | [`Advent.Day12`](src/Advent/Day12.fl) | [day-12.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-12.ts) | the five forests, `None` without Santa |
| 13 | [`Advent.Day13`](src/Advent/Day13.fl) | [day-13.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-13.ts) | the days 1 to 12 and 1 to 25 |
| 14 | [`Advent.Day14`](src/Advent/Day14.fl) | [day-14.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-14.ts) | the three lists of names, in written order |
| 15 | [`Advent.Day15`](src/Advent/Day15.fl) | [day-15.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-15.ts) | one box of a doll, boxes of 3 and 4 nutcrackers |
| 16 | [`Advent.Day16`](src/Advent/Day16.fl) | [day-16.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-16.ts) | the five forests, `Forest1` → `Some (3, 1)`, and one without Santa |
| 17 | [`Advent.Day17`](src/Advent/Day17.fl) | [day-17.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-17.ts) | all nine turns, scored for the second player, `WhoWins Rock Paper` → `Win` first |
| 18 | [`Advent.Day18`](src/Advent/Day18.fl) | [day-18.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-18.ts) | the six counts in the 90-toy sack: 8 shoes, 0 socks, 6, 1, 3, 5 |
| 19 | [`Advent.Day19`](src/Advent/Day19.fl) | [day-19.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-19.ts) | the three rebuilt lists in full, and `[1, 0, 1]` → `["🛹", "🛴"]` |
| 20 | [`Advent.Day20`](src/Advent/Day20.fl) | [day-20.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-20.ts) | the four banners, row for row with their trailing spaces |
| 21 | [`Advent.Day21`](src/Advent/Day21.fl) | [day-21.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-21.ts) | the nine positions, board and phase, the win of `⭕` the puzzle leaves unchecked too |
| 22 | [`Advent.Day22`](src/Advent/Day22.fl) | [day-22.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-22.ts) | the eight boards in order, `Yes, Yes, Yes, No, No, No, No, No`, and all 27 groups of two of them |
| 23 | [`Advent.Day23`](src/Advent/Day23.fl) | [day-23.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-23.ts) | the ten positions, board and phase |

[`proofs/Advent/Sudoku.fl`](proofs/Advent/Sudoku.fl) proves two verdicts
with `same_type … = refl`:
- the seventh board, a Latin square whose rows and columns pass and
  whose boxes do not, is `No`;
- the first board is `Yes`.

The proof kernel computes `Validate` of each board again, on its own,
before it accepts `refl`.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick check --project examples/advent-of-typescript-2023
./target/debug/flick prove --project examples/advent-of-typescript-2023
./target/debug/flick run --project examples/advent-of-typescript-2023
./target/debug/flick build --project examples/advent-of-typescript-2023 --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints one line for each day, what
[`expected.stdout`](expected.stdout) holds.

## One game, two boards

[`Advent.Game`](src/Advent/Game.fl) plays both board games:
- a board is a list of rows from the top, each cell a chip or `"  "`;
- `Step n place` plays one move;
- `place` puts the chip whose turn it is on the board, or refuses the move;
- `n` chips in a line win.

Tic-tac-toe is `Step 3 PlaceAt`, with moves named `"top-center"`, and
Connect Four is `Step 4 DropAt`, with moves naming a column. A line is any
run of `n` cells in a row, a column or a diagonal either way: 8 on the
3×3 board and 69 on the 6×7 one (24 in rows, 21 in columns, 12 down to the
right and 12 up to the right).

## Where this example differs from the puzzle

The results of the puzzle are kept as they are. Where the puzzle leaves a
rule open, or its solution takes a shortcut, this example states its rule
and checks it apart, next to the puzzle's own results:
- **Unions.** A union of literals is a list. It is written in the order
  the puzzle gives (day 1), or in label order when it comes from
  `Row.Labels` (day 2). A filter keeps each item once, as a union would
  (day 6).
- **`keyof typeof`** (day 2) is `Row.Labels` of the record type the value
  is annotated with. A list of label/value pairs keeps the labels exactly
  as written, in their order.
- **Literal types as fields** (days 3, 4, 7, 8) are `Named "Car"`. `from` is
  a keyword of Flick, so the gift's field is `sender` (day 3).
- **Mixed tuples** (day 5). A list holds items of one kind, so the puzzle's
  tuple of strings, numbers, booleans and a nested tuple is a list of the
  tagged sum `Item`, with the nested list kept whole. An empty list has its
  element kind written once (`Nobody : List Symbol`). Two arguments that
  are no lists are a kind error, `FLICK-T002`, pinned in
  [`tests/check/fail/types/advent.fl`](../../tests/check/fail/types/advent.fl).
  TypeScript refuses `null` and `undefined` there.
- **Assignability** (day 6). TypeScript takes out every type assignable to
  `Function`. Here the puzzle's three types are the tags `Str`, `Num` and
  `Fn`, and the filter takes out `Fn`.
- **Key patterns** (days 7, 8). The key remapping is `Row.RenameKeys`.
  `Omit` with `naughty_${string}` is `Row.FilterKeys` with
  `Symbol.StartsWith`.
- **Template literals and string intrinsics** (days 8, 9, 10, 14, 20).
  TypeScript reads a string type one character at a time and has
  `Uppercase`. Core `Symbol` has the string functions of `String` at the
  type level: `Symbol.StartsWith`, `Symbol.Reverse`, `Symbol.EndsWith`,
  `Symbol.Split` and `Symbol.Upper`, with the runtime's case tables.
  `${string} ${Suffix}` needs the space and allows nothing before it, so
  `" Way"` ends with `Way` and `"Way"` does not (day 10).
- **Readonly** (day 11). Records, tuples and lists of Flick are never
  changed in place, so the protected type is the type itself. A change
  makes a new record. A callable field stays a function, and a tuple of
  one item is a list.
- **`never` and numeric unions** (days 12, 13, 15). A missing Santa is
  `None`, the days are a `List Nat`, and boxes for the counts `3 | 4` are
  a list of two boxes.
- **Emoji and lowercase answers** (day 17). The hands are the kind
  `Hand` and the answers the kind `Score`. `HandOf` reads the puzzle's
  emoji, which carry skin tones and so are symbols, not characters.
- **Zero counts** (day 19). Count `i` is for the `i`-th toy of the cycle,
  so a count of 0 skips its toy: `[1, 0, 1]` is a skateboard and a
  scooter. A list that is no list of numbers is a kind error,
  `FLICK-T002`, pinned in
  [`tests/check/fail/types/advent.fl`](../../tests/check/fail/types/advent.fl).
- **Phases.** A phase is `Turn "❌"`, `Won "❌"` or `Draw`, a kind of its own,
  where the puzzle writes `'❌'`, `'❌ Won'` and `'Draw'`.
- **Diagonals.** Every diagonal of Connect Four wins, both ways. The
  puzzle's solution looks at two of them.
- **Win before draw.** A last move that fills the board and makes a line
  wins. The puzzle's solution calls it a draw.
- **Refused moves.** A taken cell, a full column, a cell or a column off
  the board, and any move after the game ended leave the board and the
  turn as they were.
- **Banner errors.** The banner of a text with a character the font lacks
  is `Err` of that character as a capital: `"z"` gives `Err 'Z'`. The
  puzzle's solution drops the rest of the line instead.
- **Final line feed.** A final line feed is one more line, of three empty
  rows.
