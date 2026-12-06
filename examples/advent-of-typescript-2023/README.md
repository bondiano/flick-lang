# Advent of TypeScript 2023, at the type level

The puzzles of [Advent of TypeScript 2023](https://github.com/bondiano/advent-of-typescript-2023/tree/be5294c832b9927e64edb11aa954a975a7cdca6b/src),
solved while the program is checked. Each day is a module of `type let`s,
and the expected results of the puzzle are signatures in the same module.
A signature holds only for the value the compiler computes, so
`flick check` fails with the exact row, cell, phase or verdict that differs.

This project holds days 20 to 23 for now.

| Day | Module | Puzzle | What is checked |
| - | - | - | - |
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
