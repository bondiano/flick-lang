---
title: "Type-level examples"
---

These projects compute types with `type let` while the program is checked.
Each result is a signature or a proof in the project that owns it, and
each project's README explains it. Start with
[`type-level-basics`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-basics): truth tables, a partial
application, a proof, and a vector whose length is in its type.

## Run them

From a checkout, with the pinned Rust toolchain, Node.js and pnpm (see the
repository README):

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick check --project examples/<project>
./target/debug/flick prove --project examples/<project>
./target/debug/flick test --project examples/<project> --seed 7
./target/debug/flick run --project examples/<project>
```

`prove` applies to the projects with a `proofs` directory, and `test` to
the one with a `test` directory. `run` prints what the project's
`expected.stdout` holds. CI runs these same commands for every project
with `just type-level-examples`, and the job summary shows the result of
each.

## Projects

| Project | What it shows | Commands |
| - | - | - |
| [`type-level-basics`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-basics) | Boolean tables, `If`, `List.Map (Add 10)`, `Compose`; `SNat`, `Vec` and `replicate`; one closed proof | check, prove, run |
| [`type-literals`](https://github.com/bondiano/flick-lang/tree/main/examples/type-literals) | numbers and symbols at the type level | check, run |
| [`type-recursion`](https://github.com/bondiano/flick-lang/tree/main/examples/type-recursion) | `type let rec` over lists, symbols and coordinates | check, run |
| [`type-library`](https://github.com/bondiano/flick-lang/tree/main/examples/type-library) | the core library's logic, lists, grids, sets and parsers | check, run |
| [`row-policies`](https://github.com/bondiano/flick-lang/tree/main/examples/row-policies) | effect rows computed by `type let` | check, run |
| [`type-level-sonar`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-sonar) | Sonar Sweep parsed from a symbol, both answers proved | check, prove, run |
| [`type-level-records`](https://github.com/bondiano/flick-lang/tree/main/examples/type-level-records) | SQL rows from `Sql.Nullability`, a DTO, a patch, a second version, and `PublicJobs` with its handler, which recovers `Missing` and keeps `Timeout` | check, prove, test, run |
| [`advent-of-typescript-2023`](https://github.com/bondiano/flick-lang/tree/main/examples/advent-of-typescript-2023) | all 23 days of Advent of TypeScript 2023 | check, prove, run |

## What checks what

- **Checked examples.** Each signature holds only for the value the
  compiler computes. `flick check` fails at the exact row, cell, phase or
  verdict that changed. The CLI tests change some of them on purpose and
  expect that failure.
- **Proofs.** `flick prove` reduces both sides of each `same_type … = refl`
  again in the proof kernel: Sonar's two answers, the record types, two
  Sudoku verdicts, and the closed proof of the basics.
- **Runtime tests.** `flick test` runs the jobs of `type-level-records` on
  all three paths: a fetch gives `42`, a missing one `0`, and a timeout
  fails with `Timeout`. Every project's `run` must print its
  `expected.stdout`, on JavaScript and on Go.
- **Negative fixtures.** The compile-fail harness pins what must be
  refused:
  - `tests/check/fail/types/type_level_records.fl`: a patch without a
    field, and the identity handler;
  - `tests/check/fail/types/advent.fl`: the kind errors of days 5 and 19.

## Advent of TypeScript, day by day

Each day is a module with the puzzle's expected results as signatures,
next to the puzzle it translates. The fourth column says what the
translation changes, and the last one the rule this example adds where
the puzzle leaves it open.

| Day | Module | Puzzle | Translation | Added rule |
| - | - | - | - | - |
| 1 | [`Advent.Day01`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day01.fl) | [day-1.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-1.ts) | a union of literals as a list | — |
| 2 | [`Advent.Day02`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day02.fl) | [day-2.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-2.ts) | `keyof typeof` as `Row.Labels` | label/value pairs keep the written order |
| 3 | [`Advent.Day03`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day03.fl) | [day-3.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-3.ts) | literal field types as `Named`; `from` is `sender` | — |
| 4 | [`Advent.Day04`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day04.fl) | [day-4.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-4.ts) | a mapped type as `Row.MapTypes` | — |
| 5 | [`Advent.Day05`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day05.fl) | [day-5.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-5.ts) | a mixed tuple as a tagged sum | `@ts-expect-error` is a kind error |
| 6 | [`Advent.Day06`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day06.fl) | [day-6.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-6.ts) | a union filter keeping each item once; `Function` as a tag | — |
| 7 | [`Advent.Day07`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day07.fl) | [day-7.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-7.ts) | key remapping as `Row.RenameKeys` | — |
| 8 | [`Advent.Day08`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day08.fl) | [day-8.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-8.ts) | `Omit` with a pattern as `Row.FilterKeys` | — |
| 9 | [`Advent.Day09`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day09.fl) | [day-9.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-9.ts) | a template literal read character by character | — |
| 10 | [`Advent.Day10`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day10.fl) | [day-10.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-10.ts) | a suffix after a space | nothing before the space is enough |
| 11 | [`Advent.Day11`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day11.fl) | [day-11.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-11.ts) | deep `readonly` is the type itself | — |
| 12 | [`Advent.Day12`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day12.fl) | [day-12.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-12.ts) | `never` as `None` | — |
| 13 | [`Advent.Day13`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day13.fl) | [day-13.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-13.ts) | a numeric union as a list | — |
| 14 | [`Advent.Day14`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day14.fl) | [day-14.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-14.ts) | a split union, in written order | — |
| 15 | [`Advent.Day15`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day15.fl) | [day-15.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-15.ts) | a union of counts as a list of boxes | — |
| 16 | [`Advent.Day16`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day16.fl) | [day-16.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-16.ts) | a grid search | a forest without Santa is `None` |
| 17 | [`Advent.Day17`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day17.fl) | [day-17.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-17.ts) | emoji and lowercase answers as kinds | — |
| 18 | [`Advent.Day18`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day18.fl) | [day-18.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-18.ts) | a count over the original 90 toys | — |
| 19 | [`Advent.Day19`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day19.fl) | [day-19.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-19.ts) | a cycle of toys from counts | a count of 0 skips its toy; a list of symbols is a kind error |
| 20 | [`Advent.Day20`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day20.fl) | [day-20.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-20.ts) | a banner in a font passed as an argument | a missing glyph is `Err`; a final line feed adds a line |
| 21 | [`Advent.Day21`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day21.fl) | [day-21.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-21.ts) | one `Step` for tic-tac-toe | win before draw; refused and post-game moves change nothing |
| 22 | [`Advent.Day22`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day22.fl) | [day-22.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-22.ts) | Sudoku over 27 groups | all 27 groups of two boards; `Validate LatinSquare ~ No` proved |
| 23 | [`Advent.Day23`](https://github.com/bondiano/flick-lang/blob/main/examples/advent-of-typescript-2023/src/Advent/Day23.fl) | [day-23.ts](https://github.com/bondiano/advent-of-typescript-2023/blob/be5294c832b9927e64edb11aa954a975a7cdca6b/src/day-23.ts) | one `Step` for Connect Four | all 69 lines, both diagonals; win before draw |
