# Recursive type-level functions

A `type let rec` runs while the program is checked, and the compiler admits
it only when every call of itself passes a smaller part of one parameter, so
each reduction ends. This example sums a list with a fold whose accumulator
grows while the list gets shorter. It takes a symbol apart into its Unicode
scalars with `Symbol.Uncons`, whose rest is one scalar shorter. It also reads
a board of four in a row along a ray whose coordinates move while the number
of cells left gets smaller. Each signature holds only because the index the
compiler computes is the one it names. The program then prints the values
those indices label.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick run --project examples/type-recursion
./target/debug/flick build --project examples/type-recursion --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

## What the compiler computes

- `Sum [1, 2, 3]` is `FoldLeft Add 0 [1, 2, 3]`, which is `6`. `FoldLeft`
  calls itself on the tail `rest` of `[x, ...rest]`, so the list decreases
  while the accumulator `step acc x` grows.
- `SymbolChars "🙂ё"` is `['🙂', 'ё']`. Only the primitive `Symbol.Uncons`
  certifies that the rest of a symbol is shorter. A function of your own
  with the same kind does not, and `flick check` refuses the recursion
  (`FLICK-T103`). `"e\u{301}"`, an `e` with a combining accent, is two
  scalars.
- `Ray Board 0 0 1 1 4` reads the main diagonal: four red cells. `Ray` counts
  its `Nat` length down with `Succ m` while `x` and `y` move by `dx` and `dy`.
  A cell past the edge of the board is `Empty`.

Write `type let rec Loop n = Loop n`, and `flick check` reports that `Loop`
calls itself without a smaller argument (`FLICK-T103`). Change an expected
index, for example `Counted 6` after `Sum [1, 2, 3]` to `Counted 7`, and
`flick check` reports that the computed type is another.
