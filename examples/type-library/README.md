# The type-level library

The core library gives type-level programs a shared set of functions, each
an ordinary `type let`:
- `Row`: the logic of `Truth` (`Not`, `And`, `Or`, `Xor`, `If`) and
  `Compose`;
- `List`: folds, maps, grids, finite sets and parsers of text;
- `Result`: the kind `Outcome` with `Map` and `Traverse`.

This example combines them while the program is checked:
- logic whose second argument is computed only when it is needed;
- a closure that composes two functions;
- a report parsed line by line, which gives the first error;
- a transposed grid and a union of sets;
- a game policy that any placement function of the same kind can play.

Each signature holds only because the index the compiler computes is the one
it names. The program then prints the values those indices label.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick run --project examples/type-library
./target/debug/flick build --project examples/type-library --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

## What the compiler computes

- `And (Xor Yes Yes) (Not No)` is `No`, and the second argument is never
  computed.
- `List.Map (Compose List.Length List.Chars) ["ab", "", "ёж"]` is `[2, 0, 2]`.
  A symbol is counted by its Unicode scalars.
- `List.ParseLines` keeps an empty line inside a report and drops the one
  after its final line feed. `Result.Traverse List.ParseNat` over the lines
  of `"12\n\n7\n"` is `Err EmptyLine`, and over those of `"12\n7\n"` it is
  `Ok [12, 7]`.
- `List.Transpose [[1, 2, 3], [4, 5, 6]]` is `[[1, 4], [2, 5], [3, 6]]`.
- `List.Union [3, 1, 3] [1, 2]` is `[3, 1, 2]`, in the order each item first
  appears.
- `Step 4 (DropAt Red)` plays four moves on a board of columns. Any function
  of the kind `Nat -> List (List Cell) -> List (List Cell)` can take
  `DropAt Red`'s place.

Change an expected index, for example `Ok [12, 7]` to `Ok [12, 8]`, and
`flick check` reports that the computed type is another.
