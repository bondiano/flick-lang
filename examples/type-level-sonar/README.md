# Sonar Sweep at the type level

[Sonar Sweep](https://adventofcode.com/2021/day/1), solved while the program
is checked. The report is one `Symbol` literal, and every step from it to
the two answers is a `type let` written here, in
[`src/App/Sonar.fl`](src/App/Sonar.fl):
- `SymbolChars` takes the symbol apart with `Symbol.Uncons`, one Unicode
  scalar at a time;
- `Lines` splits the scalars at each line feed, and the one after the final
  line feed is no line;
- `ParseNat` reads a line of ASCII digits. An empty line is `EmptyLine`, and
  the first other scalar, a carriage return or a full-width digit too, is
  `BadDigit` of that scalar;
- `Measurements` is `Result.Traverse ParseNat` over the lines: all the
  measurements, or the first line that is not one;
- `CountAhead k` counts the measurements that are larger than the one `k`
  places before them. Part one is `CountAhead 1`, part two `CountAhead 3`.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick check --project examples/type-level-sonar
./target/debug/flick prove --project examples/type-level-sonar
./target/debug/flick run --project examples/type-level-sonar
./target/debug/flick build --project examples/type-level-sonar --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

`flick check` checks the signatures of [`src/App/Main.fl`](src/App/Main.fl).
Each one holds only because the index the compiler computes is the one it
names: the ten measurements, `Ok 7` and `Ok 5`, and the short inputs below.
`flick prove` checks [`proofs/App/Answers.fl`](proofs/App/Answers.fl), where
`same_type` compares each answer computed from the report with the literal
the puzzle gives. Its kernel reduces both sides again on its own and
retraces every step of the checker before it accepts `refl`.

## What the compiler computes

- `Symbol.Uncons "🙂ё"` is `Some ('🙂', "ё")`: one scalar, as written.
- `Measurements ""` is `Ok []` and `Measurements "1\n2\n"` is `Ok [1, 2]`.
  `Measurements "1\n\n2"` is `Err EmptyLine`, and `Measurements "1x\n2!"` is
  `Err (BadDigit 'x')`, the first error only.
- `List.Map ParseNat [['1'], [], ['2']]` is a result for each line,
  `[Ok 1, Err EmptyLine, Ok 2]`; `Result.Traverse` gives one result for all.
- `WindowIncreases [1, 2, 3]` is `0`: no measurement has another three
  places before it. `WindowIncreases [4, 7, 8, 4]` is `0` and
  `WindowIncreases [4, 7, 8, 5]` is `1`.

## Why part two compares measurements three apart

Part two compares the sum of each window of three measurements with the sum
of the window one place before it. Two windows in a row share their middle
measurements:

```text
earlier:  a + b + c
later:        b + c + d
```

The later sum is larger exactly when `d > a`, and `d` is three places after
`a`. So `CountAhead 3` counts the same increases without adding up a window.
Equal sums, as in `[4, 7, 8, 4]`, are no increase.

Change an expected index, for example `Ok 5` to `Ok 6` in
`proofs/App/Answers.fl`, and `flick prove` reports that the two types differ
(`FLICK-T080`).
