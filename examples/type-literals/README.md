# Type-level numbers and symbols

Flick computes with numbers and symbols at the type level, where a
`type let` runs while the program is checked. This example takes a symbol
apart by its Unicode scalars and puts it back together, steps around a table
of four seats with the remainder `%`, and appends a digit to a number past 64
bits. Each signature holds only because the index the compiler computes is
the one it names. The program then prints the values those indices label.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick run --project examples/type-literals
./target/debug/flick build --project examples/type-literals --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

## What the compiler computes

- `Symbol.Uncons "🙂ё"` is `Some ('🙂', "ё")`, and `Symbol.Cons` puts a scalar
  back in front. A symbol keeps the scalars as written, without
  normalization: `"e\u{301}"` starts with `'e'`.
- Type-level `Nat` and `Int` numbers are exact. `1844674407370955161`, then
  the digit `6`, gives `18446744073709551616`, one past the largest unsigned
  64-bit number. A number has at most 128 bits: one past that is an error
  of the checker (`FLICK-T100`), never a wrapped value.
- `/` and `%` are Euclidean: `(-1 + 1) % 4` is `0`, and the remainder is never
  negative. A zero divisor, or a `Nat` subtraction below `0`, is outside the
  operation's domain (`FLICK-T096`).

Change an expected index, for example `Seat 0` after `NextSeat 3` to
`Seat 1`, and `flick check` reports that the computed type is another.
