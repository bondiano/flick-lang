# Physical quantities and temperatures

`src/Quantity.fl` is an ordinary module that keeps distances, times, speeds
and temperatures apart. An amount is one `Float` whose type counts metres,
seconds and kelvins, so `per` turns a distance into a speed and `flick check`
refuses the sum of the two. The language and the compiler have nothing for
units: the exponents are type-level integers.

| Type | What it is |
| - | - |
| `Quantity m s k` | an amount in base units; `Distance` is `Quantity 1 0 0`, `Speed` is `Quantity 1 (-1) 0` |
| `PositiveTime` | an elapsed time that can divide: finite and longer than zero |
| `Temperature` | a point on the scale, in kelvins |
| `TemperatureDelta` | a difference of two points, `Quantity 0 0 1`; may be negative |

## Run it from the repository root

Use the checkout's [source setup](../../README.md#build-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick run --project examples/quantities
./target/debug/flick test --project examples/quantities
./target/debug/flick test --project examples/quantities --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

## Rules

- **Constructors are hidden.** `metres`, `kelvins`, `seconds`, `celsius` and
  `kelvin` return a `Result`: NaN and the infinities are errors, and so are a
  time of zero and a temperature below absolute zero.
- **`positive_time` reads a `Duration`.** `Duration.zero` is `NotPositive 0`
  and `Duration.infinity` is `Endless`. `Duration` itself does not change.
- **The offset of 0 °C belongs to points.** `celsius` adds 273.15 and
  `in_celsius` takes it away. `difference` and `shift` never see it, so
  25 °C and 20 °C differ by 5 K.
- **Nothing is rounded inside.** The amounts are doubles, and 25 °C less 20 °C
  is near 5 K. The program rounds to nine places when it prints, and the
  tests of temperatures allow a billionth.
- **Only what is made is checked.** A sum or a product of finite amounts can
  still overflow to infinity.

What the types refuse, with the place of each error, is in
`flick/tests/cli/examples/quantities.rs`: two temperatures added, a time where
a distance is asked for, a speed added to a distance, a constructor.

## What the types cost

An `unboxed type` has no object of its own, but it is not free yet.

| Target | A temperature at run time | A step of a loop over `Float` | The same through a function | Through `Quantity.shift` |
| - | - | - | - | - |
| JavaScript | the number | 0.4 ns | 0.4 ns | 3.3 ns |
| Go | the number in an interface, `flickrt.Value` | 0.4 ns | 0.4 ns | 5.8 ns |
| VM | the number | 2.4 ns | 13 ns | 42 ns |

Release builds, 200 million steps of `point + delta`, processor time less that
of a program without the loop.

- **JavaScript** calls the constructor, a function that returns its argument.
  With that call taken out of the output by hand the loop takes 0.4 ns.
- **Go** keeps a `Float` in a register, and a number in an interface has to be
  allocated: the loop over `Float` runs no garbage collection, the other 105.
- **VM:** measured only. The cause is not known.

## What to take from it

An ordinary package is enough to keep units and points apart. For the
constraint solver of
[#482](https://github.com/bondiano/flick-lang/issues/482):

- **Take** the exponents as indices, `multiply`, `per` and `over`, checked
  constructors, and points apart from differences.
- **Do not take** the module for the inner loop of a solver. Check units at its
  edge and compute on `Float` until the two costs above are gone.
- **Know the limits.** Exponents are whole numbers. A unit is a function, not
  a suffix of a literal. An error shows what a function takes as
  `Quantity 1 0 0`, though its signature says `Distance`.
