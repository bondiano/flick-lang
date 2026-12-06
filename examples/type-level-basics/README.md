# Type-level basics

A first type-level program, from a truth table to a vector whose length is
in its type. Every result is a signature that holds only for the value the
compiler computes. Change one, and `flick check` reports where it differs.

- [`Basics.Logic`](src/Basics/Logic.fl) uses the core library's
  `Not`, `And`, `Or`, `Xor`, `If` and `Compose`:
  - the full truth tables of `Not`, `And`, `Or` and `Xor`;
  - `If Yes String Int` is `String`, and `If` picks between numbers the
    same way;
  - `List.Map Not [Yes, No]` is `[No, Yes]`;
  - with a local `Add`, `List.Map (Add 10) [1, 2]` is `[11, 12]`. `Add 10`
    is a partial application, a function still waiting for one number;
  - `Compose Not Not Yes` is `Yes`, with the exported `Not` and with a
    local lambda in its place.
- [`Basics.Vec`](src/Basics/Vec.fl) has `SNat n`, a number whose value is
  its type's index, and `Vec n a`, a list of exactly `n` items.
  `replicate (SS (SS SZ)) "x"` is bound at `Vec 2 String`, and the program
  prints its items.
- [`proofs/Basics/Laws.fl`](proofs/Basics/Laws.fl) proves
  `same_type (Truths (List.Map Not [Yes, No])) (Truths [No, Yes]) = refl`.

## Run it from the repository root

Use the checkout's [source setup](../../README.md#try-it-from-source), including
the pinned Rust toolchain, Node.js and pnpm:

```sh
pnpm install --frozen-lockfile
cargo build -p flick

./target/debug/flick check --project examples/type-level-basics
./target/debug/flick prove --project examples/type-level-basics
./target/debug/flick run --project examples/type-level-basics
./target/debug/flick build --project examples/type-level-basics --target go
```

If `flick` is already on your `PATH`, replace `./target/debug/flick` with `flick`.
The program prints what [`expected.stdout`](expected.stdout) holds.

## Where computation ends

`type let`s compute types while the program is checked: the tables, the
mapped lists, the composed functions. No value of them exists when the
program runs.

`replicate` is where the program takes over:
- `SNat n` is an ordinary value whose type carries `n`, a singleton;
- a match on it tells the checker which `n` each branch has;
- so `replicate` can return a `Vec n a` of exactly that length.

The caller chooses the length with a value, `SS (SS SZ)`. The checker
holds the result to it: `pair : Vec 3 String` with the same call is
`FLICK-T003`, as the CLI tests pin.

## A closed reduction is not a law

The proof above is about two lists the kernel can compute to the end.
`refl` holds because both sides reduce to the same type, step by step.

A law about every list is another thing. `List.Map Id xs ~ xs` holds for
all `xs`, but an unknown `xs` does not reduce, so `refl` cannot prove it
(`FLICK-T081`). It would need induction over the list. A wrong closed
result, such as `[No, No]` above, is `FLICK-T080`: the kernel computes it
and finds another type.
