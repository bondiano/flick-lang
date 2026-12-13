# Applicative traversal for `List` and `Option` (`traverse-a`)

An importable Flick source library defining `TraversableA` and `traverse_a` for
`List` and `Option`, paired with a shipment-import application that runs the
same row validator and traversal under both error-accumulating `Validation` and
first-row `Result`.

Whereas `Prelude.traverse` runs a callback with a Flick effect row,
`TraverseA.traverse_a` accepts a callback returning a value in any
`Applicative f`.

| Part | Where |
| - | - |
| Library manifest (`kind = "lib"`, `name = "traverse-a"`, `version = "0.1.0"`) | `library/flick.toml` |
| `TraversableA` class with `List` and `Option` instances | `library/src/TraverseA.fl` |
| Unit and property tests (shipment rows, order preservation, identity and composition laws) | `library/test/TraverseATest.fl` |
| Client app manifest depending on `traverse-a = { path = "../library" }` | `app/flick.toml` |
| Shipment import app exercising `Validation`, `Result`, `Option`, and empty lists | `app/src/Import.fl` |
| Expected stdout shared across VM, JS, and Go | `expected.stdout` |

## Run it from the repository root

Use the checkout's [source setup](../../README.md#build-from-source), including
the pinned Rust toolchain, Node.js, pnpm, and Go (when running the Go target):

```sh
cargo build -p flick

# Library checks and tests (VM, JS, Go)
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick check --project examples/traverse-a/library --warnings-as-errors --offline
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick test --project examples/traverse-a/library --target vm --offline --seed 7
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick test --project examples/traverse-a/library --target js --offline --seed 7
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick test --project examples/traverse-a/library --target go --offline --seed 7

# Shipment import client (VM, JS, Go)
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick run --project examples/traverse-a/app --target vm --offline
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick run --project examples/traverse-a/app --target js --offline
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick run --project examples/traverse-a/app --target go --offline

# Pack a backend-neutral Flick source archive
FLICK_STD_PATH="$PWD/packages/std" ./target/debug/flick pack --project examples/traverse-a/library --target vm --offline --out-dir examples/traverse-a/dist
```

For JS target runs in a fresh checkout, build the JS runtime packages once:

```sh
pnpm install --frozen-lockfile
pnpm -C runtime build
pnpm -C packages/effect-ts build
```

Running `app` prints [`expected.stdout`](expected.stdout) identically on VM, JS,
and Go:

```text
Err ["line 7: missing SKU", "line 7: units must be positive", "line 9: units must be positive"]
Err ["line 7: missing SKU", "line 7: units must be positive"]
Ok (Some { sku = "PEN", units = 2 })
Ok None
Ok []
```

## Validation vs. Result

- Under `Validation (List String)`, `traverse_a validate_line sample` accumulates
  every row's errors in input order: both errors on line 7 and the quantity
  error on line 9.
- Under `Result (List String)`, `traverse_a (validate_line >> Validation.to_result) sample`
  returns both errors from the first invalid row (line 7), because
  `validate_line` accumulated them before converting to `Result`. This specifies
  the returned value; a strict fold may still evaluate later callbacks.
- On `Option`, `Some` valid row yields `Ok (Some { sku = "PEN", units = 2 })`,
  `None` yields `Ok None`, and an empty `List` yields `Ok []`.

## Packing and consuming the source archive

`flick pack --project library --target vm --offline --out-dir ./dist` emits
`traverse-a-0.1.0.tgz` containing `package/flick.toml` and
`package/src/TraverseA.fl`. Another project can unpack that archive and depend
on it via `traverse-a = { path = "../package" }` (or install it with
`flick add traverse-a --url <url> --sha256 <sha>`), then compile and run on VM,
JS, or Go.

## Tests

`library/test/TraverseATest.fl` covers:

- `List`: empty list (`Ok []`), order preservation on valid rows and multi-result
  `List` applicative, error accumulation on lines 7, 7, and 9 with `Validation`,
  and first-row errors on line 7 with `Result`.
- `Option`: valid row (`Ok (Some { sku = "PEN"; units = 2 })`), absent row
  (`Ok None`), and invalid row error reporting.
- `TraversableA` laws: identity (`Identity`) and composition (`ComposeOption`
  with `Validation (List String)`, `ComposeResult` with `Option`) as unit and
  property tests for both `List` and `Option`.
