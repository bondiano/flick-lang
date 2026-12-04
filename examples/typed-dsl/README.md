# Typed validation DSL

`validate { positive expression }` checks an integer and returns `Ok n` or
`Err NotPositive`. The [Flick guest](plugin/flick/src/Validation/Guest.fl) and
the [Rust guest](plugin/src/lib.rs) implement the same plugin for the
[library](library/src/PositiveDsl.fl) and [app](app/src/Main.fl).

## Build and verify

Run these commands from the repository root with the pinned Rust, Node and
pnpm versions. The Rust guest targets `wasm32-wasip2`. The Flick guest targets
`wasm/component` and uses the compiler's `plugin` world.

```sh
pnpm install --frozen-lockfile
pnpm -C runtime build
pnpm -C packages/effect-ts build
export FLICK_STD_PATH="$PWD/packages/std"
cargo build --locked -p flick --features wasm-plugins
cargo build --locked -p flick-example-typed-dsl --features guest --target wasm32-wasip2 --release
target/debug/flick --offline --project examples/typed-dsl/plugin/flick build --profile release
node examples/typed-dsl/check.mjs
```

The check installs each component into an isolated copy of the same app and
library. It verifies both domain results, name resolution in the caller's
expression, diagnostic codes and UTF-8 byte ranges, completions and hover.
To check two other builds, pass their paths to `check.mjs` in Rust, Flick order.
`just wasm-plugins` includes the example in CI.

To try the Flick guest directly in the example app, install the component at
the path declared in the library manifest. The app prints `Ok 42`.

```sh
cp examples/typed-dsl/plugin/flick/dist/component.wasm examples/typed-dsl/library/validation.wasm
target/debug/flick --offline --project examples/typed-dsl/app run
```

## Edit the Flick plugin

[Guest.fl](plugin/flick/src/Validation/Guest.fl) implements four methods of
`Plugin.Author.CompilerPlugin`. The compiler parses the operand as ordinary
Flick. The plugin splices it into a call to `PositiveDsl.positive`, preserving
the operand's span for type errors. The class supplies defaults for the other
methods, including an empty collection state.

[Entry.fl](plugin/flick/src/Validation/Entry.fl) is generated from the same
WIT contract used by the Rust guest. Regenerate it from the repository root
after changing that interface or the guest module name.

```sh
cargo run --locked -p flick-wit -- --plugin-class-entry flick-plugin/wit plugin Validation.Entry Validation.Guest > examples/typed-dsl/plugin/flick/src/Validation/Entry.fl
```

The [English guide](../../docs/src/content/docs/handbook/typed-dsl.md) and
[Russian guide](../../docs/src/content/docs/ru/handbook/typed-dsl.md) explain
how the library exports the `validate` head. The [benchmark](../../tools/plugin-bench/README.md)
compares both components on the same host. The [recorded baseline](../../tools/plugin-bench/results/typed-dsl-2026-12-04/README.md)
contains the timings, fuel counts and component sizes.
