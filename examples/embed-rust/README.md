# Embedding `flick-vm` in Rust

This example compiles `src/Game/Rules.fl` into a standalone `.fvm` image and
drives it from the Rust host program in `vm/flick-vm/examples/embed_rust.rs` using
`flick_vm::embed::EmbeddedVm`:

- `Game.Rules.apply_turn` takes a record `{ score : Int; points : Int }` and
  calls a deterministic Rust host callback (`foreign turn_bonus from "host" "turn_bonus"`).
- `Game.Rules.step_work` runs inside a non-blocking `step(fuel)` loop that
  yields back to the host between fuel slices without sleeping or blocking.

## Build and run

From the repository root:

```sh
flick build --project examples/embed-rust --target vm --out-dir target/embed-examples/rust
cargo run -p flick-vm --example embed_rust -- target/embed-examples/rust/Game.Rules.fvm
```

Or run both the Rust and C embedding examples together:

```sh
just vm-embed
```
