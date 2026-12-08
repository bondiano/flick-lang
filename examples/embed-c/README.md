# Embedding `flick-vm` in C

This example compiles `src/Game/Score.fl` into a standalone `.fvm` image and
calls `Game.Score.apply_turn` across two turns from a small C99 host (`main.c`)
linked against `flick-vm-c` using only `flick-vm-c/include/flick_vm.h`:

- Creates one `flick_vm_t` in a pure sandbox (`FLICK_CAP_PURE`)
- Registers a deterministic host callback (`"host"` / `"turn_bonus"` returning `+1`)
- Loads one `.fvm` image
- Turn 1: `{ score = 0; points = 2 }` -> `3`
- Turn 2: `{ score = 3; points = 4 }` -> `8`
- Verifies missing export lookup returns `FLICK_ERR_MISSING_EXPORT`
- Frees every handle on both paths and verifies `flick_vm_global_live_handles() == 0`

## Build and run

From the repository root:

```sh
flick build --project examples/embed-c --target vm --out-dir target/embed-examples/c
cargo build -p flick-vm-c --lib
cc -std=c99 -Wall -Wextra -Werror \
  -I flick-vm-c/include \
  examples/embed-c/main.c \
  target/debug/libflick_vm_c.a \
  -lpthread -ldl -lm \
  -o target/embed-examples/c/embed-c-host
./target/embed-examples/c/embed-c-host target/embed-examples/c/Game.Score.fvm
```

Or run both the Rust and C embedding examples and ABI tests together:

```sh
just vm-embed
```
