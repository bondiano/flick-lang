# N0 — Autonomous LLVM Execution Profile Prototype (`#489`)

Standalone prototype validating the first native execution profile (`x86_64-unknown-linux-gnu`) and freestanding WebAssembly target (`wasm32-unknown-unknown`) on pinned LLVM 23 before integrating into the `flick/native` backend component.

## Run

Enter the optional pinned LLVM shell (ordinary Flick compiler/VM development does not require LLVM):

```sh
nix develop .#llvm --command node tools/backend-native-n0/run.mjs --runs 5
```

Pass `--json-out target/llvm-n0-results.json` to save raw measurement samples.

## What this verifies

- **Negative verification gate:** corrupted LLVM IR fails `opt -passes=verify` without writing an output file.
- **Numeric contract (`fixtures/numeric.ll`):** fixed-width wrapping without UB `nsw`/`nuw`, zero-safe division/remainder (`7 / 0 = 0`, `INT_MIN / -1 = INT_MIN`, `INT_MIN % -1 = 0`, `-7 / 2 = -3`), checked overflow intrinsics, and unsafe zero-divisor defect handling.
- **Tail recursion (`fixtures/tail_native.ll`, `fixtures/wasm32_scalar.ll`):** 1,000,000 direct and mutually recursive tail calls at both `-O0` and `-O2` inside a constrained 512 KiB pthread stack (`tailcc` + `musttail` on `x86_64-unknown-linux-gnu`; explicit loop + trampoline on `wasm32-unknown-unknown`).
- **Perceus RC, reuse & scoped arenas (`fixtures/rc_arena.ll`, `runtime_probe.c`):** unique `DropReuse`, LIFO exactly-once finalizers, zero live allocations on acyclic teardown.
- **Closures & ADTs (`fixtures/closures_adt.ll`):** flat closure environment, niche-packed `Option`, unboxed tagged ADT `switch`.
- **UTF-16 strings (`fixtures/strings_utf16.ll`):** BMP + surrogate pair (`U+1F600` = 2 code units), concat, indexing, compare, RC cleanup.
- **Handlers & C ABI (`fixtures/handlers_ffi.ll`):** `#2530` probe `score(1048576, 12345) == 15158`, one-shot continuation frame refusing duplicate `resume`, C-ABI foreign call with retained callback and post-revocation refusal.

See [`docs/backends/native-profile.md`](../../docs/backends/native-profile.md) for the recorded profile decision, LLVM UB audit, and measured baselines.
