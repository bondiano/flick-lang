# Direct Wasm record updates

Run from the repository root with the pinned Node version and a native Flick CLI supporting the `wasm/node` backend.

```sh
node tools/bench/ownership/wasm/bench.mjs --flick target/release/flick --iterations 200000 --samples 9
```

The runner compiles the Flick fixture offline in a temporary directory, using the checkout's standard library and pinned backend component. It executes the emitted release core module on V8. It needs only Node and the compiler. Compilation, instantiation, memory growth, page touching, warmup and verification take place outside the timed interval. Each sample times a loop of exported Wasm calls and records the elapsed nanoseconds for the whole loop. Variant order rotates across samples. All three instances have the same reserved memory capacity. `arenaBytes` measures the change in the guest allocator's watermark, so it remains useful when there are no `memory.grow` calls.

| Variant | Operation in the timed loop | Allocations/update | Bytes copied to build the next row | Guest arena bytes/update |
| --- | --- | ---: | ---: | ---: |
| `current` | Real compiled record spread. Build an 8-byte right-hand record, then copy eight fields into a new 32-byte row. | 2 | 32 | 40 |
| `copy` | Hand-specialized, same-shape persistent update. Allocate a row, perform `memory.copy` for 32 bytes and set the two changed fields. | 1 | 32 | 32 |
| `owned` | Same two assignments on a privately owned input row. | 0 | 0 | 0 |

Allocation and copy counts come from the inspected module and candidate bodies. The runner independently checks the allocator watermark for every run. Compare `copy` with `owned` to isolate the benefit of storage reuse. `current` also includes the cost of the general spread and its right-hand record. The current backend implements the two paths in `backends/wasm/src/codegen/aggregate.rs` (`overlay` and `updated_record`).

`variants.mjs` accepts the SHA-256 of the audited release module and substitutes one function body. The original calling convention, closure dispatch, allocator and persistent fallback are byte-identical across all variants. The fixture's eight contiguous `Int` fields occupy 32 bytes. Both updated values derive from the old `a`. Every run checks both new values and all six untouched fields against an arithmetic oracle. A signed-overflow case checks wrapping behavior. The shared control retains an intermediate address, calls the original `Bench.fallback` on this aliased step and then resumes the candidate on the new row. It checks all fields in both surviving versions. An optimizing compiler would have to prove exclusive access before selecting `owned`.
