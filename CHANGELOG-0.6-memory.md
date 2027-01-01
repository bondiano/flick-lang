# Changelog of memory and buffers in Flick 0.6

The part of the [changelog](CHANGELOG.md) on local arrays, buffers, arenas and
the storage that a foreign function or a WebAssembly host gets.

## Unreleased

- A [host of a `native/wasm32` core module](docs/src/content/docs/reference/backends.md#bytes-at-the-boundary-of-a-module)
  reads `Bytes` in the memory of the module: `program.mjs` exports `bytesOf`,
  whose views check the address, the length and who owns the value.
- A `native/wasm32` module stops when its host gives it no more memory. Before, it
  wrote at address 0 and went on with wrong values, such as broken JSON or a tree
  that was freed already.
- A call of a `native/wasm32` component takes any number of lists of any size that
  fit in its memory. Before, 17 lists of 60,000 bytes ended it, and a list of more
  than 16 MiB was written at address 0. A list that ends outside the memory is
  refused, whatever its items are.
- **Refused now:** an import of a `native/wasm32` core module that takes a `Range`
  or a `Writer` is `FLICK-P012`. Its host got the address of an object that
  nothing described.
- On Go a [local array](docs/src/content/docs/reference/regions.md#local-arrays)
  keeps numbers and `Bool` in their own width: 1024 `UInt8` take 1 KB, not 16,
  and 16,384 reads or writes 0.02 ms, not 2.4 to 5. A release build for JS does
  so for 40 or more numbers of up to 4 bytes: 1 KB, not 8.
- On Go a loop over a lent slot of a
  [`BufferPool`](docs/src/content/docs/reference/regions.md) allocates nothing
  and is 2 to 3 times faster. A lease that was returned is refused when it is
  returned again, also after its slot was lent to another holder.
- On JS, elements of a lent slot and of a `Local.Array` are read and written up to
  15 times faster in a release build. A function over local state that calls
  itself last is a loop, on Go too; before, some 6,000 calls ended in
  `RangeError` on JS. The refusal of a returned lease holds here as well.
- `FLICK_MEMORY=run.json` makes a Go program write what its run took: objects,
  heap, arenas and static areas. `flick build --memory-report`
  [shows it](docs/src/content/docs/reference/codegen.md#what-is-known-about-memory-on-go)
  for that very file, with the Go compiler, its settings and every
  `Static.area`. A `Buffer.Stack` gives one error there, not several.
  On JS [a preload](docs/src/content/docs/reference/codegen.md#what-a-run-took)
  writes it: blocks, views, leases, copies and what the engine still holds.
- Mutable buffers have [the same conversions](docs/src/content/docs/reference/ownership.md#copying-freezing-and-thawing-buffers):
  `snapshot`, `freeze` and `thaw` for elements that cannot change, `clone` for
  another mutable buffer. `OwnedArray.freeze` takes the only owner.
  `Buffer.Local.freeze` took none and is `Buffer.Local.to_list` now.
- `OwnedArray.freeze_unique` and `thaw_unique` [keep the storage](docs/src/content/docs/reference/ownership.md#reusing-the-storage).
  On JavaScript `share` and `freeze_zero_copy` make it a list without a copy;
  other targets refuse them.
- A Go function can [read or write the bytes of a pool's slot in place](docs/src/content/docs/reference/ffi.md#bytes-in-place),
  as a `[]byte` that is exactly the lent range, or take the whole slot and
  return it later.
- **What JavaScript gets changes:** `Bytes` at a foreign call are a
  [`Uint8Array`](docs/src/content/docs/reference/ffi.md#bytes-on-javascript),
  copied both ways. Before, a host got an object of the runtime and could return
  only such an object. `flick ffi import` reads `Uint8Array` as `Bytes`.
- `Js.Buffer` owns one `ArrayBuffer`. A JavaScript function reads and writes it in
  place, and `Js.Buffer.transfer` gives its memory to a worker without a copy.
- `Js.Shared` has [`Int` cells that several JavaScript workers](docs/src/content/docs/reference/ffi.md#cells-that-workers-share)
  read and change at once, each operation in one step for all of them.
- A `native/wasm32` module runs `scope`, arenas, buffer pools and static areas in
  [its linear memory](docs/src/content/docs/reference/regions.md#storage-of-a-nativewasm32-module),
  also behind WIT. A stack that is too deep stops it; before, it wrote over
  data. Debug builds of `flick/native` run a loop over a `mut` region in
  constant stack.
- **Refused now:** `flick/native` counts a call of a function of its runtime that
  is not known to take no memory as an allocation, so it refuses some
  `@no_alloc` functions it let pass before.
  `--memory-report` shows the stack of a `native` WebAssembly module, the
  `Static.area` values of a library and what
  [the adapters of a component](docs/src/content/docs/reference/cli.md#memory-profile-and-report)
  copy.
- **Refused now:** a foreign function that takes a `Range` or a `Writer` with a
  wider row than `mut u`, such as `{mut u | r}` or `{IO, mut u}`, or without
  `retention call` and `reviewed`, is `FLICK-F001`. Some of these compiled before.
  A JavaScript function that takes a `Lease` of `UInt8` is `FLICK-F013`; a program
  for a VM host needs `[build] target = "vm"`.
