---
title: "FLICK-T145"
---

A function marked `@no_alloc` has to run from entry to return without
allocating memory, also when it fails, and the target has to confirm it. The
build driver raises this code, not the type checker: whether a function
allocates depends on the target and on the build profile. `flick check` accepts
the program.

JavaScript and Go cannot confirm it. The JavaScript engine and the Go compiler
decide on their own what goes to the heap, so a build for either refuses this
program:

```flick
module App.Example exposing (square)

@no_alloc
square : Int -> Int
let square x = x * x
```

If only one target has to give the guarantee, name it. Other targets then build
the function as usual, without the guarantee:

```flick
module App.Example exposing (square)

@no_alloc when wasm
square : Int -> Int
let square x = x * x
```

Direct WebAssembly and the Engine of the VM confirm the demand, or name the
place and the calls that lead to an allocation. The VM keeps more values in
objects than direct WebAssembly does, `Int64` and mutable variables among them,
so it can refuse a function that WebAssembly confirms.

`@no_alloc` says nothing about stack depth, running time or copying into memory
that already exists.
