---
title: "FLICK-T133"
---

An arena allocator names where its block lives with a location witness:
`Arena.managed_memory`, `Arena.linear_memory`, `Arena.internal_ram` or
`Arena.external_ram`. A program that mentions a witness other than managed
memory needs a target that can allocate there. The build driver, not the
type checker, raises this code: `flick build`, `flick run` and `flick test`
refuse the program at the witness, before the backend runs, when the
target's backend lacks the location's capability (`memory.linear`,
`memory.internal-ram` or `memory.external-ram`). `flick check` accepts it,
because whether a location exists depends on the target.

JavaScript and Go allocate only in managed memory, so a build for either
refuses this program:

```flick
module App.Device exposing (..)

import Arena
import Memory.Placement exposing (InternalRam)

source : () ->{} Result Arena.Failure (Arena.Allocator InternalRam)
let source () = Arena.allocator Arena.internal_ram
```

The VM builds it: there `Arena.allocator` returns `Unsupported` with a
reason at run time, because the embedder decides which locations have an
allocator. The native backend allocates in linear memory when it builds a
`native/wasm32` module. Direct Wasm has no arenas at all and refuses them with
`FLICK-P012`. Use managed memory for an arena that every target with
arenas supports:

```flick
module App.Portable exposing (..)

import Arena
import Buffer exposing (Managed)

source : () ->{} Result Arena.Failure (Arena.Allocator Managed)
let source () = Arena.allocator Arena.managed_memory
```
