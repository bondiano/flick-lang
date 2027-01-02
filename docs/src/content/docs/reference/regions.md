---
title: "Regions and captures"
---

A `scope` releases what it acquired when its body ends, and the checker
proves that nothing uses it afterwards (see [Resources](../../spec/05-errors-and-concurrency/#resources), [Static regions and captures](../../spec/05-errors-and-concurrency/#static-regions-and-captures)). Regions are checked after types and effects; there is no early
close and no linearity: a resource may be used any number of times while its
scope is open. For scoped resources the checker tracks where a value
**uses** a region. A value may keep a handle past the end of its scope, provided
nothing uses it there.

## Scopes and owners

```flick
# import File exposing (Path, FileSystem, OpenError, ReadError)
#
read_config : Path ->{Async, FileSystem; OpenError, ReadError} String
let read_config path =
  scope {
    let file = File.open_scoped path
    File.read_all file
  }
```

Each `scope { … }` makes a fresh region, a rigid type that no type outside
the scope may mention, and the owner of what is acquired inside. An
operation that acquires a resource of region `s` needs the service
`Scope s` of `Prelude`, and each `scope` provides `Scope` of its own region
only, the way `provide` provides a service. A call whose region is not known
otherwise acquires into the innermost `scope`. A function may pass the
requirement on to its caller's scope by naming it in its signature:

```flick
# import File exposing (File, Path, FileSystem, OpenError)
#
open_two : forall s. Path ->{Async, FileSystem, Scope s; OpenError} (File s, File s)
let open_two = (File.open_scoped _1, File.open_scoped _1)
```

`scope s { … }` names the region `s` in the types of its body and binds the
owner `s : Fiber.Owner s` in its values. A `scope` is a runtime construct: a
pure function cannot open one (`FLICK-E001`). A call that needs `Scope s`
outside every scope and without it in the signature is `FLICK-G004`.

A call needing `Scope s` of an outer region passes through the inner scopes
to the one that owns `s`, and the resource is released when that scope
closes. The compiler hands the call its owner lexically: the owner of a
region is never looked up by whatever scope happens to be innermost when
the call runs.

```flick
# import File exposing (File, Path, FileSystem, OpenError)
#
keep : forall s. Path ->{Async, FileSystem, Scope s; OpenError} File s
let keep path =
  acquire : Unit ->{Async, FileSystem, Scope s; OpenError} File s
  let acquire () = File.open_scoped path
  scope {
    let local = File.open_scoped path
    acquire ()
  }
```

Here `local` is released when the inner `scope` ends, and the file `keep`
returns when the caller's scope does.

`scope s { body }` lowers to `Scope.run (fun s -> body)`. `Scope.run` takes a
function polymorphic in the region, so a function can receive the body as a
value:

```flick
with_region : (forall s. Fiber.Owner s ->{Scope s; none} String) ->{} String
let with_region = Scope.run _
```

Lowering to `Scope.run` does not mean source typing equivalence, so `scope`
stays a core language construct rather than moving to `Scope.run` or a syntax
plugin ([E12, #434](https://github.com/bondiano/flick-lang/issues/434)). A
first-class closure boundary cannot preserve:

- assignments to an enclosing `let mut` variable (`FLICK-G005`), lexical loop
  `break`/`continue` (`FLICK-T071`), or lexical `defer`/`errdefer` binding
  (`FLICK-G004`);
- lexical region nesting for a rank-2 `forall s.` callback: `Fiber.Outlives`
  for outer resources (`FLICK-G003`), `Fiber.Provided` for outer providers
  (`FLICK-G003`), nested acquisition into an enclosing `Scope outer` alongside
  the inner `{Scope s | r}`, and binding `s` as a region type name inside the
  body.

## Private mutable storage

Each evaluation of `mut { … }` opens a fresh storage region. A helper can
name that region in its signature. Here `counter` allocates a record in
`s`, and `increment` writes to the same record. Each call to `answer ()`
returns `42`.

```flick
type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter value = { value = value }

increment : Local s Counter ->{mut s} Unit
let increment c =
  c.value = c.value + 1

answer : Unit -> Int
let answer () = mut {
  let c = counter 41
  increment c
  c.value
}
```

`mut outer { … }` gives the region a name that types in the block can use,
for example `Local outer Counter`. An inner block handles its own region.
A write through an outer handle still requires the outer region, and a
write to an external `Ref` still requires a runtime arrow.

The block may return the scalar `c.value`, an immutable copy, or a closure
over that copy. The cell `c` and a closure that retains it must stay in
the block. Putting the cell in a record or hiding its type in a constructor
preserves this restriction.

Flick does not infer a `mut` block: local state used outside a block or a
`->{mut s}` arrow is `FLICK-E001`, and implicit region insertion is
[deferred](../../contributing/implementation-decisions/#resolutions-of-gaps-in-the-specification).
When `FLICK-E001` fires inside a function whose declared signature ends in a
bare `->`, `flick check --fix` and editor quick fixes offer a safe fix that
wraps the body in `mut { … }` whenever the wrapped function checks cleanly.

### Local state that fails

`mut s` is an element of a row of services, so a local arrow may also fail:
`->{mut s; Full}`. `capped 0` is `2`; `capped 2` is `30`, because the
second `bump` fails and the handler runs on the same counter.

```flick
type error Full = Full Int

type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter value = { value = value }

bump : Local s Counter ->{mut s; Full} Unit
let bump c = if c.value >= 3 then Fail.fail (Full c.value) else c.value = c.value + 1

capped : Int -> Int
let capped start = mut {
  let c = counter start
  try
    bump c
    bump c
  with
  | Full n -> c.value = n * 10
  c.value
}
```

- A local arrow, `->{mut s}` or `->{mut s; E}`, runs local code alone. In its
  body, and in a `mut` block of a pure function, the block's storage
  operations, calls of local arrows, `Fail.fail` and `try` are allowed. Any
  other runtime call, `Ref.get` and other `->{}` steps included, is
  `FLICK-E001`.
- In a pure function every error must be handled inside the block:
  one that leaves it is `FLICK-E002`. In a local arrow it must fit the
  arrow's own errors.
- `->{mut s, Log; E}` is an ordinary runtime arrow that also needs the
  region `s`. Only the `mut` block that made `s` discharges `mut s`; its other
  services and errors go on to the enclosing function. An error that leaves
  a block may not hold one of its cells (`FLICK-G002`).
- A row holds one `mut` element: `->{mut s, mut t}` is `FLICK-T003`.

### Functions of a row variable

A function of a row variable, such as `List.each`, may run local
callbacks in a `mut` block of a pure function when it passes its row
through: each runtime step it takes of its own is a call at that row or a
raise. The checker decides it from the function's body, and a foreign
binding with no Flick body declares it with `passes r` (`List.each`,
`List.map`, `List.fold_left`). A call is accepted when the row then
holds local state of the block alone; otherwise it is `FLICK-E001`.

```flick
type alias Tally = { mut total : Int }

tally : Int ->{mut s} Local s Tally
let tally n = { total = n }

total : List Int -> Int
let total xs = mut {
  let t = tally 0
  List.each (if _1 > 0 then t.total = t.total + _1) xs
  t.total
}
```

A function that also takes a step of its own, such as a `Ref.set`, does not
pass its row through: a block of a pure function cannot call it. In a
runtime function, a block provides `mut s` to the rows of its calls, so any
such function may run its callbacks there.

### Local arrays

`Local.Array` keeps a fixed number of elements in the local state of a
`mut` block. `make n x` has `n` elements, each `x`; `initialize n f` has
`f 0`, …, `f (n - 1)`; `from_list xs` copies a list. A length below 1 makes
an empty array. `get` and `set` take an index from `0` to `length a - 1`. Any
other index, the first invalid ones `-1` and `length a` included, fails with
`IndexError { index; length }`, and a failed `set` leaves every element as it
was. `to_list` copies the current elements. Each call of `summed ()` makes an
array of its own and returns `43`.

```flick
summed : Unit -> Int
let summed () = mut {
  let a = Local.Array.make 4 1
  try
    Local.Array.set a 1 20
    Local.Array.set a 3 21
    List.sum (Local.Array.to_list a)
  with
  | Local.Array.IndexError _ -> -1
}
```

- `Array s a` belongs to the region `s` of its block. The array, a closure
  that reads it, or a record that holds it cannot leave the block
  (`FLICK-G002`), and outside the block an operation needs `->{mut s}`
  (`FLICK-E001`).
- `get` and `set` are `->{mut s; IndexError}`. A pure function handles
  `IndexError` inside its block (`FLICK-E002`); a helper may pass it on.
- Elements are unrestricted values: `make` puts its one value in every slot,
  a mutable handle included, and `get` reads an element without removing it.
  A `linear` or `affine` element is `FLICK-C001`. An element may be a handle
  of the array's block or of an outer one, but not of an inner block
  (`FLICK-T003`).
- The function of `initialize` is pure, so it cannot allocate local state;
  `make` the array, then `set` its elements.
- JS keeps the elements in a JavaScript array and Go in a slice, so `get`,
  `set` and `length` take constant time. Go packs numbers of a fixed width
  and `Bool` into a slice of their own type: a `UInt8` or a `Bool` takes one
  byte, a `UInt16` two, an `Int` or a `Float32` four and a `Float` eight. Any
  other element, `String`, `BigInt`, a record or an option among them, takes
  the 16 bytes of a Go interface and what it points to. The type of the
  elements decides, not the function that makes the array, and a fixed length
  does not promise the stack. A release build for JS keeps 40 or more numbers
  of up to four bytes, so all but `Float`, `Int64` and `UInt64`, in a typed
  array such as `Uint8Array`, with the same widths. It does so where the code
  that makes the array knows the type or is called with it known; a shorter
  array, any other element and a debug build have the ordinary array of 8
  bytes a slot. `to_list` always gives an ordinary list. Both VM tiers, Reference and the Engine, keep
  the elements in a list in a cell for now: there `set` copies them and takes
  time proportional to the length.

## Scoped arenas

`Arena s` (`import Arena`) allocates values into storage owned by the region
`s` rather than relying on individual resource finalizers:

- `Arena.make : Unit ->{Scope s} Arena s` creates an arena owned by the
  compiler-selected owner for `Scope s` (not necessarily the innermost scope or
  provider).
- `Arena.alloc : Arena s -> a^c ->{Alloc} Arena.Value s (a^c)` moves a value into a
  strong slot of the arena and returns a nonowning view `Arena.Value s (a^c)`.
- `Arena.get : Arena.Value s (a^c) ->{State} a^c` reads an ordinary immutable value
  from the slot. The returned value has its own lifetime and may survive after
  the scope closes.

```flick
# import Arena
#
read_scoped : Unit ->{State} String
let read_scoped () = scope {
  let arena = Arena.make ()
  let view = Arena.alloc arena "owned"
  Scope.add_finalizer (task { ignore (Arena.get view) })
  Arena.get view
}
```

### Owner lifetime and close order

An arena belongs to its lexical owner and closes as part of that owner's
phased close (see [Resources](../resources/#order-and-outcome) and
[Runtime](../runtime/)), whether the scope exits normally, fails with a typed
error or defect, is interrupted/cancelled, or unwinds through an effect-handler
signal (`abort`, `control` discontinuation, or a failing `tail` arm):

1. Admission of new child fibers ends (`C0`) and closing hooks run (`C1`).
2. Owned children are interrupted and awaited with their supervisors (`C2`–`C3`),
   and tracked pending foreign work settles (`C4`). Arena storage stays live
   throughout so children and settling callbacks can still read it.
3. Registered finalizers (`Scope.add_finalizer`, `Scope.defer`, `Resource.own`,
   `Resource.acquire_release`) run in reverse registration order (LIFO, `C5`),
   even when an earlier finalizer reads an arena allocated later, or when a
   finalizer creates an additional arena in the finalizing owner.
4. Only after every child, pending foreign call, and finalizer has finished are
   all arena slots detached and retired exactly once (`C6`). Re-closing an
   already-closed owner is idempotent and releases nothing further; late arena
   operations against closed storage or a closed owner fail cleanly instead of
   reading freed memory.

Because owner selection is lexical, a helper requiring `Scope s` allocates into
the enclosing `scope` even when invoked inside a `provide` layer or persistent
`Context`, and an arena created in an outer `scope` stays live across nested
inner scopes:

```flick
# import Arena
#
# service Label =
#   label : Unit -> String
#
alloc_in_caller : forall s. String ->{Alloc, Scope s} Arena.Value s String
let alloc_in_caller text =
  let arena = Arena.make ()
  Arena.alloc arena text

provided_arenas : Layer none none {Label} ->{State} String
let provided_arenas layer = scope {
  let outer_view = provide layer {
    alloc_in_caller (Label.label ())
  }
  let combined = scope {
    let inner = Arena.alloc (Arena.make ()) "inner"
    Arena.get inner ++ "+" ++ Arena.get outer_view
  }
  combined
}
```

### Retention versus use (`T4'` / `SafeUse`)

`Arena s` follows Flick's **typing by use** contract (`T4'` / `SafeUse`), not
an escape-only prohibition on holding handles:

- **Retaining a view without dereferencing it is allowed.** Returning or
  storing a closure, `task`, record, or `Context` that merely retains an
  `Arena.Value s a` (or drops/ignores it after the scope closes) does not use
  region `s` and is accepted. Dropping a retired view never touches freed arena
  storage.
- **Using an arena or view after its region closes is rejected (`FLICK-G002`).**
  Calling `Arena.get` or `Arena.alloc` needs region `s` live at the call site;
  capturing such a use in a closure or `task` that outlives the scope is a
  compile-time error (`FLICK-G002`), and keeping such work on an outer owner
  that outlives `s` is rejected with `FLICK-G003`.

```flick
# import Arena
#
retain_without_use : Unit ->{State} (String, Unit -> Unit)
let retain_without_use () = scope {
  let arena = Arena.make ()
  let view = Arena.alloc arena "kept"
  (Arena.get view, fun () -> ignore view)
}
```

```flick fail G002
# import Arena
# import Ref
#
read_after_close : Unit ->{Alloc} (Unit ->{State} String)
let read_after_close () = scope {
  let arena = Arena.make ()
  let view = Arena.alloc arena "closed"
  fun () -> Arena.get view
}
```

### Budgeted arenas

`Arena.make` draws its slots from the target's ordinary memory with no
limit. `Arena.make_in` reserves a byte budget from an explicit allocator
once, and every later request either fits what remains or fails:

- `Arena.allocator : Arena.Location m -> Result Arena.Failure (Arena.Allocator m)`
  gives the allocator of a location: `Arena.managed_memory`,
  `Arena.linear_memory`, `Arena.internal_ram` or `Arena.external_ram`. An
  allocator lives as long as the program, so it outlives every arena drawn
  from it and every finalizer of that arena. A refusal never falls back to
  another location.
- `Arena.budget : Int -> Option Arena.Budget` accepts one byte or more.
- `Arena.make_in : Arena.Allocator m -> Arena.Budget ->{Scope s} Result Arena.Failure (Arena.Placed s m)`
  reserves the whole budget in the owner of `s`, as `Arena.make` does. The
  block returns to its allocator once, after the owner's finalizers, whether
  the scope succeeds, fails or is interrupted.
- `Arena.place : Arena.Placed s m -> a^c ->{State} Result (Arena.Failure, a^c) (Arena.Value s (a^c))`
  keeps a value in a slot; a refusal hands the value back.
- `Arena.buffer_in : Arena.Placed s m -> Arena.Layout a n -> a ->{State, Scope s} Result Arena.Failure (Arena.Buffer s m n a)`
  builds `n` fixed-width elements, all equal to the fill value. A layout
  names the element (`Arena.u8`, `Arena.u16`, `Arena.u32`, `Arena.i32`,
  `Arena.i64`, `Arena.f32` or `Arena.f64`), the alignment and the capacity.
- `Arena.read` and `Arena.write` take a `Fin n` index and need `State` and
  region `s` live, as does `Arena.copy_out`, which copies the elements into
  an ordinary list. `Arena.remaining` reads the budget, so it needs `State`.
  `Arena.capacity` is pure, fixed when the buffer was reserved.
  `Arena.aligned` gives `Aligned` evidence checked on the buffer's actual
  start.

A request, a read or a write observes or changes memory that other code can
reach, so it needs `State`, as `Ref.set` does.

Every request costs its padding, its payload and `Arena.slot_bytes`
(16 bytes) for its slot record, on every target. Placing a value costs only
the slot record. A request that does not fit fails with
`Exhausted { requested; remaining }`, a layout whose alignment is not a
power of two at least the element's fails with `InvalidLayout`, and a size
that overflows fails with `Overflow`. A failed request leaves every slot,
every element and the remaining budget unchanged. A write never allocates
and never changes the budget.

```flick
# import Arena
# import Buffer
#
default_and_explicit : Unit ->{State} String
let default_and_explicit () = scope {
  let slots = Arena.make ()
  let first = Arena.get (Arena.alloc slots "default")
  match (Arena.allocator Arena.managed_memory, Arena.budget 64) with
  | (Ok source, Some limit) ->
    match Arena.make_in source limit with
    | Ok arena ->
      let layout = { element = Arena.u8; align = 1; capacity = Buffer.one }
      match Arena.buffer_in arena layout 7 with
      | Ok bytes ->
        // one byte of payload and a 16-byte slot record out of 64
        first ++ " " ++ show (Arena.copy_out bytes) ++ " " ++ show (Arena.remaining arena)
      | Err _ -> "exhausted"
    | Err _ -> "no block"
  | _ -> "no allocator"
}
```

A buffer follows the same rules as a slot: reading or writing it after its
scope closes is `FLICK-G002`, and so is reading it inside a closure that
outlives the scope. Inside a `borrow_owned` callback, a nested one included,
a read or write is `FLICK-E002`: the callback's effects include neither
`State` nor `Scope s`.

Which locations exist depends on the target:

| Target | Managed memory | Linear memory, internal and external RAM |
| - | - | - |
| VM (Reference and Engine) | allocates | `Unsupported` with a reason at run time; the embedder decides |
| JavaScript, Go | allocates | refused at build time with `FLICK-T133` at the witness |
| `flick/native` on a host | allocates | refused at build time with `FLICK-T133` at the witness |
| `flick/native`, `native/wasm32*` | allocates | linear memory allocates; RAM is refused with `FLICK-T133` |
| Direct Wasm (`flick/wasm`) | no arenas: `FLICK-P012` at build time | no arenas |

`FLICK-T133` is raised by the build driver before the backend runs, not by
the checker: `flick check` accepts the program, since whether a location
exists depends on the target. Elements are little-endian, and a block starts
on an 8-byte boundary on every target.

#### Storage of a `native/wasm32` module

Each instance has a linear memory of its own, and every block lies there. So
`Arena.managed_memory` and `Arena.linear_memory` draw from the same place, and
the second one says so in the type. `Arena.make_in` returns `Err` for a budget
the memory cannot grow to, and nothing changes. A block that goes back is used
again before the memory grows.

A module has exports and no `main` that runs first, so it reserves a static
area when the program first uses it. An area that does not fit stops the
instance.

A core module built with `wasm-cabi = true` exports counters that tell apart
what the memory holds. Each one takes no arguments and returns an `i32`:

| Export | Counts |
| - | - |
| `flick_memory_grown_pages` | pages added since the instance started |
| `flick_storage_payload_bytes`, `flick_storage_payload_peak_bytes` | the blocks of arenas, pools and static areas, now and at most |
| `flick_storage_record_bytes`, `flick_storage_record_peak_bytes` | what the runtime notes about them: slots, holders and what a scope closes |
| `flick_heap_live_bytes`, `flick_heap_peak_live_bytes` | the other values of the program |
| `flick_heap_allocations` | objects made since the start |

The stack has a range of its own below the data. A recursion too deep for it
stops the instance and does not write into a block.

`Scope.defer` learns here whether the scope succeeded or ended with an error.
A defect stops the instance, so no finalizer runs after one.

### Buffer pools

`BufferPool` reserves a fixed set of equal buffers in a budgeted arena and
lends each one to a single lease at a time. `Pool` manages general
asynchronous resources instead and keeps its own behavior.

- `BufferPool.make_in : Arena.Placed s m -> Arena.Layout a n -> Int -> a ->{State, Scope s} Result Arena.Failure (BufferPool.BufferPool s m n a)`
  reserves the given number of slots in one request and fills each one with
  the fill value. It costs a slot record for the pool and, for each slot,
  what `Arena.buffer_in` charges for the layout. A refused request changes
  nothing in the arena, and a pool without slots is `InvalidLayout`.
- `BufferPool.acquire : Fiber.Outlives {s} t => BufferPool.BufferPool s m n a ->{State, Scope t} Result BufferPool.Exhausted (BufferPool.Lease t m n a)`
  leases a free slot to the scope of `t` without waiting. When every slot
  is out, it returns `Exhausted` at once.
- `BufferPool.release : BufferPool.Lease t m n a ->{State} Unit` returns the
  slot. It takes no pool, so a lease cannot go back to the wrong one.
- `BufferPool.borrow : BufferPool.Lease t m n a -> Once (forall u. BufferPool.Slot u n a ->{mut u} b) ->{State} b`
  lends the slot's elements to a callback, as `borrow_owned` lends a cell.
  `BufferPool.read`, `write`, `fill` and `copy_out` work on the `Slot`
  inside it, and `BufferPool.capacity` is pure.
  `BufferPool.lend` and `lend_writer` lend a part of the slot
  [in place](../buffers/#ranges-in-place).
- `BufferPool.slots` is pure. `BufferPool.free` counts the free slots and
  needs `State`.

A `Lease` is a `linear type`, released exactly once: dropping one is
`FLICK-T107`, and using it after its release is `FLICK-T106`. Nothing that
reaches a slot leaves its callback (`FLICK-T134`), and the lease is frozen
while it is lent (`FLICK-T135`). A lease belongs to the scope that acquired
it. When that scope closes without releasing it, cancelled or failed, the
close returns the slot once: after every finalizer of the scope, which still
finds the slot taken, and before the scope's own arenas close. So release the
lease before you raise an error, or return it in the result: an error that
leaves a live lease behind keeps its slot taken until that close.

The pool fills every slot when it is made. Ordinary leases keep the elements
their previous holder left. For sensitive data, use `BufferPool.acquire_zeroed`.
It has the same signature and exhaustion behavior as `acquire`. It zeroes
every element before handing out the lease and again on release or scope
close, including cancellation. The next ordinary lease sees zeroes. A failed
acquisition leaves held slots untouched.

Clearing takes time proportional to the slot size. It covers only the slot.
Copies made with `copy_out` and other copies remain the caller's responsibility.
Acquiring, releasing and lending leave the arena budget unchanged.

A pool that is running reserves nothing more and copies no slot: every turn
uses the block it was made with. What a turn still takes is a small object
around the lease, such as the `Ok` of `acquire`, so
[`@no_alloc`](../syntax/#functions-that-do-not-allocate) counts it. Refusing
with `Exhausted` takes no slot memory either. A copy is made by `copy_out`, by
every lease a program hands to a function of its embedding host, and by a host
that writes back with `complete_lease`. On Go, code that knows the element type
reads and writes a slot or an arena buffer in Go's own type: a loop over a slot
that is lent allocates nothing.

```flick
# import Arena
# import Buffer
# import BufferPool
#
reuse : Unit ->{State} String
let reuse () = scope {
  match (Arena.allocator Arena.managed_memory, Arena.budget 64) with
  | (Ok source, Some limit) ->
    match Arena.make_in source limit with
    | Ok arena ->
      let layout = { element = Arena.u8; align = 1; capacity = Buffer.one }
      match BufferPool.make_in arena layout 1 0 with
      | Ok pool ->
        match BufferPool.acquire pool with
        | Ok lease ->
          BufferPool.borrow lease (BufferPool.fill 9 _)
          let elements = BufferPool.borrow lease (BufferPool.copy_out _)
          BufferPool.release lease
          show elements ++ ", free " ++ show (BufferPool.free pool)
        | Err BufferPool.Exhausted -> "exhausted"
      | Err _ -> "no pool"
    | Err _ -> "no block"
  | _ -> "no allocator"
}
```

A Rust host that embeds the VM may work with a leased slot by itself, as a
device does. The slot then stays taken until the host says that it stopped,
also when the lease went back before, by `release`, by cancellation or with
its scope. Until then `free` does not count the slot and `acquire` does not
lend it. See [embedding the VM](../vm/#embedding-the-vm).
On the other targets an external function has the lease only for the time of
its call.

Pools run on the VM, JavaScript, Go and `flick/native`, also as
`native/wasm32`. Direct Wasm refuses them with `FLICK-P012` at build time, as
it refuses arenas.

### Static areas and tables

`Static` reserves storage before the program runs. Each instance of the
program has its own: a Go process, a JavaScript runtime, a VM session. The
instance fills every area and table before `main` and again when it is
reset, and none of them outlives it.

- `Static.area : Arena.Location m -> Arena.Layout a n -> a -> Static.Area m n a`
  reserves `n` elements of the layout, each set to the fill.
- `Static.table : Arena.Location m -> Arena.Layout a n -> List a -> Static.Table m n a`
  holds read-only data: exactly `n` values.
- `Static.claim : Static.Area m n a ->{State, Scope t} Result Static.Claimed (BufferPool.Lease t m n a)`
  leases the area to the scope of `t` without waiting. While another lease
  holds it, it returns `Claimed` at once, so a claim made again from inside
  the holder cannot wait for itself.
- `Static.get : Static.Table m n a -> Buffer.Fin n -> a` and
  `Static.length` are pure.

`area` and `table` may only be the whole body of a top-level `let` that
takes no parameters (`FLICK-T138`), and the compiler must know everything
they reserve. The location is an `Arena` witness. The layout is a record
written in place, with an `Arena` element witness and an alignment that is
a power of two no smaller than the element. The type of the value fixes
`n`. An area's fill is a constant number, and a table lists exactly `n`
constant numbers.

An area is a buffer pool of one slot that no scope owns, and its lease is
the `BufferPool.Lease` of the previous section: it is released exactly
once, `BufferPool.borrow` lends its elements, and the scope that claimed it
returns it if it closes without releasing it. Ordinary claims retain writes.
`Static.claim_zeroed` has the same signature as `claim` and clears the area
on both acquisition and return, just like `BufferPool.acquire_zeroed`. A
failed claim leaves the current holder's data untouched.
An area is writable, so it cannot be in
read-only flash. A table may name `Arena.read_only_flash` for a target that
places read-only data there; every current target refuses that location
with `FLICK-T133`.

A VM image saves no area: `.fvm` save refuses a lease or a handle of one,
with its path, and saves a table as image data. A handle from an earlier
session fails with a checked error, since each session's arenas are its
own.

```flick
# import Arena
# import Buffer
# import BufferPool
# import Static exposing (Area, Table)
#
three : Buffer.Size 3
let three = Buffer.next (Buffer.next Buffer.one)

scratch : Area Buffer.Managed 3 UInt8
let scratch = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = three } 0

primes : Table Buffer.Managed 3 Int
let primes = Static.table Arena.managed_memory { element = Arena.i32; align = 4; capacity = three } [2, 3, 5]

stamp : Unit ->{State} String
let stamp () = scope {
  match Static.claim scratch with
  | Ok lease ->
    BufferPool.borrow lease (BufferPool.fill 9 _)
    let elements = BufferPool.borrow lease (BufferPool.copy_out _)
    BufferPool.release lease
    show elements ++ ", " ++ show (Static.length primes) ++ " primes"
  | Err _ -> "claimed"
}
```

Areas and tables run on the VM, JavaScript, Go and `flick/native`, also as
`native/wasm32`. Direct Wasm refuses an area with `FLICK-P012` at build time,
as it refuses pools.

## Mutable cells, cycles, and in-place reuse

Ordinary `Ref` cells (`Ref.make`, `Ref.get`, `Ref.set`, `Ref.modify`) are owned
by the execution's **root cell arena**, not by the innermost `scope`. That
separation defines Flick's explicit reference-cycle policy under deterministic
reference counting (see [Phase M: memory without GC](../../spec/05-errors-and-concurrency/#phase-m-memory-without-gc)):

- **Immutable values are acyclic.** ADTs, records, tuples, lists, closures,
  tasks, and dictionaries form an acyclic ownership graph reclaimed promptly
  when their last reference is dropped.
- **A reachable cycle keeps its values and identity.** A cell strongly owns
  its contents. It can point to itself, to another cell that points back, or
  to a closure that captures the cell. Even if that closure is the only way
  to reach the cycle, calling it still accesses the same cell.
- **The VM periodically reclaims unreachable cells.** When allocating
  `Ref` cells, Reference and the Engine can release earlier cells that the
  program can no longer reach, including whole cycles. A fresh
  `Ref.make payload` per request need not keep every response in memory.
  Keeping all the cells in a list still grows the live heap and can exhaust
  the `heap-bytes` budget with `heap_memory`.
- **Choose a lifetime that fits the request.** Use `let mut` for frame-local
  state or `Ref.set` to replace the contents of a shared cell. Collection
  need not happen when the handler returns. Use `Arena s` or `ScopedRef`
  for scoped lifetimes. Strong cycles through foreign code require an
  explicit release contract.
- **Functional in-place (FBIP) reuse is invisible to aliases.** When a dead
  ADT constructor, tuple, or record is uniquely owned (`references == 1`) with
  a compatible layout (matching field count and abstract cell layout), counted
  execution may update its storage in place (`DropReuse` / `Reuse` /
  `ReuseRecord` / `Update`). Whenever an external alias exists
  (`references > 1`) or two typed cells have incompatible layouts even at the
  same field count, execution falls back to dropping the candidate and
  allocating a replacement, leaving aliases untouched.
- **Unboxed aggregates carry no heap cell.** In the memory IR and counted
  model, value-type aggregates (`ValueRep::Aggregate`) store their fields
  inline with no heap slot or reference count: immediate aggregates perform
  zero heap allocations, `dup`s, or `drop`s, while nested aggregates retain
  and release only their boxed descendants. Aggregates are never reuse
  candidates; crossing a boxed cell boundary uses explicit `BoxAggregate`,
  `UnboxBorrow`, and `UnboxConsume` fallback-cell transitions that preserve
  shared aliases and transfer references without extra descendant copies when
  unique.

```flick
import Ref

type Node = Node String (Ref (Option Node))

break_self_cycle : Unit ->{State} Bool
let break_self_cycle () =
  let link = Ref.make None
  let node = Node "root" link
  Ref.set link (Some node)
  // Overwriting the cell breaks the cycle and releases `node` promptly once dropped.
  Ref.set link None
  match Ref.get link with
  | None -> true
  | Some _ -> false

preserve_shared_record : Unit -> (Int, Int)
let preserve_shared_record () =
  let base = { x = 1; y = 2 }
  let updated = { ...base; x = 10 }
  (base.x, updated.x)
```

**Implementation-proof boundary.** The Lean memory modules (`Formal/Memory*.lean`
and `Formal/MemorySoundness.lean`) prove ownership balance, unboxed-aggregate
and `CellLayout`-checked reuse rules, source-to-memory semantic equivalence,
LIFO scope/arena close, and zero-live-object teardown for the **abstract memory
model**. They do not certify the Rust compiler (`flick-core`), the counted
Reference VM (`flick-vm`), or the JS/Effect-TS/Go/future native runtimes, whose
correspondence is validated independently by executable compiler, model,
counterexample, and runtime test suites.

## Holding is not using

A closure, a `task` or a constructor may hold a handle past the end of its
`scope` when nothing it runs uses the handle there:

```flick
# type File (s : Region)
#
# service Files =
#   open_scoped : forall s. String ->{Scope s} File s
#
held_task : String ->{Files} Eff none none Unit
let held_task path = scope {
  let file = Files.open_scoped path
  task { ignore file }
}
```

A use that outlives its region is `FLICK-G002`:

```flick fail G002
# type File (s : Region)
#
# type error ReadError = ReadError String
#
# service Files =
#   open_scoped : forall s. String ->{Scope s} File s
#   read_all : forall s. File s ->{; ReadError} String
#
read_later : String ->{Files} (Unit ->{Files; ReadError} String)
let read_later path = scope {
  let file = Files.open_scoped path
  fun () -> Files.read_all file
}
```

```text
FLICK-G002: this uses region `s`, which the expected type `Unit ->{Files; ReadError} String` does not keep live: a function or a task uses a region only while the region is live
```

What a stage uses of a region shows in its row as `Live`, an element no
program writes: the checker reads it into signatures (elision) and leaves it
out of messages, interfaces and emitted code.

- **A runtime stage of a signature uses what its parameters reach.** Each
  runtime arrow and `Eff` needs live what the parameters before it reach:
  `read_all : File s ->{; ReadError} String` needs `s` live where it is
  called, and so does the stage inside a function that returns a closure
  over its parameter.
- **A pure operation uses no region.** A pure stage cannot reach a
  resource, so a lazy `for` sequence over a scoped file may leave its scope;
  the strict `[for …]` builds its list inside.
- **A foreign function over a resource has a runtime stage.** A pure
  foreign arrow whose parameter reaches a region, `peek : File s -> Int`,
  could read the resource after its `scope` with nothing live, so such a
  binding is written with a runtime arrow, `File s ->{} Int`, and elision
  makes each call need `s` live (being implemented).
- **A `scope` is where its region is live.** `Scope s` in a row keeps `s`
  live, and the end of `scope s` discharges `Live s`. A row that uses a
  region and does not keep it live is `FLICK-G002`. `Live s` gives no
  `Scope s`: a function that acquires into a region names `Scope s`
  (`FLICK-G004`).
- **A service indexed by a region keeps it live.** Installing a handler for a service indexed by `s` requires `s` to be live (`FLICK-G002`). This applies to `Scope s` as well.

## Qualifiers

| Type | What using it needs |
| - | - |
| `T^{s, t}` | the regions `s` and `t` live |
| `T^c` | the capture row `c` (kind `CaptureRow`) live |
| `T^(c + d)` | both rows live |
| `T` | nothing beyond what `T` shows |

A qualifier says what using a value needs, not what it holds: calling a
function `(τ₁ → τ₂)^C`, awaiting a task `(Eff r e τ)^C` or running a
`(Stream r e a)^C` needs `C` live there. A narrower qualifier hides such a
need and is `FLICK-G001`; a wider one is allowed. The parts of data take its
qualifier: a function taken out of `(Option (Unit -> Unit))^C` needs `C`
live when it is called.

```flick
# import File exposing (File, FileSystem, ReadError)
# import Ref
#
read_later : forall s. File s -> (Eff {Async, FileSystem} {ReadError} String)^{s}
let read_later file =
  task { File.read_all file }
```

A type variable is no use of what it stands for: generic code cannot take a
value of `a` apart, and a type argument carries its own qualifier, so
`List a` holds an `a` without saying so. A qualifier written on a type
variable bounds the whole value it stands for: `a^{}` takes no value that
holds a region, as [`Resource.own`](../resources/) relies on. So it takes a
value of another type variable only when that one is bounded the same way: a
wrapper of `Resource.own` takes `a^{}` too, not `a` (`FLICK-G001`). `Ref.make : forall c a. a^c ->{}
Ref (a^c)` keeps the capacity of a cell in its invariant payload type:
widening an alias of the cell cannot let a shorter-lived replacement in.
The distinction survives in the [interface](../iface/#types-and-kinds) of a module.

Data that stores a function, such as `type G s a = G (s -> a)`, keeps what
its field uses in a hidden capture row, and that row is an argument of the
type like the others: a region another argument shows does not stand in for
it. Data with a smaller row may be used where a larger one is expected, never
the reverse. Only the row the reading adds widens: a capture row a
declaration names, `type K (c : CaptureRow)`, and data inside an argument of
another type, `List (G s a)`, compare as written. Written bare in a signature, the row is read by elision, as `Live` is:

- in a parameter, any row: the function is generic in it;
- in a result, what the parameters before it reach;
- a written qualifier says otherwise, and the body is checked against it.

This applies to data that stores a function or a `task`, directly or through
the fields of other data and of opaque types of the standard library, at the
outer level of a parameter or a result. A parameter that is a function is
read the same way: in `(Handle r -> G Unit Int) -> …` the callback's result
holds `r`, and in `(G a b -> Int) -> …` its parameter is any row. So is a
result that is a function, with a written qualifier or without. A value without arrows (`x : G s a`)
and data inside a type argument (`List (G s a)`) hold nothing beyond what
their type shows. Like `Live`, the row is not shown in messages or on hover;
`FLICK-G001` names the region it holds when it is why a value cannot leave
its `scope`, and a row a parameter's data holds is called the hidden row of
a parameter's data.

A type without constructors, whose values foreign code makes, or a native type
(`@native when`), is such data when its declaration says so with `@stores`: its
values keep the functions they are given. In the standard library `PureCodec`,
`Codec` and `FieldCodec` are marked, so a field whose default reads a file holds
the file's region, and a codec made with it does not leave the file's `scope`.
`@stores` takes no argument and stands only before a type without constructors
or a body, or a native type (`FLICK-S014`).

```flick
type Handle (r : Region)
type G s a = G (s -> a)

make : Handle r -> G Unit Int
let make _ = G (fun _ -> 1)

make_free : Handle r -> (G Unit Int)^{}
let make_free _ = G (fun _ -> 1)
```

`make h` holds `{r}`, what its parameter reaches, so it cannot leave the
`scope` of `r` (`FLICK-G001`); `make_free h` holds nothing and can. A
composition through a helper generic in the data's argument keeps the rows
of its parts, so a composition that reads a file of a `scope` cannot leave
it:

```flick fail G001
# import File exposing (Path, FileSystem, OpenError, ReadError)
#
type G s a = G (s ->{Async, FileSystem; ReadError} a)

run : G s a -> s ->{Async, FileSystem; ReadError} a
let run (G f) x = f x

compose : G a b -> G s a ->{Async, FileSystem; ReadError} G s b
let compose inner outer = G (fun x -> run inner (run outer x))

leaked : Path ->{Async, FileSystem; OpenError, ReadError} G Unit String
let leaked path = scope {
  let file = File.open_scoped path
  compose (G File.read_all) (G (fun _ -> file))
}
```

```text
FLICK-G001: this value holds region `s`, but the expected type `G Unit String` holds no captures
```

The value of the `scope` holds the row of `G (fun f -> File.read_all f)`,
which uses the file, and the result of `leaked` reads as holding nothing.

A function that takes a callback says what using its result needs, as
`map_effect` does:

```flick
map_effect : forall c a b r e. (a ->{r; e} b)^c -> (List a ->{r; e} List b)^c
foreign map_effect from "./list.js" "mapEffect"
  retention call
```

Prelude's `map`, `map2` and `flat_map` callbacks quantify an input bound
**per invocation**, independently of the container's bound `d`:
`(a^v -> b)^c` for `map`,
`(a^u -> (b^v -> x)^(c + u))^c` for `map2`, and
`(a^v -> (m b)^(c + v))^c` for `flat_map`. A capture row such as `v` that
only one callback mentions, and that bounds a parameter of it, belongs to
that callback: `(a^v -> b)^c` reads as `(forall v. a^v -> b)^c`, which may
also be written. A row mentioned anywhere else, or only on the callback's
own qualifier, belongs to the whole signature, as `c` does here. A region
binder stays written, `(forall t. a^{t} ->{r; e} b)^c` of `ScopedRef.use`:
it names the region of the lease the callback is given. What such a callback
returns holds nothing of its input, so `Option.map` gives `(Option b)^c`;
a lazy `Seq.map`, an `Eff` and `Result.map`, which passes its error on, keep
their source and give `^(c + d)`. `pure : forall c a. a^c -> (f a)^c` preserves its
input bound. See the [user-defined transformer instances](../../contributing/implementation-decisions/#instances-of-user-types).

Higher-kinded class parameters (`f : Type -> Type`) and waiting `type let`
heads follow the same rule:

- A bare `f a` in a class method signature receives no elided hidden row; when
  `f` is instantiated with a type that stores closures or effects, bare `f a`
  means `(f a)^{}` and rejects scoped captures (`FLICK-G001`). Write `(f a)^c`
  when a method accepts hidden captures (as `Functor`, `Applicative` and `Monad`
  do).
- A waiting `type let` application such as `(Choose b a)^c` or
  `Hold b (File s)` keeps its explicit capture qualifier and any regions
  carried in its arguments until it reduces; it never drops a qualifier to
  `^{}` before reduction, and an opaque ADT whose constructor fields contain
  a waiting `type let` or higher-kinded application preserves hidden storage
  across module interfaces.

### Storage only its owner may use

A value whose type is not [`Send`](../ownership/#storage-capabilities-send-share-deepimmutable),
such as a `Ref`, a `Local`, a mutable record or a value of a type variable,
stays with the owner that made it. A function or a `task` that captures one
holds *storage that only its owner may use*. Its capture row then has an
element with no spelling, which messages and hover name in those words.

Only the written qualifier `^{}` rules that storage out. A function type
without a qualifier admits it, and so does every other written qualifier:
`^{s}`, `^c` and `^(c + d)` say which regions and rows must be live, and allow
that storage too. So:

- a closure that keeps a cell fits `Unit -> Int` or `(Unit -> Int)^{s}`, but
  not `(Unit -> Int)^{}` (`FLICK-G001`);
- a value whose function type has no qualifier does not fit
  `(Unit -> Int)^{}` either, whatever it captures: its type admits that
  storage (`FLICK-G001`). Write `^{}` where its type is written, as in the
  result of `add_to` below. A partial application of a curried function
  counts too: `add 1`, with `add : Int -> Int -> Int`, has the bare result
  arrow `Int -> Int`, so a signature whose partial application must fit
  `^{}` or be `Send` is written `add : Int -> (Int -> Int)^{}`;
- code is `Send` and `Share` only under `^{}`, or when it is written where
  the capability is asked and captures only values that have it. A function
  typed `^{s}` or `^c` is never `Send`, even when it captures nothing but a
  region.

That last rule has a cost. Code that names a region or a capture row in its
qualifier cannot cross fibers, even when it captures nothing owner-local. To
send it, write `^{}` and pass what it needs as arguments.

```flick
need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

add_to : Int -> (Int -> Int)^{}
let add_to n = fun x -> x * 2 + n

sent : Unit -> Unit
let sent () = need_send (add_to 1)
```

```flick fail G001
# import Ref
#
counter : Unit ->{Alloc} (Unit ->{State} Int)^{}
let counter () =
  let cell = Ref.make 0
  fun () -> Ref.get cell
```

```text
FLICK-G001: this function uses `cell`, which holds storage that only its owner may use, but the expected type `Unit ->{State} Int` holds no captures
```

Data whose own type is not `Send` shows that storage itself, so a qualifier
around it bounds only what its code captures: `(Ref Int)^{}` is still a
cell, and still not `Send`. Generic code cannot see that, so a value of
`a^{}`, `a^{s}` or `(List a)^{}` counts as one that may be a cell: code that
captures it does not fit `^{}` and is not `Send`, unless the signature asks
for `Send a`:

```flick
import Fiber

in_child : Send a => Fiber.Owner s -> a^{} ->{Async, Scope s} Unit
let in_child s x =
  let _ = Fiber.spawn s (fun _ -> ()) (task { ignore x })
  ()
```

## Data variance

The checker infers the variance of every parameter of a data type (from its
constructors) and of every parameter of a class (from its methods and
superclasses). Subtyping compares data arguments and class instance resolution
matches heads by those signs (while keeping what each argument reaches, so
narrowing a contravariant parameter never hides a region; see
[Classes and instances](../classes/#resolution)):

| Sign | Name | Meaning |
| - | - | - |
| `+` | `covariant` | argument may widen (`u <= u'`); producer-only class parameter (`H σ <= Q`) |
| `-` | `contravariant` | argument may narrow (`u' <= u`); consumer-only class parameter (`Q <= H σ` keeping reach) |
| `inv` | `invariant` | argument must match (`u == u'`), including `Ref`, mixed-use classes, and non-`Type` / higher-kinded parameters |
| `bi` | `bivariant` | parameter is unused in constructor fields or class methods (exact match on classes) |

Exported data declarations — including `opaque type` and ADTs whose
constructors stay hidden — and exported classes serialize their inferred
parameter signs in [`.iface`](../iface/#types-and-kinds), so covariant and
contravariant opaque data and classes behave the same before and after package
serialization. Conservative limits keep soundness without leaking
representations:

- Missing or unknown variance metadata, abstract declarations (`type T a`),
  module-parameter types and `opaque type alias` declarations remain
  conservatively invariant; the checker never guesses variance without
  constructor or class method definitions.
- Non-`Type` parameters (such as `Region`, `ServiceRow`, `ErrorRow`,
  `CaptureRow` or higher-kinded parameters like `Functor (f : Type -> Type)`)
  are always `inv`.
- GADT upward-closure checks treat only built-in scalars and data types with
  visible constructors as closed, never opaque, abstract or module-parameter
  types.

Hover on a parameterized data type or class, or on its declaration type
parameters, shows the inferred signs (see
[Editors](../editor/#language-server)), `flick doc` lists them under each
declaration's kind, and `flick inspect <M> --emit variance` prints the exported
parameter variances of a project module, an installed package or a built-in
module (reporting unknown metadata as `inv (unknown)`).

## What cannot leave a scope

| Path | Rule |
| - | - |
| the value of the scope, directly or inside data | its type may not mention the region (`FLICK-G002`) |
| a closure or `task` returned or stored | no row of it may need the region live (`FLICK-G002`) |
| a value an acquisition gives | `Resource.acquire_release` gives `a^{s}`, a value of region `s` (`FLICK-G002`); a function it is passed to takes `Conn^c` for some `c` |
| a cell or binding from outside the scope | its type may not come to mention the region; mutable storage and its qualified element types are invariant (`FLICK-T003`), even when a value bound could otherwise widen |
| a `let mut` variable from outside the scope | its type is fixed where it is declared; a stored callable retains its use qualifier, so assigning it cannot permit a use after its region ends |
| an error | its payload holds no region, even when a handler inside the scope catches it (`FLICK-E005`); `type error E (s : Region) = E (File s)` is rejected where it is declared |
| a foreign function | its signature is its retention contract: what using its result needs is in the result's qualifier; with `retention owner` and one region in the signature, it gets `Fiber.Outlives` for a capture row it keeps and `Fiber.Provided` and `Detached` for the services of kept work; with two regions the signature writes them (`FLICK-F002`); a `pure` one over a type that reaches a region is `FLICK-F009`, as a call after the `scope` could read what it released, so it is a `foreign effect` with a non-empty stage, `->{IO}` when it needs no user service |

## Leases

`ScopedRef`, `Resource` and `ScopedCache` own resources of their own: a
replacement (`set`, `refresh`) or an eviction releases one while their
region is still open. Their value is used only under a lease: `use` runs a
callback with it, and the previous resource is released once no `use`
holds it.

```flick
# import ScopedRef exposing (ScopedRef)
#
use : forall c s r e a b. ScopedRef s a -> (forall t. a^{t} ->{r; e} b)^c ->{r; e} b
# let use = ScopedRef.use

from_acquire :
  forall c s r e a.
  Fiber.Provided r s =>
  (forall t. Fiber.Provided r t => Eff {Scope t | r} e a^{t})^c ->{Scope s | r; e} ScopedRef s a
# let from_acquire = ScopedRef.from_acquire
```

The value has the lease's region `t`, so the callback can neither give it
back nor keep using it (`FLICK-T007`, `FLICK-G002`). An acquisition acquires
into a region `t` of its own, which ends when the resource is released: a
value of a type that names its region, such as `File t`, cannot be kept in
them. `RcRef`, `RcMap` and `Pool` lend their value to the `scope` of the
call (`Scope t`) and keep it until that scope closes, so their `get` gives
`a^{t}`; `Pool.use` lends its item to a callback under a lease, as
`ScopedRef.use` does.

This holds whatever the value's type, and for every part matched or
projected out of it. The callback cannot return the value, wrap it in
`Some` or a list, or close over it, even when `a` is `Ref Int`, a type that
shows no region. Only a value that holds nothing may leave: a `String`, an
`Int` or data made of them is a copy no release changes, so
`ScopedRef.use r identity` gives back the string a `ScopedRef s String`
holds.

A function passed by name follows the same rules as a call of it. Its
parameter must admit the lease, as `read : (Ref Int)^c ->{IO} Int` does:
`ScopedRef.use r read` is accepted, and with `read : Ref Int ->{IO} Int` it
is `FLICK-G001`.

Generic code keeps a region bound written on a type variable in the same
way: a value of type `a^{s}` fits `a^{s}`, not `a` (`FLICK-G001`). Three
kinds of bound do not stop a value from passing as its type alone:

- a capture-row bound: `a^c` fits `a`;
- the bound that a value bounded by a region, not by a lease, passes on to
  its parts: a field of `T^{s}`, or the result of calling a function of
  type `(A -> B)^{s}`, fits its own type, as each part was checked where it
  was made;
- an outer bound over a value already bounded: in `(a^c)^{s}` the inner
  `c` decides.

With [`use`](../syntax/#expressions) the rest of a block is the callback:
`use c <- ScopedRef.use r` holds the lease to the end of the block, as
`ScopedRef.use r (fun c -> …)` does, and the same `FLICK-T007` and
`FLICK-G002` keep its value inside.

```flick
# import ScopedRef
#
# type Conn
#
# ping : Conn^c ->{} String
# let ping _ = ""
#
written_out : ScopedRef.ScopedRef s Conn ->{} String
let written_out r =
  ScopedRef.use r (fun c ->
    let first = ping c
    first ++ ping c)

with_use : ScopedRef.ScopedRef s Conn ->{} String
let with_use r =
  use c <- ScopedRef.use r
  let first = ping c
  first ++ ping c
```

`RcRef.make` also acquires into a fresh region for each resource. Its
`acquire` field has type `(forall t. Fiber.Provided r t => Eff {Scope t | r} e a^{t})^c`: the
acquisition cannot store the resource in a cell outside that region.

### Why these signatures are written out

Only libraries write a region binder: an application passes `task { … }` or
`fun x -> …` to `ScopedRef.use`, `Resource.manual` or `Pool.get` and reads
their types in hover, `flick doc` and diagnostics, which name the binder
(`FLICK-T007`: the type variable `t` would escape). Each part of an
acquisition is a promise the checker cannot derive: `forall t.` gives every
acquisition a region of its own, `Fiber.Provided r t` promises that the
services of `r` outlive it, `a^{t}` lets the acquisition return what lives in
that region, and `^c` bounds what the callback holds. A lease keeps its
`forall t.` written, unlike a capture row, because the lease's region is what
the callback cannot let escape. So Flick has no shorter syntax for these
types. What an application writes is short already: a stage that acquires
into the caller's region needs no `forall s.`, and a local signature inside a
`scope` takes its outer qualifier from what its value holds.

```flick
# import Resource
#
# type Conn
# connect : String ->{IO} Conn
# foreign effect connect from "./conn.js" "connect"
# close : Conn^c ->{IO} Unit
# foreign effect close from "./conn.js" "close"
#   retention call
# query : Conn^c ->{IO} String
# foreign effect query from "./conn.js" "query"
#   retention call
#
open_query : String ->{IO, Scope s} (Unit ->{IO} String)^{s}
let open_query name =
  let conn = Resource.acquire_release (task { connect name }) close
  fun () -> query conn

both : Unit ->{IO} String
let both () = scope {
  first : Unit ->{IO} String
  let first = open_query "a"
  first ()
}
```

`open_query` is the same contract as
`forall s. String ->{IO, Scope s} (Unit ->{IO} String)^{s}`, and returning `first`
from its `scope` is rejected (`FLICK-G002`) as it would be with `^{s}`
written.

## Children

```flick
spawn :
  forall s c r e a.
  (Fiber.Outlives c s, Fiber.Provided r s, Detached r, Send c, Send a, Send e) =>
  Fiber.Owner s ->
  (Failure e ->{Scope s | r; none} Unit)^c ->
  (Eff {Scope s | r} e a)^c ->{r; none} Fiber.Fiber e a
# let spawn owner supervisor child = Fiber.spawn owner supervisor child
```

The task and its supervisor must also be safe to send to another fiber
(`Send c`). The result and the error must meet the same requirement
(`Send a` and `Send e`). For example, a captured `Ref` belongs to its
creator even if it lives long enough. Use `SynchronizedRef` for updates
shared across fibers.

`Fiber.spawn owner supervisor task` registers `task` with `owner`; the
supervisor observes its failure. A child runs until its owner's scope
closes, so each region the task and the supervisor use must end no
earlier: the owner's region, the regions of scopes around it, and what the
signature names when the owner is a local scope. `Fiber.Outlives c s` states
it; the compiler decides it and a program declares no instance of it. A
child that uses a shorter region is `FLICK-G003`. The child runs with the
services of the place that spawned it, so they must outlive the owner as
well: `Fiber.Provided r s` (see [layers and
`provide`](../services/#layers-and-provide)).

A child acquires into its owner's region: a task that acquires names
`Scope s` of its owner, and one that names another region is
`FLICK-T008`. Work kept until an owner closes requires `Fiber.Outlives` the
same way: a finalizer (`Scope.add_finalizer`), the release of
`Resource.acquire_release`, an event handler (`Events.listen`), the source
of a background `Stream` or `Channel`.

## Compared with Rust

| Rust | Flick |
| - | - |
| a lifetime `'a` | a region: the one a `scope` opens, or a parameter `forall s` |
| `T: 'a` | `Fiber.Outlives c s` for the capture row `c` of the work an owner keeps; the checker decides it, and a program declares no instance |
| `fn(&'lt ())` | `File inner -> Unit` |
| `for<'r> fn(&'r ())` | `forall r. File r -> Unit` |

Rust decides `T: 'a` syntactically, as RFC 1214 made it: every lifetime that
the type mentions or hides must outlive `'a`, including the argument of a
function pointer that the value never calls. The comment in rustc's own
`outlives` tests calls that rule stricter than it needs to be: the function
pointer is itself `'static`, so it could be bivariant in its argument. Flick
reads it the way that comment prefers: holding `File inner -> Unit` uses
nothing, so such a function may leave the scope of `inner`. What makes it
sound is not variance but a proof of the typing judgment: `T4'` in
`formal/Formal/Live/T4Live.lean` shows that a program typed this way reaches
no step that needs a region after its `scope` has closed, and no operation
answered by a handler of a closed region. The compiler is compared with the
model by tests, not proved equal to it.

Rust accepts `outlives::<'static, _>((|_| ()) as fn(&'lt ()))` because an
argument of type `&'static ()` fits a parameter of `&'lt ()`
(contravariance), so `T` is inferred as `fn(&'static ())`. Flick has no
subtyping between regions: `File inner` is no `File outer` (`FLICK-T008`).
What it has instead is a region parameter, `forall r. File r -> Unit`.

## Not checked yet

| Construct | Today |
| - | - |
| foreign retention contracts | signatures are written and reviewed by hand; the checker requires `retention`, and derives or requires `Fiber.Outlives` for what `retention owner` keeps, but does not inspect foreign bodies |
| a region variable unified late with another region in a capture row | the two are kept apart, which may reject a program |
