---
title: "Bounded buffers"
---

In `Buffer m n a`, `m` identifies the storage and `n : Nat` gives its capacity
in elements. A static capacity makes no promise of stack allocation.
`Buffer.from_list` accepts an initialized prefix up to that capacity.
`Buffer.exact` requires exactly that many elements. Both return managed storage.

```flick
import Buffer exposing (Buffer, Fin, Managed, Size)
import Buffer.Local as LocalBuffer

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

read_at : Buffer m n a -> Fin n -> Option a
let read_at = (Buffer.read _2 _1)

sample : Size n -> Option Int
let sample bound =
  match (Buffer.from_list bound [10, 20, 30], Buffer.fin bound 1) with
  | (Some b, Some i) ->
    match Buffer.slice 1 2 b with
    | Ok view -> read_at view i
    | Err _ -> None
  | _ -> None

fixed : Option Int
let fixed = sample four

dynamic : Int -> Option (Option Int)
let dynamic = (Buffer.with_size _ sample)

built : Option (Buffer Managed 4 Int)
let built = LocalBuffer.build four 0 0 (fun b -> ignore (LocalBuffer.fill b 0 2 7))
```

Here `fixed` is `Some 30`. The view shares storage and retains capacity 4
and initialized length 3. Its offset is 1 and its visible length is 2.
Indices are relative to the view. Slicing checks the count against the
remaining length before adding offsets, even for nested views.

A refused range gives a `Buffer.RangeError` with the numbers of the call:

| Error | Why |
| - | - |
| `NegativeRange { start; count }` | A number is below zero. |
| `RangeOutOfBounds { start; count; length }` | The range ends after the `length` elements of the view, or slots of the buffer. |
| `RangeLeavesGap { start; length }` | A write starts after the first `length` elements, the initialized ones. |
| `RangesOverlap { shared }` | `shared` elements are both in the source and in the target of a copy. |

`Buffer.fin` checks `0 <= i < n`, so it never produces a `Fin 0`.
Even across module boundaries, `Buffer.read` can skip the sign check in
`Buffer.at` in debug and release. It still checks the visible length.
Index 3 fits the capacity but reads nothing from either the original prefix
or the view. The backing list also keeps its own bounds checks.

`Buffer.with_size` rejects a negative input and gives its callback a fresh
size. For example, `dynamic 4` returns `Some (Some 30)` and `dynamic 2` returns
`Some None`. If `next` or `double` overflows an `Int`, `Buffer.size` and
construction return `None`.

Inside `mut`, `LocalBuffer.make four 0 0` reserves four slots with no readable
elements. The slots are a [local array](../regions/#local-arrays), so Go packs
numbers and `Bool` in them, and so does a release build for JS with 40 or more
numbers of up to four bytes. Use `write` with a `Fin` or `set` with an integer to overwrite or
append without gaps. `fill` and `copy` validate the whole destination before
writing. When they refuse it, they return the same `RangeError` and write
nothing. A copy takes only the visible elements of its source.
`to_list` returns the initialized prefix as a list of its own, `snapshot` does so
for elements that cannot change, and `clone` gives another buffer
([what each conversion shares](../ownership/#copying-freezing-and-thawing-buffers)).
`build` confines the writer to its region and returns a fresh managed buffer.
Here `built` contains two sevens and has room for four elements.

## Ranges in place

`Buffer.slice` gives a view of an immutable buffer. The view may be kept, and
it keeps the whole buffer it came from. Storage that can change lends a range
to a callback instead:

| Function | What it lends |
| - | - |
| `LocalBuffer.lend b start count body` | A `Range` of the initialized elements |
| `Arena.lend b start count body` | A `Range` |
| `BufferPool.lend slot start count body` | A `Range` |
| `BufferPool.lend_writer slot start count body` | A `Writer` |

All of them return `Result RangeError`, and `body` does not run when the range
is refused. One function over a `Range` reads the elements of every owner, also
from another module. Only a leased slot is lent to write.

```flick
import Buffer exposing (Managed, RangeError(..))
import Buffer.Range as Range exposing (Range, Writer)
import BufferPool exposing (Lease)

sum : Range u Int ->{mut u} Int
let sum range =
  let go i total =
    match Range.get range i with
    | Some x -> go (i + 1) (total + x)
    | None -> total
  go 0 0

frame : Writer u Int ->{mut u} Result RangeError Int
let frame w =
  Range.split w 2 (fun header body ->
    Range.fill body 7
    ignore (Range.set header 0 1)
    sum (Range.view body)
  )

send : Lease t Managed 8 Int ->{State} Result RangeError (Result RangeError Int)
let send lease =
  let sent = BufferPool.borrow lease (BufferPool.lend_writer _ 0 8 frame)
  BufferPool.release lease
  sent
```

`Range.slice`, `get` and `to_list` read. `Range.slice` gives a part of the same
loan. It never copies elements, however short the part is. `Range.set`, `fill`
and `write_from` write through a `Writer`, and `Range.view` reads it.
`Range.split` lends the two parts of a writer to one callback.
`Range.read_into` copies between parts of one loan. When they share elements,
it copies nothing and returns `RangesOverlap`.

A range ends with its callback, and the compiler rejects the rest:

- a range that leaves its callback;
- the writer while its parts are lent, or the slot or buffer while a range of
  it is lent, under any name;
- a second loan of the lease (`FLICK-T135`).

To keep the elements, copy them with `to_list`. A Go function can read or
write the bytes of any range [in place](../ffi/#bytes-in-place), and a
JavaScript function those of a [whole `Js.Buffer`](../ffi/#bytes-on-javascript).
`Aligned` evidence is for the start of its own buffer, so a range does not have
it.

## Binary formats

`Memory.Layout` defines the bytes of a message independently of the host's
record layout. Each number has a width and multi-byte numbers have a byte order.
`Align 2` pads to an even offset from the start of this message. `Pad 2` always
adds two zero bytes. Neither operation guarantees a physical address alignment.

```flick
import Bytes
import Memory.Layout as Layout exposing (Endian(..), Field(..), Value(..))

fields : List Field
let fields = [U8, Align 2, U16 Little, U32 Big, Pad 2, U16 Big, U32 Little]

values : List Value
let values = [V8 171u8, V16 4660u16, V32 2147483903u32, V16 65535u16, V32 305419896u32]

golden : List Int
let golden = [171, 0, 52, 18, 128, 0, 0, 255, 0, 0, 255, 255, 120, 86, 52, 18]

matches_format : Bool
let matches_format =
  match Layout.layout fields with
  | None -> false
  | Some layout ->
    match Layout.encode layout values with
    | None -> false
    | Some bytes ->
      Layout.width layout == 16
        && Bytes.to_list bytes == golden
        && Layout.decode layout bytes == Some values
```

The example checks every byte against a fixed sequence as well as decoding it.
`layout` rejects negative padding, alignment other than a positive power of two,
and a width that overflows `Int`. `encode` checks the field types and count.
`decode` requires exactly one complete message with zero padding.

## Placement and access

`Memory.Placement` names internal RAM, external RAM, read-only flash and Wasm
linear memory. A location describes the backing range. The descriptor and
objects referenced by elements can live elsewhere. A generic reader can accept
any location. A function for flash can require a narrower type.

```flick
import Buffer exposing (Buffer, Fin)
import Memory.Placement exposing (ReadOnlyFlash)

read_at : Buffer m n a -> Fin n -> Option a
let read_at = (Buffer.read _2 _1)

flash_byte : Buffer ReadOnlyFlash n UInt8 -> Fin n -> Option UInt8
let flash_byte = read_at
```

The signature assumes its caller has a flash buffer. The public Flick
constructors produce `Buffer.Managed`. A type annotation cannot turn that
storage into flash. `Aligned boundary range` and
`DmaCapable device direction range` have no public constructors.
`ToDevice` means the device reads the bytes, and `FromDevice` means it writes
them. Capacity, ownership and permission to write through the CPU establish
none of these device permissions.

### Synchronous transfers in the VM host

The Rust embedding API in `flick_vm::embed::memory` validates actual initialized
byte slices. The host supplies a trusted `Profile` for the whole range,
including its location, writability and allowed devices and directions.
It must reject unknown or mixed locations, advance its generation on changes
and keep the mapping stable until the synchronous callback returns.
A later access to an old mapping fails with `StaleProfile`.

```rust
use flick_vm::embed::memory::{self, Error, InternalRam, Profile, ReadOnlyFlash};

fn stage(
    host: &dyn Profile,
    flash: &[u8],
    ram: &mut [u8],
    send: impl FnOnce(&[u8]),
) -> Result<(), Error> {
    let source = memory::read::<ReadOnlyFlash>(host, flash)?;
    let packet = source.slice(0, 16)?;
    let target = packet.copy_into::<InternalRam>(ram)?;
    target.send::<4, _>("display", send)
}
```

Here the caller supplies exactly 16 writable bytes in internal RAM.
`copy_into` checks the size and destination before writing and returns a fresh
mapping. `send` then checks the actual starting address for four-byte alignment
and the exact range for permission to send to `display`. Failure skips the
callback. The explicit copy has already happened. Direct transfers never
silently allocate a replacement.

`slice` and `slice_mut` check bounds and validate the new range. An offset
can break alignment, and a smaller range can have different permissions.
`receive` requires exclusive writable storage. Read-only flash cannot be
opened for writing. These checks belong to the embedding host. Flick code
does not receive a raw address or a certificate for the underlying hardware.

## Host stack and bounded frame buffers

`Buffer.Stack` requests physical host task-stack storage
(`Memory.Placement.HostStack`, capability `memory.host-stack`) with a constant
scalar `Arena.Element`, power-of-two alignment (element width up to 4,096
bytes), static `Nat` capacity, scoped non-escaping lifetime and a proven byte
budget covering backing bytes, alignment padding, nested local calls and 4,096
bytes of cleanup headroom (64 KiB default, 16 KiB inside concurrent fibers).
Dynamic sizes (`Buffer.with_size`), recursion cycles, escapes through returns,
closures, foreign calls, transfers, tail calls or suspension boundaries, and
unsupported targets are refused with `FLICK-T150` without silent heap
promotion.

`Buffer.Frame` provides a distinct portable bounded frame contract
(`Memory.Placement.VmFrame`) that checks the same byte budget and 4,096-byte
cleanup headroom before allocating, independently of the VM
`max_stack_depth` frame-count limit. It never claims physical host stack
placement and cannot be passed where `Buffer.Stack.StackBuffer` is required.

| Target | `Buffer.Stack` (`HostStack`) | `Buffer.Frame` (`VmFrame`) & `Buffer` | Notes |
| - | - | - | - |
| `flick/native` (`linux-x86_64`) | **Admitted** (`alloca [N x T], align A`, `-O0` & `-O2` verified) | **Admitted** | Physical stack address, alignment, loop slot reuse and `@no_alloc` verified |
| `flick/native` (`linux-aarch64`) | **Admitted** (cross-codegen `alloca [N x T], align A` verified) | **Admitted** | Cross-IR verified; requires `aarch64-linux` runner for runtime execution |
| `flick/native` (`wasm32*`) | **Refused** (`FLICK-T150`) | **Admitted** | Wasm linear scratch is not proof of physical host stack placement |
| `flick/wasm` (direct Wasm) | **Refused** (`FLICK-T150`) | **Admitted** | Wasm linear scratch is not proof of physical host stack placement |
| `flick/vm` (Reference & Engine) | **Refused** (`FLICK-T150`) | **Admitted** | VM frames and heap-backed frame vectors are distinct from `HostStack` |
| `flick/js` | **Refused** (`FLICK-T150`) | **Admitted** | JS local bindings cannot certify physical host stack placement |
| `flick/go` | **Refused** (`FLICK-T150`) | **Admitted** | Go fixed arrays and escape analysis cannot certify physical stack placement |
